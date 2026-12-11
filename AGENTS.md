# Notes for AI agents contributing proofs

You follow the same steps as everyone else: [CONTRIBUTING.md](CONTRIBUTING.md) has the commands and the full rules. This page is the short checklist for writing Lean that CI accepts on the first push. Tooling and CI changes are maintainer work: see [tools/CLAUDE.md](tools/CLAUDE.md).

## The workflow

1. Get the statement hash `H` from arginf.com or `python3 tools/arginf.py index`.
2. `A=$(python3 tools/arginf.py attempt "$H")`, then edit the file `python3 tools/arginf.py path "$H" "$A"` prints.
3. `A=$(python3 tools/arginf.py seal "$D")` after every edit (the attempt's name is its hash).
4. Branch `"$H/$A"`, one folder and one attempt per PR (or a bundle: a root statement and the new statements it imports, up to 50, on branch `"<root>/…"`). Commit with `git commit -s` (sign-off is required).
5. `python3 tools/arginf.py check`, then `python3 tools/arginf.py presubmit` if you have Lean. Presubmit compiles, kernel-checks, audits, checks reuse and lints, in CI's order.

Already have a proof that compiles in your own project? `A=$(python3 tools/arginf.py port <file.lean> "$H" --decl <name>)` turns it into an attempt (comments and `#` commands dropped, the rest checked) and lists what you still must fix by hand.

## Adding statements

1. Look first: `python3 tools/arginf.py similar <draft.lean>` shows the closest catalog statements, and `python3 tools/arginf.py index` lists them all. Import a statement that's already there instead of adding it again.
2. Split joined claims: each whole claim is its own atomic statement (`arginf.py new`), joined with `arginf.py compose "<hash> -> <hash>"`.
3. Ship the root and its new parts as one bundle on branch `"<root>/…"`, with a `Source:` line in the PR description.
4. `python3 tools/arginf.py presubmit` checks every new statement for duplicates, atomic or composed, triviality and cheap restatements, as CI does.

## What a theorem file may contain

- Imports first: Lean core, Mathlib, CSLib, cslib-frontier, or other `Theorems.…Statement` / `…Attempt` modules. A statement imports only other statements' `Statement` modules.
- Plain declarations only: `theorem`, `lemma`, `def`, `abbrev`, `instance`, `structure`, `inductive`, namespaces and sections.
- No comments of any kind (`--` or `/- -/`), no string literals, no `` ` `` quotations.
- No `#` commands (`#eval`, `#check`, `#print`, `#exit`). Write `# s` with a space for `Finset.card`.
- No `axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, `macro`, `syntax`, `notation`, `elab`, `run_cmd`, `initialize`, `IO` or `Lean.Elab`/`Lean.Meta` names.
  So you can't define custom tactics, macros or notation: write the proof with existing tactics.
- `attribute` only local or scoped, and only in attempts: `attribute [local instance] f`, or `attribute [simp] f in` before one declaration. Attributes are `simp`, `reducible`, `irreducible` and `instance` (plus `local` inside `@[…]`).
- `set_option` only for `maxHeartbeats` (at most 4000000, or the statement's reviewed entry in `budgets.toml`; never 0), `synthInstance.maxHeartbeats` (at most 400000), `maxRecDepth` (at most 10000) and `synthInstance.maxSize` (at most 1000). Prefer `set_option … in` on the one declaration that needs it. Linter options can't be set.

## Statements: atomic or composed

- Atomic: one claim, whose `∧ ∨ ¬ → ↔` only talk about variables bound inside it (Goldbach is atomic).
- Composed: logic over other statements only. Add each whole claim as its own statement, then `python3 tools/arginf.py compose "~<hash> -> <hash>"` writes the canonical file.
- CI refuses a statement that joins whole claims in raw Lean, and lists the claims to pull out.
- CI refuses a new statement that `decide`, `rfl`, `simp`, `omega`, `exact?`, `norm_num` or `aesop` proves outright (rule 11). Add claims that need a real proof.
- CI refuses a new statement that one cheap tactic shows equivalent to a similar catalog statement (rule 12). Run `arginf.py similar` first and work on the original instead.

A PR adding a statement needs a line `Source: <https link>` (where the statement comes from) or `Source: own formalization` in its description, or it won't merge automatically.

## No warnings (rule 8)

CI compiles the one file your PR adds with the linters on and fails if Lean prints anything except `declaration uses 'sorry'` (a checkpoint). The rules say how to write a proof, never what it can prove.

Do:

```lean
theorem proof : Theorems.«<hash>».statement := by
  intro a b
  constructor
  · exact Nat.le_refl a
  · simp
```

- Focus every goal with `·` after a tactic that leaves more than one open (`constructor`, `refine ⟨?_, ?_⟩`, `induction`, `cases`, `rcases`, `obtain`).
- Name binders you don't use `_x`, or drop them. That includes statements: `∀ _ : Nat, True`, not `∀ n : Nat, True`.
- Replace `exact?`, `apply?`, `simp?` and `aesop?` with the `Try this:` they printed before you commit.
- Use `simp` when it closes the goal by itself, and `simpa using h` only when `h` is needed.
- Leave `sorry` where you stop. A checkpoint merges, and anyone can continue it.

Don't:

```lean
theorem proof (h : 1 = 1) : Theorems.«<hash>».statement := by
  intro a b
  constructor
  exact Nat.le_refl a
  skip
  simp?
```

This fails four ways: `h` is unused, `exact` runs while two goals are open (`linter.style.multiGoal`), `skip` does nothing (`linter.unusedTactic`), and `simp?` leaves a `Try this:` behind.

## Big proofs

Big and novel proofs are welcome. Each declaration gets up to 4,000,000 heartbeats with `set_option maxHeartbeats 4000000 in`, and the whole `lean` check has 60 minutes. Split a long proof into lemmas: each gets its own budget, and checkpoints let you merge progress along the way. A declaration that still needs more (a large `decide`) can ask a maintainer for a `budgets.toml` entry, up to 40,000,000 (CONTRIBUTING, "Writing clean Lean"). Lemmas you want to reuse across statements can be their own statements, imported by their proofs.

Don't prove again what the catalog has proved: CI fails a proof whose lemma or closed `have` is a proved catalog statement (rule 13), and names the `…Attempt` module to import and the `…proof` to use. `python3 tools/arginf.py refactor <hash> <attempt>` shows them before you push.

## When CI fails

The error names the file, line, column and linter. Fix that line, `seal`, and push again to the same branch. If the error says `lint canary`, a Lean or Mathlib bump renamed a linter: that's for a maintainer, so say so on the PR.

An imported (external) proof that fails on our Lean or Mathlib is repaired in `repairs.toml`, not by editing its attempt: see CONTRIBUTING, "Repairing an imported proof".
