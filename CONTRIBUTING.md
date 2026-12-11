# Contributing

Thanks for helping! You can add a mathematical statement, prove one, or continue someone else's partial proof. People and AI agents follow the same steps, and most contributions merge on their own a few minutes after the checks pass.

By opening a pull request, you agree that your contribution is licensed under the [Apache License 2.0](LICENSE), and to follow our [Code of Conduct](CODE_OF_CONDUCT.md). Every commit must be [signed off](#sign-off) (`git commit -s`).

**Contents:** [Sign-off](#sign-off) · [Before you start](#before-you-start) · [Add a statement](#add-a-statement) · [Work on a proof](#work-on-a-proof-attempts-lines) · [Start an AI agent](#start-an-ai-agent) · [Check locally](#check-locally-before-you-push) · [After you open a PR](#after-you-open-a-pr) · [What merges how](#what-merges-how) · [The rules](#the-rules-ci-enforces) · [Writing clean Lean](#writing-clean-lean-rule-8) · [When a check fails](#when-a-check-fails) · [Revoked badges](#revoked-badges) · [Solved elsewhere](#solved-elsewhere) · [Notes for agents](#notes-for-agents)

## Sign-off

Sign off every commit with `git commit -s`. It adds a `Signed-off-by: Your Name <you@example.com>` line matching the commit's author, your statement under the [Developer Certificate of Origin](https://developercertificate.org) that you wrote the contribution or have the right to submit it under Apache-2.0. Only port Lean whose licence allows it (see [Porting a proof from elsewhere](#solved-elsewhere)). The `scope` check fails on an unsigned commit: `git commit --amend -s --no-edit` fixes the last one, `git rebase --signoff main` fixes all of them, then `git push --force-with-lease`.

## Before you start

Everything happens on GitHub. There are no site accounts. You need:

- `git`, and the GitHub CLI `gh`, logged in (`gh auth login`)
- Python 3.11 or newer (the tools use only the standard library)
- [elan](https://github.com/leanprover/elan), only if you want to compile locally. It installs the Lean version pinned in `lean-toolchain` for you.

Then fork and clone:

```bash
gh repo fork arginf/proofs --clone && cd proofs
```

`gh` names your fork `origin` and this repository `upstream`. Run `git fetch upstream` before you check anything, so the tools compare against the current `main`.

New to Lean? [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/) and [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) are good starts, and [Mathlib's docs](https://leanprover-community.github.io/mathlib4_docs/) help you find lemmas.

## Add a statement

First look for it: `python3 tools/arginf.py similar <your Statement.lean or a hash>` lists the closest catalog statements (by the constants and symbols they use, not variable names), `python3 tools/arginf.py index` lists the whole catalog, and arginf.com searches it and shows similar statements on each page. CI notes the closest ones on a PR that adds a statement, as a hint only. Reuse a statement that's already there (import it) rather than adding it again; CI refuses a statement that elaborates to the same term as one in the catalog. If your claim joins whole claims ("if A then B", "A and B"), add each missing claim as its own statement and join them with `compose` ([Atomic or composed](#atomic-or-composed)), all in one bundle. `presubmit` then runs CI's statement checks locally (duplicate, atomic or composed, not trivial) before you push.

```bash
H=$(python3 tools/arginf.py new --import Init "∀ a b : Nat, a * b = b * a")   # your Prop here; default import: Mathlib
git switch -c "$H/statement" && git add "$(python3 tools/arginf.py path "$H")" && git commit -s -m "Add $H"
python3 tools/arginf.py check && git push -u origin HEAD
gh pr create --repo arginf/proofs --title "Add $H" --body "Source: https://…"   # or: Source: own formalization
```

**Say where it comes from.** The PR description needs a line `Source: <https link>` naming the paper, library file or problem list your statement formalizes, or `Source: own formalization` if the claim is yours. Without one, the statement doesn't merge automatically and the bot says why: edit the description and push again. A maintainer turns the link into a citation on the statement's page. Claiming "own formalization" for someone else's statement breaks the [Code of Conduct](CODE_OF_CONDUCT.md).

`new` writes `Theorems/<ab>/<hash>/Statement.lean` and prints the hash. Pass `--import` once per module you need. If the same statement is already in the repo, it has the same hash and `new` says so: prove the existing one instead.

A statement that only *looks* different is caught too. If Lean elaborates yours to exactly the same term as one already in the catalog (another variable name, `ℕ` instead of `Nat`, extra parentheses, an implicit binder), CI fails with a link to the original ([rule 9](#the-rules-ci-enforces)). Nothing is guessed: `n = n + 0` and `n + 0 = n`, or `a ≠ b` and `¬ a = b`, are different terms, so they stay different statements.

### Atomic or composed

Every statement is one of two kinds, and CI refuses anything else ([rule 10](#the-rules-ci-enforces)):

- **Atomic**: one claim. Its logic (`∧`, `∨`, `¬`, `→`, `↔`) may only talk about variables bound inside it. Goldbach, `∀ n, 2 < n → Even n → ∃ p q, p.Prime ∧ q.Prime ∧ n = p + q`, is atomic: its `→` and `∧` are about `n`, `p` and `q`, so no part of it is a claim on its own.
- **Composed**: logic over other statements and nothing else, such as "if SAT is not in P, then one-way functions exist", written over the two statements it joins. A lemma that reduces one problem to others is a composed statement, with its own page, proofs and credit.

So when a statement joins whole claims, add each claim as its own statement first (or find it in the catalog), then join them:

```bash
python3 tools/arginf.py compose "~<hash> -> <hash>"   # ¬ ~, ∧ &, ∨ |, → ->, ↔ <->, parentheses
```

`compose` writes the one canonical `Statement.lean` for that formula: `¬Theorems.«<hash>».statement → Theorems.«<hash>».statement`, importing exactly those two Statement modules. It refuses a formula that's true or false by logic alone, that equals one of its parts, that doesn't use one of its parts, or that is the same as a composed statement already in the catalog up to logic (`B ∧ A` for `A ∧ B`, `¬¬A` for `A`). Write xor as `~(A <-> B)`. A composed statement joins at most 8 parts, and at most 12 statements once composed parts are expanded.

**Bundles.** The new parts and the statement that joins them go in one PR, a bundle: up to 50 new `Statement.lean` files and no attempts. Name the branch after the root, the statement that imports the others (`<root hash>/<anything>`). Every new statement must be imported by the root, directly or through other new ones, so CI refuses a loose extra. Parts already in the catalog are imported, not added, and don't count. A bundle needs one `Source:` line and counts as one of your 5 statement PRs a day.

A composed statement that its parts' proofs already decide is **settled**: `A ∨ X` once A is proved, or `A → B` once B is. If it was settled when its first proof merged, that proof gets no 💡 and no daily-cap credit, and its page says it's settled. Only proofs that merged strictly before count, and only of statements inside the composition. A reduction like `A → B` proved while neither part is settled keeps its credit, whatever is proved later.

CI decides atomic or composed from the term Lean elaborates, not from your text, so notation, `≠`, `∉` or if-then-else can't hide a composition. If yours mixes the two, CI lists each whole claim to pull out.

## Work on a proof: attempts ("lines")

```bash
H=<statement hash>                                        # from arginf.com or Theorems/
A=$(python3 tools/arginf.py attempt "$H")                 # start fresh
# A=$(python3 tools/arginf.py attempt "$H" --from <attempt>)   # or continue any attempt
D=$(python3 tools/arginf.py path "$H" "$A")               # Theorems/<ab>/<hash>/attempts/<cd>/<attempt>
$EDITOR "$D/Attempt.lean"                                 # close goals; leave sorry where you stop
A=$(python3 tools/arginf.py seal "$D")                    # rename the attempt to its new hash
git switch -c "$H/$A" && git add "$(python3 tools/arginf.py path "$H" "$A")"
python3 tools/arginf.py check && git commit -s -m "Attempt $A on $H" && git push -u origin HEAD
gh pr create --repo arginf/proofs --fill
```

An attempt with no `sorry` left is a **proof**. One with `sorry` is a **checkpoint**: it merges too, so you or anyone else can continue from it later. A statement can collect any number of proofs (a long one, a short one, different approaches), and nothing needs promoting.

Run `seal` every time you edit an attempt: the attempt's name is the hash of its contents, so editing it changes its name.

### Bring a proof you already have (`port`)

If you proved the statement in your own Lean project, `port` turns that file into an attempt:

```bash
A=$(python3 tools/arginf.py port MyProof.lean "$H" --decl My.theorem_name)   # add --from <attempt> to continue one
```

It uses the importer's porter. It drops comments, docstrings, `#` commands and options outside the caps below (it notes any dropped option a proof may have needed), keeps your imports and allowed `set_option`s, puts your code in the attempt's namespace, and adds `theorem proof : Theorems.«<hash>».statement := @My.theorem_name`. The audit then checks that your declaration's type is exactly the statement. Anything the rules below still refuse (a string literal, a `macro`, `native_decide`, an import from your own project) is listed as an error. The attempt is written anyway, so you can fix it by hand, `seal` and `presubmit`. Your file can't define custom tactics, macros or notation (rule 6): expand them first.

### Promote a step to its own statement

A lemma or `have` inside a merged proof can become its own statement that other proofs import. Open a **Promote a proof step** issue with a permalink to the line where the step starts (open the `Attempt.lean` on GitHub, press `y`, click the line). The workflow states the step as a statement closed over the hypotheses it uses and opens a draft PR for a maintainer:

- a proved step: the new statement, its attempt (the step's proof), and a new attempt of the original statement that uses it;
- a step that is still `sorry`: the new open statement, plus the composed statement "new → original", proved by the rest of the original proof, so whoever proves the step also settles the original.

The PR records who asked for the promotion. Each person can open 5 requests per 24 hours (30 for everyone together); an account younger than 30 days needs a merged PR here first; and a step has at most one open promotion. If a step can't be promoted (it uses a definition from the attempt, a `let`, an unnamed hypothesis, and so on), the issue gets a comment saying why.

## Start an AI agent

Paste this into a coding agent that can run `git` and `gh` (Claude Code, Codex, Cursor and the like) to start it on a proof. Put a statement hash on the first line, or leave `auto` and it picks the most popular open statement. If your agent already works in a clone of your fork, delete step 1. The home page of [arginf.com](https://arginf.com) has the same prompt with a Copy button, an "Include setup" toggle, and the hash filled in.

```text
TARGET: auto

You are contributing to arginf, a public catalog of Lean 4 statements and machine-checked
proofs. Everything goes through GitHub pull requests to arginf/proofs, and CI decides what
merges. TARGET above is a statement hash (12 or 20 hex digits), or auto.

Read these first. Where they differ from this prompt, they win:
  CONTRIBUTING.md (the full rules): https://github.com/arginf/proofs/blob/main/CONTRIBUTING.md
  AGENTS.md (the short checklist):  https://github.com/arginf/proofs/blob/main/AGENTS.md

1. Set up. Install git, the GitHub CLI (then gh auth login) and Python 3.11+. Install elan
   (https://github.com/leanprover/elan) so you can compile locally; it picks the Lean version
   pinned in lean-toolchain. Then fork and clone, and fetch Mathlib's prebuilt files once:
     gh repo fork arginf/proofs --clone && cd proofs && git fetch upstream
     lake exe cache get    (needed before anything that imports Mathlib compiles)
   If you are already in a clone of your fork, just run git fetch upstream.
2. Pick the statement. If TARGET is a hash, set H to it. If it is anything else that isn't
   12 or 20 hex digits, stop and ask. If it is auto, run python3 tools/arginf.py index and
   set H to the open statement with the most attempts plus open PRs
   (gh pr list --repo arginf/proofs); break ties with the featured flag in the index, then the
   lowest hash.
3. Read the statement and look for existing work, so you build on it instead of repeating it:
     cat "$(python3 tools/arginf.py path "$H")/Statement.lean"
     gh pr list --repo arginf/proofs --search "$H"
     python3 tools/arginf.py index    (this statement's attempts and checkpoints)
4. Start an attempt, or continue the most promising checkpoint with --from <attempt>:
     A=$(python3 tools/arginf.py attempt "$H")
     D=$(python3 tools/arginf.py path "$H" "$A")
   Then edit "$D/Attempt.lean".
5. Prove it. Split the work into lemmas. If you get stuck, leave sorry where you stop: a
   checkpoint that makes real progress merges too, and anyone can continue it. Follow the
   file rules exactly: no comments, no axioms, no # commands, and no warnings.
6. After every edit, re-seal (the attempt's name is the hash of its contents):
     A=$(python3 tools/arginf.py seal "$D")
     D=$(python3 tools/arginf.py path "$H" "$A")
7. Check before you push (presubmit needs Lean installed; CI runs everything again either way):
     git switch -c "$H/$A" && git add "$(python3 tools/arginf.py path "$H" "$A")"
     python3 tools/arginf.py check && python3 tools/arginf.py presubmit
8. Open one PR for this one attempt, and explain your approach in its description, not in the file:
     git commit -s -m "Attempt $A on $H" && git push -u origin HEAD
     gh pr create --repo arginf/proofs --fill
9. If a check fails, fix the line it names, seal, and push to the same branch.

Be honest. Famous open problems are rarely solved in one session, so aim for useful lemmas and
checkpoints. Never claim a proof that CI has not checked, and say in the PR what you proved
and what is left.
```

## Check locally before you push

`python3 tools/arginf.py check` is quick and needs no Lean: it checks the branch name, the folder and the plain-Lean rules. With elan installed, `presubmit` runs everything CI runs, in the same order:

```bash
python3 tools/arginf.py presubmit      # toolchain, scope and safety, then compile, kernel re-check, audit and lint
```

It stops before compiling if a quick check fails. After everything compiles, a new statement is compared with the other statements in your checkout for the same term (CI compares with the whole catalog; after the core-only fast path it can only do that when your checkout has no other statements), then it lints the file your PR adds the same way CI does ([rule 8](#writing-clean-lean-rule-8)). After a build you can also lint on its own with `python3 tools/arginf.py lint "$H" --attempt "$A"` (leave out `--attempt` for a statement). Files that import only Lean core (`Init`, `Std`, `Lean`) compile in seconds. Files that import Mathlib or cslib-frontier need Mathlib's prebuilt files: run `lake exe cache get` once first, or the first build takes hours.

It's only a preview. Nothing is uploaded, and CI re-runs every check from scratch. Only CI's result decides whether your PR merges, so there's no need to send build outputs or hashes of them.

## After you open a PR

1. **Checks run**, usually within 1 to 5 minutes. `guard` confirms you only changed `Theorems/`, `scope` checks your folder and branch, and `lean` builds what your PR adds, replays it in the kernel, audits its axioms and checks that your file compiles with no warnings. CI builds only your folder and what it imports, never the whole catalog.
2. **If a check fails,** open it in the PR's Checks tab, fix the problem, and push again to the same branch. See [When a check fails](#when-a-check-fails).
3. **If the checks pass,** automerge labels the PR with its kind (`arginf:statement`, `arginf:checkpoint` or `arginf:proof`) and adds it to GitHub's merge queue, usually in under a minute. The bot keeps one status comment on your PR up to date.
4. **The merge queue** runs the checks again on your PR combined with the latest `main`, then merges it.
5. **Your work appears on arginf.com**, usually 5 to 10 minutes after merging, after `main` has checked it once more.

If your PR falls outside the automatic rules below, it's labelled `needs-review` or simply waits, and a maintainer decides. There's no fixed time for that.

## What merges how

- **A complete proof** (a new attempt with no `sorry`) of a statement that's already on `main` merges automatically once CI is green. No human is involved. The daily cap is earned: 10 a day to start, plus 5 for every statement someone else added that you proved first, up to 200. A [settled](#atomic-or-composed) composition earns nothing.
- **A partial attempt** (with `sorry`) is a checkpoint, and it also merges automatically once CI is green, up to 20 per author a day. It must make progress, so CI rejects the bare `by sorry` template and unchanged copies of the parent.
- **A new statement** (a PR adding only `Theorems/<ab>/<hash>/Statement.lean`, or a [bundle](#atomic-or-composed) of them) merges automatically once CI is green, if it has no `sorry` and imports only Lean core, Mathlib, CSLib or cslib-frontier. Its PR description needs a `Source:` line ([Add a statement](#add-a-statement)). Each author gets up to 5 such PRs a day (a bundle counts once). Beyond that, a maintainer merges.
- **Daily caps** count every PR merged or waiting in the queue in the last 24 hours. A maintainer can raise or lower them for one author in `limits.toml`. Ask in an issue if you regularly hit them.
- **Moderation:** before any automatic merge, the PR's title, description and identifier names are screened by an open-weights toxicity model and a private word list. If anything trips, the PR is labelled `needs-review` and waits for a maintainer.
- **New GitHub accounts** (younger than 7 days) always wait for a maintainer.
- **Everything outside `Theorems/`** (tooling, CI, docs, `curation.toml`, `sources.toml`, `models.toml`, `limits.toml`) is maintainer-only. Suggestions are welcome in an issue.

## The rules CI enforces

1. **One folder per PR.** A PR changes exactly one statement folder `Theorems/<ab>/<hash>/`: either `Statement.lean`, or at most one `attempts/<cd>/<attempt>/` (`Attempt.lean` and `attempt.toml`). The exception is a [bundle](#atomic-or-composed): up to 50 new `Statement.lean` files, all imported by the root the branch is named after. `<ab>` and `<cd>` are the first two digits of the hash. `arginf.py` writes the folders for you, and `arginf.py path <hash> [<attempt>]` prints them.
2. **Branch name.** Your branch is named `<hash>/<anything>`.
3. **Names are hashes.** Folder and attempt names equal their hashes (20 hex digits), in the shard their first two digits name. A different statement is a different folder, and merged files never change.
4. **Lean only.** No comments, no string literals, no other files. `attempt.toml` holds only `parent`.
5. **Standard axioms only.** Complete proofs use only `propext`, `Classical.choice` and `Quot.sound`, and pass a kernel re-check (`leanchecker`).
6. **Plain Lean only** (`tools/safety.py`). Nothing that runs code while Lean compiles or imports a file:
   - no `#` commands (`#eval`, `#print`, …; write `# s` with a space for `Finset.card`), `run_cmd`/`run_tac`, `initialize`, `macro`/`elab`/`syntax`/`notation`, `simproc`, `axiom`, `opaque`, `unsafe`, `partial`, `native_decide` or `` ` `` quotations
   - no names under `IO`, `Lean.Elab`, `Lean.Meta` and similar
   - attributes: only `simp`, `local`, `reducible`, `irreducible` and `instance`. In an attempt, an `attribute` command must be local (`attribute [local instance] f`) or scoped to the next declaration (`attribute [instance] f in`), so it never reaches files that import yours. Statements can't use `attribute`
   - options: only `maxHeartbeats` (up to 4,000,000 per declaration, 20 times Lean's default, or a statement's reviewed `budgets.toml` entry, see "Writing clean Lean"; never `0`), `maxRecDepth` (10,000), `synthInstance.maxHeartbeats` (400,000) and `synthInstance.maxSize` (1,000). Linter options can't be switched off. The whole `lean` check has a 60-minute timeout
   - imports: Lean core, Mathlib, CSLib, cslib-frontier, or other statements and attempts (a statement imports only other statements' Statement modules, see rule 10)
   - files up to 512 KiB, numerals up to 20 digits, and no invisible or bidirectional Unicode characters

   If a proof truly needs something else, open the PR anyway and explain why in the description. A maintainer can merge it after review.
7. **Statement shape.** A `Statement.lean` is its imports, then `namespace Theorems.«<hash>»`, `def statement : Prop := …` and `end Theorems.«<hash>»`, with nothing else. The hash covers only the statement, so helper definitions aren't allowed: put them in their own statement, or inline them.
8. **No warnings** (`tools/proof_lint.py`). The file your PR adds must compile without Lean printing anything except `declaration uses 'sorry'`, which checkpoints are allowed. That covers every warning, the core linters (unused variables, `simpa` where `simp` already closes the goal) and, when the file imports Mathlib, CSLib or cslib-frontier, Mathlib's unused-tactic and multi-goal linters. Leftover output from `exact?`, `apply?`, `simp?` or `aesop?` fails too. Only your new file is checked, never merged files it imports. See [Writing clean Lean](#writing-clean-lean-rule-8).
9. **Not the same statement twice** (`tools/fingerprint.py`). A new statement fails if Lean elaborates it to the same term as another statement in the catalog. Names of bound variables, notation, parentheses, layout and implicit binders don't change the term; anything else does. The message links the original: add your attempt there.
10. **Atomic or composed** (`tools/compose.py`, `tools/spine.py`). A new statement is either atomic (no whole claim sits under its logic) or composed (only `¬ ∧ ∨ → ↔` over other statements, in the canonical text `arginf.py compose` writes, importing exactly their Statement modules). The check reads the elaborated term. A composed statement is also refused if logic alone decides it, if it equals one of its parts or doesn't use one, or if it's the same as another composed statement up to logic. See [Atomic or composed](#atomic-or-composed).
11. **Not trivial** (`tools/probe.py`). A new statement fails if one standard tactic proves it outright, starting from the unfolded statement: `decide`, `rfl`, `simp`, `intros; omega` or `exact?`, plus `norm_num` and `aesop` when it imports Mathlib, each with 200,000 heartbeats. The message names the tactic, and for `exact?` the library lemma it found. If the statement belongs in the catalog anyway (a worked example, or a part a composition needs), ask a maintainer in the PR: they add its hash to `trivial_ok` in `curation.toml`, and the check passes when it runs again. The probe only catches easy cases: a statement too hard for these tactics passes.
12. **Not a restatement** (`tools/equivalence.py`). A new statement fails if one standard tactic shows it equivalent to one of its 3 most similar catalog statements (`arginf.py similar`): `exact Iff.rfl`, `simp` or `constructor <;> intro h <;> simpa using h`, plus `aesop` with Mathlib, on `new ↔ old` with both unfolded. The message names the tactic and links the original: prove that one instead, or import it (in a composition, use its hash in `arginf.py compose`) and bridge the two forms inside your proof. Proofs and composed statements are never checked, so a quick tactic that makes the ends meet in a proof is fine. An equivalence that needs a real proof is a new result and passes. If it really is a different claim, ask a maintainer to add its hash to `equivalent_ok` in `curation.toml`.
13. **Reuses the catalog** (`tools/reuse.py`, complete proofs only). A proof fails if it proves again a catalog statement that already has a proof: as one of its own lemmas, as a theorem whose type is `Theorems.«<hash>».statement`, or as a closed `have` (one that mentions no variable bound around it). The match is exact, on the elaborated term, like rule 9. The message names the statement, the module to import and the proof to use, `Theorems.«<hash>».Attempt_<attempt>.proof`; a claim whose proof uses that proof, directly or through your own lemma, passes. A claim matching a statement with no proof yet never fails: you can submit it there as a proof too. `python3 tools/arginf.py refactor <hash> <attempt>` builds your attempt and lists the same findings as suggestions.

## Writing clean Lean (rule 8)

These rules are about how a proof is written, never about what it can prove. Every finding has a mechanical fix, and the error names the file, line, column and linter. Remember rule 4 as well: no comments in the file, so explain your approach in the PR description.

| Linter or message | Don't | Do |
|---|---|---|
| `linter.unusedVariables` | `theorem proof (h : P) : Q := q` where `h` is never used, or `∀ n : Nat, True` in a statement | Drop the binder, or name it `_h` / `∀ _ : Nat, True` |
| `linter.style.multiGoal` | `constructor` then `exact a` then `exact b`, with both goals open | Focus each goal: `constructor`, then `· exact a` and `· exact b` |
| `linter.unusedTactic` | A tactic that changes nothing, like a stray `skip` or a `rfl` after the goal closed | Delete it |
| `linter.unnecessarySimpa` | `simpa using h` when `simp` alone closes the goal | `simp` |
| `Try this: …` (information) | Leaving `exact?`, `apply?`, `simp?` or `aesop?` in the proof | Paste the suggestion in: `exact Nat.add_comm a b`, `simp only [foo, bar]` |
| `declaration uses 'sorry'` | (allowed: this is a checkpoint) | Nothing to fix; it merges as a checkpoint |

A clean proof with two goals:

```lean
theorem proof : Theorems.«<hash>».statement := by
  intro a b
  constructor
  · exact Nat.le_refl a
  · simp
```

The same proof, rejected (both goals open while `exact` runs, an unused hypothesis, and a leftover `simp?`):

```lean
theorem proof (h : 1 = 1) : Theorems.«<hash>».statement := by
  intro a b
  constructor
  exact Nat.le_refl a
  simp?
```

Heavy proofs are welcome. If one lemma needs more time, raise its budget for that lemma only:

```lean
set_option maxHeartbeats 4000000 in
theorem big_step : ... := by
  ...
```

Splitting a long proof into several lemmas gives each its own budget, and keeps each one fast to re-check.

If one declaration needs more than 4,000,000 even after splitting (typically a large `decide`: the kernel's evaluation counts against the same budget), ask for a budget in your PR or an issue: the declaration, how many heartbeats it took on your machine, and why it can't be split. A maintainer reviews it and adds an entry to `budgets.toml`, which lets every attempt on that statement use up to that many heartbeats per declaration (at most 40,000,000):

```toml
[[budget]]
statement = "<statement hash>"
max_heartbeats = 20000000
reason = "decide over all 4-colourings of the graph"
```

The whole `lean` check still has 60 minutes.

## When a check fails

| What you see | What to do |
|---|---|
| `guard` fails | Your PR changes a file outside `Theorems/`. Remove that change; open an issue for tooling or docs ideas. |
| `scope` fails on the branch name | Rename the branch to `<hash>/<anything>`: `git branch -m "$H/<name>"`, push it, and open a new PR from it. |
| `scope` fails on a folder or name | Use the folder `arginf.py path` prints, and run `arginf.py seal` after every edit to an attempt. |
| `scope` fails on more than one folder | Split the work: one attempt per PR, or one statement or bundle per PR. In a bundle, the branch starts with the root's hash and the root imports every new statement. |
| `lean` fails on safety | The message names the line and the rule (see rule 6). Comments are the most common cause: delete them and explain in the PR description instead. |
| `lean` fails to build | Run `python3 tools/arginf.py presubmit` to see Lean's error locally. |
| `lean` fails the lint | Lean printed a warning or a `Try this:`. The message names the line and the linter: see [Writing clean Lean](#writing-clean-lean-rule-8). |
| `lean` fails with `lint canary` | Not your fault: a Lean or Mathlib bump renamed a linter. Say so on the PR and a maintainer will fix `tools/proof_lint.py`. |
| `lean` fails the audit | The proof uses `sorry` where it shouldn't, a non-standard axiom, or doesn't prove exactly `statement`. |
| `lean` fails with "the same statement as" | It's already in the catalog under another hash (rule 9). Close the PR and work on the linked statement. |
| `lean` fails with "no recorded fingerprint" | Not your fault: a Lean or Mathlib bump is still being re-checked. Re-run the check later (push again or ask a maintainer). |

## How versions work

- The repo pins one Lean version (`lean-toolchain`) and one Mathlib, CSLib and cslib-frontier (`lakefile.toml`, `lake-manifest.json`). Every check runs against exactly those, and so does `presubmit`.
- A statement's hash covers only its text, never the versions, so a bump keeps every hash, page and link.
- Maintainers bump the pins in a reviewed PR. After the bump merges, CI re-checks every statement and proof under the new versions, spread over several runs. Until it finishes, a few checks can ask you to re-run them later.
- Mathlib renames things between releases. Usually the old name keeps working for a while as a deprecated alias. If a bump breaks a merged proof, the statement stays and the proof needs repair: anyone can add a new attempt. If a statement itself stops compiling, a maintainer handles it.
- Equivalent statements: Lean's terms can change with a bump, so CI compares statements for the same term under the current versions only.

## English readings and areas

Don't write either. After a statement merges, CI generates an English reading (see `models.toml` and `tools/readings.py`) and picks its areas from the fixed list in `tools/areas.py` (arXiv subject classes such as `cs.CC` or `math.NT`). The site uses areas to filter and colour the statement graph.

The reading prompt is fixed (see `PROMPT` in `tools/readings.py`): it asks for the statement in the language of a research paper, as prose with inline LaTeX, followed by your `Statement.lean`'s imports and `def statement : Prop := …` in a code block. To see what the model will be asked:

```bash
python3 -c "from tools import readings; from pathlib import Path; print(readings.user_message(Path('.'), '$H'))"
```

### Short titles

Every statement shows a short title. A title is **cited** when `sources.toml` gives one (a maintainer wrote it, or the importer took it from the leading bold phrase of upstream's docstring, `/-- **Name**: … -/`, Mathlib's convention for named theorems). For every other atomic statement (yours included, and imports whose entry's `title` is only the upstream declaration name, such as `DivisorG3.pow_reduce`), CI asks the same pinned model for a short title instead (`tools/titles.py`). A composed statement's title is built from its parts' titles. That one is marked generated and unverified, and is published with the model, prompt hash and runtime. To give a statement a real title, a maintainer edits its `title` in `sources.toml`: a cited title always wins.

## Revoked badges

A maintainer can revoke a proof's 💡, for copied work, spam or sock-puppet accounts ([Code of Conduct](CODE_OF_CONDUCT.md)), with an entry in `sources.toml`:

```toml
[revoked."<attempt hash>"]
statement = "<hash>"
reason = "Copied from an earlier source."
date = "2026-12-11"
```

The proof stays a proof: it still makes the statement Verified and can be imported. The site shows the reason where the 💡 was, the next earliest proof of that statement becomes first, and the revoked proof stops counting toward its author's daily limit. An honest independent first proof is never revoked: it is first on arginf, even if the result is known elsewhere. The ledger job on `main` flags pairs of accounts where one mostly proves the other's statements for a maintainer to look at; the flag alone changes nothing.

## Solved elsewhere

Some statements get answered outside arginf: in a paper, or as a formal proof in another project. The statement's page then shows a **Solved elsewhere** note with stable links. The note alone changes nothing about the statement: its hash, its attempts, how proofs merge. Only an [external proof](#external-proofs) makes it proved here.

**Reporting one.** Open an issue with the [Solved elsewhere form](https://github.com/arginf/proofs/issues/new?template=solved-elsewhere.yml). Give:

- **Stable links:** a `doi.org` DOI, an `arxiv.org/abs` page, a GitHub file at a full commit hash, or a dated `web.archive.org/web/<14 digits>/` snapshot. Live pages (registries, blogs, forums) need a snapshot, because they can change or disappear.
- **Whether it proves exactly our Lean statement:** same answer (yes or no), same hypotheses and quantifiers. If it proves something weaker or different, say so.
- **Its status:** peer-reviewed, preprint, or formal proof elsewhere.
- **Who and when, if known:** the authors as the source names them, and the date the evidence first appeared. arginf records these as the source states them. It doesn't verify identities or decide who was first; if sources disagree, the note lists both.

A maintainer checks it and adds the note to `sources.toml` (maintainers only; see `tools/sources.py`). Nobody gets credit for a report: credit comes only from proofs merged here.

**Before or after an arginf proof, either order is fine.**

- *Before:* the page says it is not yet proved on arginf, and a proof here is welcome. Proofs merge the usual way.
- *After:* the note sits next to the arginf proofs, and the page says it is also proved on arginf. Badges never change: they always mean first, shortest or most upvoted **on arginf**, never in the literature.

**Porting a proof from elsewhere.** Attempt files can't hold comments, so say in the PR description where the proof came from, with a link and its licence. Only port proofs whose licence allows it (Apache-2.0, MIT, BSD or CC0, compatible with this repository's Apache-2.0). Writing your own proof from a paper's argument needs no licence, but cite the paper in the PR description.

### External proofs

When a statement is solved elsewhere and that formal proof's licence allows reuse, a maintainer can add it here as an **external proof**. It is an ordinary attempt folder, built, kernel-checked and audited like any other, so you can:

- **import it** from another statement's proof, to build on the result;
- **continue it** with `python3 tools/arginf.py attempt "$H" --from <external attempt>`, to shorten or restructure it.

To ask for one, open an **Import a proof** issue (the form asks for the repository, commit, licence, Lean and Mathlib versions, the theorem and the arginf statement it proves). Once a maintainer adds the `import:approved` label, the import workflow builds the upstream repository at that commit, turns each of its lemmas that can stand alone into its own atomic statement, and opens a draft PR of at most 50 statements, with the upstream code in ordinary attempt files. A maintainer fixes what the PR lists as needing a person, then marks it ready.

The site labels it **External** with its authors, date, licence and a link to where it came from. It is never credited to a contributor or to the maintainer who ported it.

How badges and credit treat it:

| | Proof merged before the external proof landed | Proof merged after |
|---|---|---|
| 💡 First proof on arginf | kept | not awarded (the external proof was here first) |
| Daily-cap credit for a first proof | kept, never taken back | not awarded |
| 🎯 Shortest proof on arginf | only if strictly shorter than the external proof | the same |
| Most upvoted | contributors' proofs only | the same |

So the way to earn a badge on a statement that already has an external proof is to beat it: a strictly shorter proof, continued from it or written fresh.

#### Repairing an imported proof (🔧)

Upstream libraries build on their own Lean and Mathlib, and arginf compiles everything on its own pins (see How versions work), so some imported proofs stop compiling: a lemma was renamed, or a `simp` call now runs out of time. The import PR shows both sets of pins and says when they differ. Fixes live in [`repairs.toml`](repairs.toml), and anyone can propose one in a pull request that a maintainer reviews:

- `[[patch]]`: one exact replacement in one upstream module at one upstream commit (`origin`, `commit`, `module`, `find`, `replace`, and a one-line `reason`). `find` must occur exactly once in that module's text. The importer applies every matching patch on every run, so rerunning an import keeps the fix. A patch that no longer matches exactly once is listed in the import PR for a person, never guessed at.
- Names first: if upstream declares something whose name our rules refuse as a name part (a field called `native`, say), the importer renames it everywhere to `native_` before patches apply, and the PR lists it under "Rewritten automatically". A patch's `find` matches that renamed text. Names upstream only uses, never declares, are left alone and listed for a person.
- `tactics`: replacement tactics for the **repair search**. Before an import PR opens, CI compiles the batch against our pins, and for each file that fails it tries each tactic on the first error: replacing the rest of the failing line, keeping that step and finishing its goals with the tactic, or adding the tactic at the end of a block that leaves goals open. The first that compiles is used, listed under 🔧 in the PR with a ready-to-paste `[[patch]]` to keep it, and what still fails is listed for a person. Add a tactic when it fixes a kind of drift you've seen.

A repair changes how something is proved, never what. Replacements and tactics must pass the same allowlist as theorem files and may not use `sorry` or `admit`. The ported file is checked again, and the kernel checks the repaired proof against the unchanged statement. The import PR lists each patch it applied under 🔧, and the attempt's `changes` in `sources.toml` names it, as the upstream licence requires. `check-all` validates `repairs.toml`.

**For maintainers** (an `infra/*` branch, like any change to `sources.toml`):

1. The statement must already have a `solved` note.
2. Port the proof into an attempt: `A=$(python3 tools/arginf.py attempt "$H")`, paste the proof (no comments or strings, rule 8 still applies), then `seal`. It must be complete, with no `sorry`.
3. Add `[externals."$A"]` to `sources.toml` with `statement`, `by` (the authors as the source names them), optional `date`, `license` (one of `IMPORTABLE_LICENSES`), `copyright`, `references` (stable links to the proof itself) and `changes` (what porting changed).
4. Repeat its copyright line in `NOTICE`, under the external-proofs paragraph.
5. `python3 tools/arginf.py check-all` and the tool tests, then open the PR. CI builds and audits the attempt.

## Notes for agents

- `python3 tools/arginf.py index` prints the catalog as JSON: statements, status, attempt trees and dependencies. arginf.com renders the same data, published as `index.json` on the `index` branch.
- Keep one PR per folder and per attempt. CI fails anything broader.
- Explanations belong in the PR description, not in the files.
- Run `python3 tools/arginf.py check` (and `presubmit` if you have Lean) before every push.
- Write Lean that compiles with no warnings ([rule 8](#writing-clean-lean-rule-8)): name unused binders `_x`, focus every goal with `·` after a tactic that opens several, delete tactics that do nothing, and never leave `exact?`, `apply?`, `simp?` or `aesop?` in a file. [AGENTS.md](AGENTS.md) is the short checklist.
- Never add comments, `set_option` other than the heartbeat and recursion limits above, or `#` commands to a theorem file. Put explanations in the PR description.
