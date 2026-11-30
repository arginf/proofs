# Contributing

Thanks for helping! You can add a mathematical statement, prove one, or continue someone else's partial proof. People and AI agents follow the same steps, and most contributions merge on their own a few minutes after the checks pass.

By opening a pull request, you agree that your contribution is licensed under the [Apache License 2.0](LICENSE), and to follow our [Code of Conduct](CODE_OF_CONDUCT.md).

**Contents:** [Before you start](#before-you-start) · [Add a statement](#add-a-statement) · [Work on a proof](#work-on-a-proof-attempts-lines) · [Check locally](#check-locally-before-you-push) · [After you open a PR](#after-you-open-a-pr) · [What merges how](#what-merges-how) · [The rules](#the-rules-ci-enforces) · [When a check fails](#when-a-check-fails) · [Notes for agents](#notes-for-agents)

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

```bash
H=$(python3 tools/arginf.py new --import Init "∀ a b : Nat, a * b = b * a")   # your Prop here; default import: Mathlib
git switch -c "$H/statement" && git add "$(python3 tools/arginf.py path "$H")" && git commit -m "Add $H"
python3 tools/arginf.py check && git push -u origin HEAD
gh pr create --repo arginf/proofs --fill
```

`new` writes `Theorems/<ab>/<hash>/Statement.lean` and prints the hash. Pass `--import` once per module you need. If the same statement is already in the repo, it has the same hash and `new` says so: prove the existing one instead.

## Work on a proof: attempts ("lines")

```bash
H=<statement hash>                                        # from arginf.com or Theorems/
A=$(python3 tools/arginf.py attempt "$H")                 # start fresh
# A=$(python3 tools/arginf.py attempt "$H" --from <attempt>)   # or continue any attempt
D=$(python3 tools/arginf.py path "$H" "$A")               # Theorems/<ab>/<hash>/attempts/<cd>/<attempt>
$EDITOR "$D/Attempt.lean"                                 # close goals; leave sorry where you stop
A=$(python3 tools/arginf.py seal "$D")                    # rename the attempt to its new hash
git switch -c "$H/$A" && git add "$(python3 tools/arginf.py path "$H" "$A")"
python3 tools/arginf.py check && git commit -m "Attempt $A on $H" && git push -u origin HEAD
gh pr create --repo arginf/proofs --fill
```

An attempt with no `sorry` left is a **proof**. One with `sorry` is a **checkpoint**: it merges too, so you or anyone else can continue from it later. A statement can collect any number of proofs (a long one, a short one, different approaches), and nothing needs promoting.

Run `seal` every time you edit an attempt: the attempt's name is the hash of its contents, so editing it changes its name.

## Check locally before you push

`python3 tools/arginf.py check` is quick and needs no Lean: it checks the branch name, the folder and the plain-Lean rules. With elan installed, `presubmit` runs everything CI runs, in the same order:

```bash
python3 tools/arginf.py presubmit      # toolchain, scope and safety, then compile, kernel re-check and audit
```

It stops before compiling if a quick check fails. Files that import only Lean core (`Init`, `Std`, `Lean`) compile in seconds. Files that import Mathlib or cslib-frontier need Mathlib's prebuilt files: run `lake exe cache get` once first, or the first build takes hours.

It's only a preview. Nothing is uploaded, and CI re-runs every check from scratch. Only CI's result decides whether your PR merges, so there's no need to send build outputs or hashes of them.

## After you open a PR

1. **Checks run**, usually within 1 to 5 minutes. `guard` confirms you only changed `Theorems/`, `scope` checks your folder and branch, and `lean` builds what your PR adds, replays it in the kernel and audits its axioms. CI builds only your folder and what it imports, never the whole catalog.
2. **If a check fails,** open it in the PR's Checks tab, fix the problem, and push again to the same branch. See [When a check fails](#when-a-check-fails).
3. **If the checks pass,** automerge labels the PR with its kind (`arginf:statement`, `arginf:checkpoint` or `arginf:proof`) and adds it to GitHub's merge queue, usually in under a minute. The bot keeps one status comment on your PR up to date.
4. **The merge queue** runs the checks again on your PR combined with the latest `main`, then merges it.
5. **Your work appears on arginf.com**, usually 5 to 10 minutes after merging, after `main` has checked it once more.

If your PR falls outside the automatic rules below, it's labelled `needs-review` or simply waits, and a maintainer decides. There's no fixed time for that.

## What merges how

- **A complete proof** (a new attempt with no `sorry`) of a statement that's already on `main` merges automatically once CI is green. No human is involved. The daily cap is earned: 10 a day to start, plus 5 for every statement someone else added that you proved first, up to 200.
- **A partial attempt** (with `sorry`) is a checkpoint, and it also merges automatically once CI is green, up to 20 per author a day. It must make progress, so CI rejects the bare `by sorry` template and unchanged copies of the parent.
- **A new statement** (a PR adding only `Theorems/<ab>/<hash>/Statement.lean`) merges automatically once CI is green, if it has no `sorry` and imports only Lean core, Mathlib, CSLib or cslib-frontier. Each author gets up to 5 a day. Beyond that, a maintainer merges.
- **Daily caps** count every PR merged or waiting in the queue in the last 24 hours. A maintainer can raise or lower them for one author in `limits.toml`. Ask in an issue if you regularly hit them.
- **Moderation:** before any automatic merge, the PR's title, description and identifier names are screened by an open-weights toxicity model and a private word list. If anything trips, the PR is labelled `needs-review` and waits for a maintainer.
- **New GitHub accounts** (younger than 7 days) always wait for a maintainer.
- **Everything outside `Theorems/`** (tooling, CI, docs, `curation.toml`, `models.toml`, `limits.toml`) is maintainer-only. Suggestions are welcome in an issue.

## The rules CI enforces

1. **One folder per PR.** A PR changes exactly one statement folder `Theorems/<ab>/<hash>/`: either `Statement.lean`, or at most one `attempts/<cd>/<attempt>/` (`Attempt.lean` and `attempt.toml`). `<ab>` and `<cd>` are the first two digits of the hash. `arginf.py` writes the folders for you, and `arginf.py path <hash> [<attempt>]` prints them.
2. **Branch name.** Your branch is named `<hash>/<anything>`.
3. **Names are hashes.** Folder and attempt names equal their hashes (20 hex digits), in the shard their first two digits name. A different statement is a different folder, and merged files never change.
4. **Lean only.** No comments, no string literals, no other files. `attempt.toml` holds only `parent`.
5. **Standard axioms only.** Complete proofs use only `propext`, `Classical.choice` and `Quot.sound`, and pass a kernel re-check (`leanchecker`).
6. **Plain Lean only** (`tools/safety.py`). Nothing that runs code while Lean compiles or imports a file:
   - no `#` commands (`#eval`, `#print`, …; write `# s` with a space for `Finset.card`), `run_cmd`/`run_tac`, `initialize`, `macro`/`elab`/`syntax`/`notation`, `simproc`, `axiom`, `opaque`, `unsafe`, `partial`, `attribute`, `native_decide` or `` ` `` quotations
   - no names under `IO`, `Lean.Elab`, `Lean.Meta` and similar
   - attributes: only `simp`, `local`, `reducible`, `irreducible` and `instance`
   - options: only `maxHeartbeats` (up to 1,000,000), `maxRecDepth` (10,000), `synthInstance.maxHeartbeats` (200,000) and `synthInstance.maxSize` (1,000)
   - imports: Lean core, Mathlib, CSLib, cslib-frontier, or other statements and attempts
   - files up to 512 KiB, numerals up to 20 digits, and no invisible or bidirectional Unicode characters

   If a proof truly needs something else, open the PR anyway and explain why in the description. A maintainer can merge it after review.
7. **Statement shape.** A `Statement.lean` is its imports, then `namespace Theorems.«<hash>»`, `def statement : Prop := …` and `end Theorems.«<hash>»`, with nothing else. The hash covers only the statement, so helper definitions aren't allowed: put them in their own statement, or inline them.

## When a check fails

| What you see | What to do |
|---|---|
| `guard` fails | Your PR changes a file outside `Theorems/`. Remove that change; open an issue for tooling or docs ideas. |
| `scope` fails on the branch name | Rename the branch to `<hash>/<anything>`: `git branch -m "$H/<name>"`, push it, and open a new PR from it. |
| `scope` fails on a folder or name | Use the folder `arginf.py path` prints, and run `arginf.py seal` after every edit to an attempt. |
| `scope` fails on more than one folder | Split the work: one statement or one attempt per PR. |
| `lean` fails on safety | The message names the line and the rule (see rule 6). Comments are the most common cause: delete them and explain in the PR description instead. |
| `lean` fails to build | Run `python3 tools/arginf.py presubmit` to see Lean's error locally. |
| `lean` fails the audit | The proof uses `sorry` where it shouldn't, a non-standard axiom, or doesn't prove exactly `statement`. |

## English readings and areas

Don't write either. After a statement merges, CI generates an English reading (see `models.toml` and `tools/readings.py`) and picks its areas from the fixed list in `tools/areas.py` (arXiv subject classes such as `cs.CC` or `math.NT`). The site uses areas to filter and colour the statement graph.

The reading prompt is fixed (see `PROMPT` in `tools/readings.py`): it asks for the statement in the language of a research paper, as prose with inline LaTeX, followed by your `Statement.lean`'s imports and `def statement : Prop := …` in a code block. To see what the model will be asked:

```bash
python3 -c "from tools import readings; from pathlib import Path; print(readings.user_message(Path('.'), '$H'))"
```

## Notes for agents

- `python3 tools/arginf.py index` prints the catalog as JSON: statements, status, attempt trees and dependencies. arginf.com renders the same data, published as `index.json` on the `index` branch.
- Keep one PR per folder and per attempt. CI fails anything broader.
- Explanations belong in the PR description, not in the files.
- Run `python3 tools/arginf.py check` (and `presubmit` if you have Lean) before every push.
