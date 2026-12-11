# Security

## Reporting a problem

Please report security problems privately through GitHub's [private vulnerability reporting](https://github.com/arginf/proofs/security/advisories/new), not in a public issue or PR. This covers both this repository and arginf.com. Tell us what you found and, if you can, the smallest PR or file that shows it. Please don't open a PR that demonstrates the problem against this repository: describe it in the report instead.

Copyright or licence concerns about content here are not security reports, but the same private channel works for them: see [Takedown requests](README.md#takedown-requests).

## What's in scope

- Any way to get a proof accepted that doesn't really prove its statement (for example, an extra axiom, a `sorry` that slips through, or a proof of a different statement).
- Any way to run code in CI, or to merge something outside the rules in [CONTRIBUTING.md](CONTRIBUTING.md), such as changing files outside `Theorems/` or getting around the daily caps or moderation.
- Any way to change what arginf.com shows without a merge, or to make the site render something other than the merged Lean, the fixed area labels, the generated readings and short titles, and the cited titles in `sources.toml`.
- Any way to take credit for someone else's work.

## How a proof is trusted

1. **Guard** (`tools/guard.py`, from `main`): contributors without write access may change files under `Theorems/` only. It runs on `pull_request_target`, never checks out or runs PR code, and reads the file list through the API, so a PR can't rewrite it. (`scope` below runs the PR's own copy of the tools and catches honest mistakes. `guard`, automerge and the checks on `main` are the enforcement.)
2. **Scope** (`tools/arginf.py check`): a PR adds files to one `Theorems/<ab>/<hash>/` folder only, at a fixed depth and in the shard its hash names, and names match hashes.
3. **Plain Lean** (`tools/safety.py`): nothing in a theorem folder can run code while Lean compiles or imports it, extend the parser, add axioms or change kernel options. This runs before any Lean is compiled, and automerge re-runs it from `main` on the PR's files before queueing.
4. **Kernel re-check** (`leanchecker`, shipped with the toolchain): every declaration is replayed in the kernel, without running initializers.
5. **Axiom audit**: the proof has exactly the type `statement` and depends only on `propext`, `Classical.choice` and `Quot.sound`.
6. **Merge queue**: automerge never merges directly. It enqueues the exact commit CI checked, and the queue re-runs the checks on that commit combined with `main` before merging.
7. **main** re-runs the plain-Lean check, build, kernel re-check and audit on everything each merge added before the site is updated, and opens an issue if verification fails. When the toolchain or Mathlib changes, `full-check.yml` rebuilds and re-audits every statement, and it also runs daily to pick up anything a cancelled run missed. Only passes are cached (in `audit-cache.json`, keyed by the toolchain and dependency versions), so a bump makes every statement pending again.

## Who merged what

Daily caps and earned credit come from the ledger (`tools/ledger.py`), which main builds from GitHub's own records: each automatically merged PR's `arginf:<kind>` label, its author and its merge time. Commit authors and commit titles are never trusted for this. Automerge reads the ledger from main's latest artifact through the Actions API, never from the public copy.

## Repository settings maintainers keep

- Actions: require approval to run workflows for all outside contributors; default `GITHUB_TOKEN` permission read-only; actions pinned by commit SHA.
- Rulesets: `main` allows no force pushes or deletions, requires the merge queue (merge method: merge; "only merge non-failing PRs"; wait 1 minute to batch, groups of up to 10), the checks `scope` and `lean` ("PR checks") and `guard` ("guard"), each pinned to the GitHub Actions source, and 0 approvals (automerge merges without one). Code-owner review for everything outside `Theorems/` is turned on once there is a second maintainer (GitHub never lets an author approve their own PR).
- Planned: `lint` ("lint": ruff, mypy, zizmor) becomes a required check once it has passed on a PR, and a ruleset will let only GitHub Actions push `index`.
- Labels `arginf:statement`, `arginf:checkpoint` and `arginf:proof` are applied only by automerge. Maintainers don't add them by hand: they are the ledger's record.
- The arginf GitHub App (variable `ARGINF_APP_ID`, secret `ARGINF_APP_KEY`) is installed on this repository only, with contents and pull requests write and actions read. Automerge enqueues with its token, because GitHub doesn't start the merge queue's checks for events caused by `GITHUB_TOKEN`.
- Private vulnerability reporting enabled.
- Secret scanning with push protection, Dependabot alerts and security updates, and CodeQL default setup (Actions and Python) enabled. Dependabot version updates (`.github/dependabot.yml`) open PRs for the pinned actions and lint tools; a maintainer reviews and merges them (`guard` lets Dependabot's own PRs through, automerge never merges them).
