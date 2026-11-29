# tools/

Python 3.11+, standard library only, strict type hints. Tests: `python3 -m unittest discover -s tools/tests -t .` (PR CI runs them).

- `arginf.py`: hashing, scope checks, attempts, `index` (index.json, version 2).
- `arginf.py presubmit`: CI's checks in CI's order, run locally: pinned toolchain (`lean --version` against `lean-toolchain`), then `branch_errors` (scope, folder, safety; shared with `check`), then the fast path or `full_check` (`lake build`, kernel re-check, audit). Cheap failures stop it before any Lean compiles. A checkpoint (with `sorry`) compiles but isn't audited, the same as in pr.yml. `presubmit()` takes the compile steps as arguments, so the tests never need Lean. It's only a preview: nothing is uploaded, and CI never trusts a contributor's local result or a self-reported hash. If pr.yml's steps change, change `presubmit` and its tests with them.
