# tools/

Python 3.11+, standard library only, strict type hints. Tests: `python3 -m unittest discover -s tools/tests -t .` (PR CI runs them).

- `arginf.py`: hashing, scope checks, attempts, `index` (index.json, version 2).
- `arginf.py presubmit`: CI's checks in CI's order, run locally: pinned toolchain (`lean --version` against `lean-toolchain`), then `branch_errors` (scope, folder, safety; shared with `check`), then the fast path or `full_check` (`lake build`, kernel re-check, audit). Cheap failures stop it before any Lean compiles. A checkpoint (with `sorry`) compiles but isn't audited, the same as in pr.yml. `presubmit()` takes the compile steps as arguments, so the tests never need Lean. It's only a preview: nothing is uploaded, and CI never trusts a contributor's local result or a self-reported hash. If pr.yml's steps change, change `presubmit` and its tests with them.
- `readings.py`: pinned model + llama.cpp runner. `prepare()` returns an `Engine` (verified binary + weights); `complete()` runs one deterministic completion. `statement_lean()` is the shared view of a statement that every model prompt uses.
- `areas.py`: area labels. `AREAS` is the fixed list (arXiv codes). `parse_codes()` keeps only known codes, in reply order, capped at `MAX_AREAS`; `embed()` re-checks them, so nothing but fixed labels reaches the site. Published as `areas.json` on the `index` branch and as `index.areaList` plus `theorem.areas = {codes, model, modelSha256, runtime, cpu, promptSha256} | null`.
- Changing `AREAS` or `PROMPT` changes `promptSha256`, so CI relabels every statement on the next merge (one short completion per statement, but the prompt is reprocessed each time, so check run time before growing the catalog or list a lot).
- Model output is untrusted text: `raw` stays in areas.json for audit and is never embedded in index.json; the site renders only codes from `areaList`.
