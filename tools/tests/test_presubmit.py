"""`arginf.py presubmit`: one command that runs CI's checks locally before you push.

User stories:
- As a contributor, one command tells me whether CI is likely to pass, in the order CI checks.
- If my Lean toolchain isn't the pinned one, I'm told before anything compiles.
- A scope or safety error stops the run before any Lean is compiled.
- Core-only folders use the fast path; anything else does a full build, kernel re-check and audit.
- The result is a local preview only: nothing is uploaded, and CI re-runs every check.
"""

import contextlib
import io
import unittest
from pathlib import Path

from tools import arginf, layout
from tools.tests.test_arginf import complete, repo

PINNED = "leanprover/lean4:v4.36.0-rc2\n"
LEAN_OK = "Lean (version 4.36.0-rc2, x86_64-unknown-linux-gnu, commit abc, Release)\n"
LEAN_OLD = "Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit def, Release)\n"


class Recorder:
    """Stands in for the compile steps, recording what presubmit asked for."""

    def __init__(self, fast_errors: tuple[str, ...] = (), fast_applies: bool = True) -> None:
        self.fast_result: list[str] | None = list(fast_errors) if fast_applies else None
        self.full_result: list[str] = []
        self.calls: list[tuple[str, str, str | None]] = []

    def fast(self, root: Path, h: str, attempt: str | None) -> list[str] | None:
        self.calls.append(("fast", h, attempt))
        return self.fast_result

    def full(self, root: Path, h: str) -> list[str]:
        self.calls.append(("full", h, None))
        return self.full_result


def setup(
    imports: tuple[str, ...] = ("Init",), term: str | None = "fun n => Nat.add_zero n"
) -> tuple[Path, str, str, list[str]]:
    root = repo()
    (root / "lean-toolchain").write_text(PINNED)
    h = arginf.new_theorem(root, "∀ n : Nat, n + 0 = n", imports=imports)
    if term is None:
        a = arginf.start_attempt(root, h, None)
        f = layout.attempt_dir(root, h, a) / "Attempt.lean"
        f.write_text(f.read_text().replace("sorry", "intro n\n  sorry"))
        a = arginf.seal_attempt(f.parent)
    else:
        a = complete(root, h, term)
    changed = [str(p.relative_to(root)) for p in layout.attempt_dir(root, h, a).iterdir()]
    return root, h, a, changed


class ToolchainTests(unittest.TestCase):
    def test_pinned_version_reads_the_toolchain_file(self) -> None:
        self.assertEqual(arginf.pinned_version(PINNED), "4.36.0-rc2")

    def test_matching_toolchain_passes(self) -> None:
        self.assertEqual(arginf.toolchain_errors(PINNED, LEAN_OK), [])

    def test_mismatch_names_both_versions(self) -> None:
        [err] = arginf.toolchain_errors(PINNED, LEAN_OLD)
        self.assertIn("4.36.0-rc2", err)
        self.assertIn("4.35.0", err)

    def test_missing_lean_points_to_elan(self) -> None:
        [err] = arginf.toolchain_errors(PINNED, None)
        self.assertIn("elan", err)

    def test_unreadable_version_output_is_an_error(self) -> None:
        self.assertEqual(len(arginf.toolchain_errors(PINNED, "garbage")), 1)


class PresubmitTests(unittest.TestCase):
    def test_core_only_proof_uses_the_fast_path_with_its_attempt(self) -> None:
        root, h, a, changed = setup()
        rec = Recorder()
        errors = arginf.presubmit(root, changed, f"{h}/{a}", LEAN_OK, rec.fast, rec.full)
        self.assertEqual(errors, [])
        self.assertEqual(rec.calls, [("fast", h, a)])

    def test_checkpoint_with_sorry_is_compiled_without_auditing_it(self) -> None:
        root, h, a, changed = setup(term=None)
        rec = Recorder()
        self.assertEqual(
            arginf.presubmit(root, changed, f"{h}/{a}", LEAN_OK, rec.fast, rec.full), []
        )
        self.assertEqual(rec.calls, [("fast", h, None)])

    def test_mathlib_folder_falls_back_to_the_full_build(self) -> None:
        root, h, a, changed = setup()
        rec = Recorder(fast_applies=False)
        self.assertEqual(
            arginf.presubmit(root, changed, f"{h}/{a}", LEAN_OK, rec.fast, rec.full), []
        )
        self.assertEqual(rec.calls, [("fast", h, a), ("full", h, None)])

    def test_compile_errors_are_reported(self) -> None:
        root, h, a, changed = setup()
        rec = Recorder(fast_errors=("boom",))
        self.assertEqual(
            arginf.presubmit(root, changed, f"{h}/{a}", LEAN_OK, rec.fast, rec.full), ["boom"]
        )

    def test_scope_error_stops_before_compiling(self) -> None:
        root, h, a, changed = setup()
        rec = Recorder()
        errors = arginf.presubmit(
            root, changed + ["README.md"], f"{h}/{a}", LEAN_OK, rec.fast, rec.full
        )
        self.assertTrue(errors)
        self.assertEqual(rec.calls, [])

    def test_safety_error_stops_before_compiling(self) -> None:
        root, h, a, changed = setup()
        f = layout.attempt_dir(root, h, a) / "Attempt.lean"
        f.write_text(f.read_text() + "\nrun_cmd pure ()\n")
        rec = Recorder()
        self.assertTrue(arginf.presubmit(root, changed, f"{h}/{a}", LEAN_OK, rec.fast, rec.full))
        self.assertEqual(rec.calls, [])

    def test_wrong_toolchain_stops_before_compiling(self) -> None:
        root, h, a, changed = setup()
        rec = Recorder()
        errors = arginf.presubmit(root, changed, f"{h}/{a}", LEAN_OLD, rec.fast, rec.full)
        self.assertEqual(len(errors), 1)
        self.assertEqual(rec.calls, [])

    def test_nothing_to_compile_without_a_theorem_branch(self) -> None:
        root, _h, _a, changed = setup()
        rec = Recorder()
        self.assertTrue(arginf.presubmit(root, changed, "main", LEAN_OK, rec.fast, rec.full))
        self.assertEqual(rec.calls, [])


class NoteTests(unittest.TestCase):
    def test_note_says_ci_is_the_only_source_of_truth(self) -> None:
        self.assertIn("CI", arginf.PRESUBMIT_NOTE)
        self.assertIn("nothing is uploaded", arginf.PRESUBMIT_NOTE)

    def test_cli_prints_the_note(self) -> None:
        err = io.StringIO()
        with contextlib.redirect_stderr(err), contextlib.suppress(SystemExit):
            arginf.main(["presubmit", "--help"])
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.suppress(SystemExit):
            arginf.main(["presubmit", "--help"])
        self.assertIn("CI", out.getvalue() + err.getvalue())


if __name__ == "__main__":
    unittest.main()
