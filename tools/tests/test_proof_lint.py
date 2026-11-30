"""Proof linting: new submissions compile with no warnings and no leftover messages.

User stories:
- As a maintainer, a new statement or attempt that compiles with a warning (unused variable,
  unused tactic, unfocused multi-goal step, `simpa` where `simp` closes the goal, leftover
  `exact?` output, ...) fails the `lean` check, so fragile or sloppy proofs don't merge.
- As a contributor, a checkpoint with `sorry` still passes: `declaration uses sorry` is the only
  message allowed.
- As a contributor, the failure tells me the file, line, column and the linter that fired.
- As a maintainer, merged files are never re-linted: only the PR's new file is checked.
- As a maintainer, if a Lean or Mathlib bump renames a linter, CI fails loudly (the canary)
  instead of silently passing everything.
- As a contributor, `arginf.py presubmit` runs the same lint after compiling, like CI.

These tests never need Lean: the runner is injected. `ProofLintLeanTests` at the bottom runs the
real `lean` when it is on PATH (CI's scope job has none, so it skips there).
"""

import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from tools import layout, proof_lint

H = "0123456789abcdef0123"


def msg(
    severity: str = "warning",
    kind: str = "linter.unusedVariables",
    data: str = "Variable name `h` is not explicitly referenced.\n\nHint: ...",
    line: int = 3,
    column: int = 4,
    file_name: str = "Attempt.lean",
) -> str:
    return json.dumps(
        {
            "caption": "",
            "data": data,
            "endPos": {"column": column + 1, "line": line},
            "fileName": file_name,
            "isSilent": False,
            "keepFullRange": False,
            "kind": kind,
            "pos": {"column": column, "line": line},
            "severity": severity,
        }
    )


SORRY = msg(kind="hasSorry", data="declaration uses `sorry`")


class FakeRunner:
    """Stands in for `lean --json`: records commands and replays canned output."""

    def __init__(self, outputs: list[tuple[int, str]]) -> None:
        self.outputs = list(outputs)
        self.calls: list[tuple[list[str], dict[str, str] | None]] = []
        self.sources: list[str] = []

    def __call__(self, cmd: list[str], cwd: Path, env: dict[str, str] | None) -> tuple[int, str]:
        self.calls.append((cmd, env))
        self.sources.append(Path(cmd[-1]).read_text(encoding="utf-8"))
        return self.outputs.pop(0)


class ParseTests(unittest.TestCase):
    def test_reads_one_json_message_per_line(self) -> None:
        [m] = proof_lint.parse_messages(msg() + "\n")
        self.assertEqual(
            m,
            proof_lint.Message(
                severity="warning",
                kind="linter.unusedVariables",
                line=3,
                column=4,
                text="Variable name `h` is not explicitly referenced.\n\nHint: ...",
            ),
        )

    def test_blank_lines_are_ignored(self) -> None:
        self.assertEqual(len(proof_lint.parse_messages(f"\n{msg()}\n\n{SORRY}\n")), 2)

    def test_non_json_output_is_kept_as_an_error_not_dropped(self) -> None:
        [m] = proof_lint.parse_messages("PANIC at something\n")
        self.assertEqual(m.severity, "error")
        self.assertIn("PANIC", m.text)

    def test_json_that_is_not_a_message_is_an_error(self) -> None:
        for line in ("[1, 2]", '{"severity": 3}', '"text"'):
            with self.subTest(line=line):
                [m] = proof_lint.parse_messages(line)
                self.assertEqual(m.severity, "error")

    def test_missing_position_reads_as_line_zero(self) -> None:
        raw = json.dumps({"severity": "warning", "kind": "k", "data": "d"})
        [m] = proof_lint.parse_messages(raw)
        self.assertEqual((m.line, m.column), (0, 0))


class ClassifyTests(unittest.TestCase):
    def test_clean_output_passes(self) -> None:
        self.assertEqual(proof_lint.findings("A.lean", 0, ""), [])

    def test_sorry_is_the_only_allowed_message(self) -> None:
        self.assertEqual(proof_lint.findings("A.lean", 0, SORRY), [])

    def test_every_warning_fails_and_names_file_position_and_linter(self) -> None:
        [err] = proof_lint.findings("Theorems/x/Attempt.lean", 0, msg())
        self.assertIn("Theorems/x/Attempt.lean:3:4", err)
        self.assertIn("linter.unusedVariables", err)
        self.assertIn("Variable name `h`", err)

    def test_information_messages_fail_too(self) -> None:
        out = msg(severity="information", kind="[anonymous]", data="Try this: exact foo")
        [err] = proof_lint.findings("A.lean", 0, out)
        self.assertIn("Try this", err)

    def test_errors_fail(self) -> None:
        out = msg(severity="error", kind="[anonymous]", data="unknown identifier")
        self.assertEqual(len(proof_lint.findings("A.lean", 1, out)), 1)

    def test_sorry_as_an_error_is_not_excused(self) -> None:
        out = msg(severity="error", kind="hasSorry", data="declaration uses `sorry`")
        self.assertEqual(len(proof_lint.findings("A.lean", 1, out)), 1)

    def test_nonzero_exit_with_no_message_still_fails(self) -> None:
        [err] = proof_lint.findings("A.lean", 137, "")
        self.assertIn("137", err)

    def test_only_the_first_lines_of_a_long_message_are_kept(self) -> None:
        long = "\n".join(f"line {i}" for i in range(100))
        [err] = proof_lint.findings("A.lean", 0, msg(data=long))
        self.assertLess(len(err), 1200)


class OptionsTests(unittest.TestCase):
    def test_linters_are_switched_on_explicitly(self) -> None:
        opts = proof_lint.LINT_OPTIONS
        self.assertIn("-Dlinter.unusedVariables=true", opts)
        self.assertIn("-Dweak.linter.unusedTactic=true", opts)
        self.assertIn("-Dweak.linter.style.multiGoal=true", opts)

    def test_library_linters_are_weak_so_core_only_files_still_compile(self) -> None:
        # Mathlib's linters don't exist without Mathlib; `weak.` skips an unknown option.
        for opt in proof_lint.LINT_OPTIONS:
            name = opt.removeprefix("-D").split("=", 1)[0]
            if name.removeprefix("weak.") in proof_lint.CORE_LINTERS:
                self.assertFalse(name.startswith("weak."), opt)
            else:
                self.assertTrue(name.startswith("weak."), opt)

    def test_mathlib_style_set_and_batteries_runlinter_are_not_enabled(self) -> None:
        joined = " ".join(proof_lint.LINT_OPTIONS)
        self.assertNotIn("mathlibStandardSet", joined)
        self.assertNotIn("linter.all", joined)


class CommandTests(unittest.TestCase):
    def test_core_mode_runs_plain_lean_with_the_fast_path_outputs(self) -> None:
        root = Path(tempfile.mkdtemp())
        cmd, env = proof_lint.command(root, Path("A.lean"), core=True)
        self.assertEqual(cmd[:2], ["lean", "--json"])
        self.assertIsNotNone(env)
        assert env is not None
        self.assertEqual(env["LEAN_PATH"], str(root / ".lake" / "fast"))

    def test_lake_mode_runs_through_lake_env(self) -> None:
        cmd, env = proof_lint.command(Path("/r"), Path("A.lean"), core=False)
        self.assertEqual(cmd[:4], ["lake", "env", "lean", "--json"])
        self.assertIsNone(env)

    def test_options_come_before_the_file(self) -> None:
        cmd, _ = proof_lint.command(Path("/r"), Path("A.lean"), core=False)
        self.assertEqual(cmd[-1], "A.lean")
        for opt in proof_lint.LINT_OPTIONS:
            self.assertIn(opt, cmd[:-1])


class CanaryTests(unittest.TestCase):
    def test_canary_uses_the_files_own_imports(self) -> None:
        text = (
            f"import {layout.statement_module(H)}\nimport Mathlib.Data.Nat.Basic\n\nnamespace X\n"
        )
        src = proof_lint.canary_source(text)
        self.assertTrue(
            src.startswith(f"import {layout.statement_module(H)}\nimport Mathlib.Data.Nat.Basic\n")
        )
        self.assertNotIn("namespace X", src)

    def test_core_canary_expects_only_core_linters(self) -> None:
        self.assertEqual(proof_lint.expected_kinds(core=True), proof_lint.CORE_LINTERS)

    def test_library_canary_expects_mathlib_linters_too(self) -> None:
        kinds = proof_lint.expected_kinds(core=False)
        self.assertIn("linter.unusedTactic", kinds)
        self.assertIn("linter.style.multiGoal", kinds)
        self.assertTrue(proof_lint.CORE_LINTERS <= kinds)

    def test_canary_passes_when_every_expected_linter_fires(self) -> None:
        out = "\n".join(msg(kind=k) for k in proof_lint.expected_kinds(core=False))
        self.assertEqual(proof_lint.canary_errors(0, out, core=False), [])

    def test_canary_fails_when_a_linter_is_silent(self) -> None:
        out = msg(kind="linter.unusedVariables")
        [err] = proof_lint.canary_errors(0, out, core=False)
        self.assertIn("linter.style.multiGoal", err)
        self.assertIn("linter.unusedTactic", err)
        self.assertIn("tools/proof_lint.py", err)

    def test_canary_fails_on_a_compile_error(self) -> None:
        out = "\n".join(msg(kind=k) for k in proof_lint.expected_kinds(core=True))
        out += "\n" + msg(severity="error", kind="[anonymous]", data="unknown module")
        self.assertTrue(proof_lint.canary_errors(1, out, core=True))


def folder_with_file(text: str) -> tuple[Path, Path]:
    root = Path(tempfile.mkdtemp())
    path = root / layout.attempt_path(H, "ba98765432100123abcd")
    path.parent.mkdir(parents=True)
    path.write_text(text, encoding="utf-8")
    return root, path


ATTEMPT = "\n".join(
    [
        f"import {layout.statement_module(H)}",
        "",
        "namespace N",
        "",
        "theorem proof : True := trivial",
    ]
    + ["", "end N", ""]
)


class LintFileTests(unittest.TestCase):
    def canary_ok(self, core: bool) -> tuple[int, str]:
        return 0, "\n".join(msg(kind=k) for k in proof_lint.expected_kinds(core=core))

    def test_runs_the_canary_then_the_file(self) -> None:
        root, path = folder_with_file(ATTEMPT)
        run = FakeRunner([self.canary_ok(False), (0, "")])
        self.assertEqual(proof_lint.lint_file(root, path, core=False, runner=run), [])
        self.assertEqual(len(run.calls), 2)
        self.assertIn("linterCanary", run.sources[0])
        self.assertEqual(run.sources[1], ATTEMPT)

    def test_canary_failure_stops_before_linting_the_file(self) -> None:
        root, path = folder_with_file(ATTEMPT)
        run = FakeRunner([(0, "")])
        errors = proof_lint.lint_file(root, path, core=False, runner=run)
        self.assertEqual(len(run.calls), 1)
        self.assertTrue(errors)

    def test_file_findings_are_reported_with_a_relative_path(self) -> None:
        root, path = folder_with_file(ATTEMPT)
        run = FakeRunner([self.canary_ok(True), (0, msg())])
        [err] = proof_lint.lint_file(root, path, core=True, runner=run)
        self.assertTrue(err.startswith(str(path.relative_to(root))), err)

    def test_canary_file_is_outside_theorems(self) -> None:
        root, path = folder_with_file(ATTEMPT)
        run = FakeRunner([self.canary_ok(True), (0, "")])
        proof_lint.lint_file(root, path, core=True, runner=run)
        canary = Path(run.calls[0][0][-1])
        self.assertEqual(canary.parent, root / ".lake")
        self.assertNotIn("Theorems", canary.parts)


class CanaryOnlyTests(unittest.TestCase):
    """Toolchain, Mathlib and linter changes have no new file to lint: the canary alone runs,
    with the imports of a statement from the build, so a renamed linter fails that PR."""

    def test_canary_only_runs_one_lean_process(self) -> None:
        root, path = folder_with_file(ATTEMPT)
        out = "\n".join(msg(kind=k) for k in proof_lint.expected_kinds(core=False))
        run = FakeRunner([(0, out)])
        self.assertEqual(proof_lint.canary(root, path, core=False, runner=run), [])
        self.assertEqual(len(run.calls), 1)
        self.assertIn("linterCanary", run.sources[0])

    def test_canary_only_reports_a_silent_linter(self) -> None:
        root, path = folder_with_file(ATTEMPT)
        run = FakeRunner([(0, msg(kind="linter.unusedVariables"))])
        self.assertTrue(proof_lint.canary(root, path, core=False, runner=run))


class TargetTests(unittest.TestCase):
    def test_an_attempt_pr_lints_only_its_attempt(self) -> None:
        root = Path("/r")
        self.assertEqual(
            proof_lint.target(root, H, "ba98765432100123abcd"),
            root / layout.attempt_path(H, "ba98765432100123abcd"),
        )

    def test_a_statement_pr_lints_its_statement(self) -> None:
        root = Path("/r")
        self.assertEqual(
            proof_lint.target(root, H, None), layout.statement_dir(root, H) / "Statement.lean"
        )


@unittest.skipUnless(shutil.which("lean"), "needs the pinned `lean` on PATH")
class ProofLintLeanTests(unittest.TestCase):
    """Runs the real `lean` (core only, no Mathlib) on small files."""

    def lint(self, body: str) -> list[str]:
        root = Path(tempfile.mkdtemp())
        (root / ".lake" / "fast").mkdir(parents=True)
        path = root / "A.lean"
        path.write_text(body, encoding="utf-8")
        code, out = proof_lint.run_lean(*proof_lint.command(root, path, core=True), root)
        return proof_lint.findings("A.lean", code, out)

    def test_clean_proof_passes(self) -> None:
        self.assertEqual(
            self.lint("theorem t : ∀ n : Nat, n + 0 = n := fun n => Nat.add_zero n\n"), []
        )

    def test_checkpoint_with_sorry_passes(self) -> None:
        self.assertEqual(self.lint("theorem t : ∀ n : Nat, n + 0 = n := by\n  sorry\n"), [])

    def test_unused_variable_fails(self) -> None:
        [err] = self.lint("theorem t (h : 1 = 1) : True := trivial\n")
        self.assertIn("linter.unusedVariables", err)

    def test_unused_binder_in_a_statement_fails(self) -> None:
        [err] = self.lint("def statement : Prop :=\n  ∀ n : Nat, True\n")
        self.assertIn("linter.unusedVariables", err)

    def test_unnecessary_simpa_fails(self) -> None:
        [err] = self.lint("theorem t : 1 + 0 = 1 := by\n  simpa using rfl\n")
        self.assertIn("linter.unnecessarySimpa", err)

    def test_leftover_exact_question_fails(self) -> None:
        [err] = self.lint("theorem t (n : Nat) : n + 0 = n := by\n  exact?\n")
        self.assertIn("Try this", err)

    def test_core_canary_passes_with_real_lean(self) -> None:
        root = Path(tempfile.mkdtemp())
        (root / ".lake" / "fast").mkdir(parents=True)
        src = root / ".lake" / "canary.lean"
        src.write_text(proof_lint.canary_source("import Init\n"), encoding="utf-8")
        code, out = proof_lint.run_lean(*proof_lint.command(root, src, core=True), root)
        self.assertEqual(proof_lint.canary_errors(code, out, core=True), [])


class RunLeanTests(unittest.TestCase):
    def test_timeout_is_reported_not_raised(self) -> None:
        def boom(*_a: object, **_k: object) -> subprocess.CompletedProcess[str]:
            raise subprocess.TimeoutExpired(cmd="lean", timeout=1)

        code, out = proof_lint.run_lean(["lean"], None, Path("."), run=boom)
        self.assertNotEqual(code, 0)
        self.assertIn("timed out", out)


if __name__ == "__main__":
    unittest.main()
