"""Proof linting for new submissions (Python 3.11+, standard library only).

CI's `lean` check compiles the one file a contributor PR adds (its `Attempt.lean`, or its
`Statement.lean`) a second time with `lean --json` and the linters below switched on, and fails
on any message Lean prints except `declaration uses sorry` (checkpoints keep their `sorry`):

- every warning, including the core linters (unused variables, `simpa` where `simp` closes the
  goal, ...) and Mathlib's `linter.unusedTactic` and `linter.style.multiGoal` (a tactic run while
  several goals are open, instead of focusing each with `·`);
- every information message, such as the `Try this:` left behind by `exact?`, `simp?` or
  `apply?` (they search again on every build, slowly, and their answer can change);
- every error.

Only the PR's own file is linted, never merged files it imports, so tightening the rules never
breaks what is already on main. The rules restrict how a proof is written, never what it can
prove: each finding has a mechanical fix (rename to `_x`, drop the tactic, add `·`, paste the
suggestion).

Library linters exist only when their library is imported, so their options are `weak.` (Lean
ignores an unknown weak option, which keeps core-only files compiling). A silently ignored linter
would pass everything, so each run first compiles a canary with the file's own imports and fails
unless every expected linter fires on it. A Lean or Mathlib bump that renames a linter therefore
fails CI loudly; fix the names here.
"""

from __future__ import annotations

import json
import os
import subprocess
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any, TypeAlias

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import layout
except ImportError:  # pragma: no cover
    import layout  # type: ignore[no-redef, import-not-found]

# Linters in Lean core: always present, so set without `weak.` (a typo fails at once).
CORE_LINTERS = frozenset({"linter.unusedVariables", "linter.unnecessarySimpa"})
# Mathlib's (every Mathlib, CSLib and cslib-frontier module imports them through Mathlib.Init).
MATHLIB_LINTERS = frozenset({"linter.unusedTactic", "linter.style.multiGoal"})
LINT_OPTIONS: tuple[str, ...] = tuple(
    [f"-D{name}=true" for name in sorted(CORE_LINTERS)]
    + [f"-Dweak.{name}=true" for name in sorted(MATHLIB_LINTERS)]
)
# The only message a submission may print: checkpoints merge with `sorry` on purpose.
ALLOWED_KINDS = frozenset({"hasSorry"})
TIMEOUT_SECONDS = 1800
_MAX_LINES, _MAX_CHARS = 15, 1000

# Each declaration trips one linter; names are unlikely to collide with anything imported.
_CANARY_BODY = """
namespace ArginfLintCanary

theorem linterCanaryUnusedVariable (h : True) : True := trivial

theorem linterCanaryUnnecessarySimpa : True := by
  simpa using trivial

theorem linterCanaryMultiGoal : True ∧ True := by
  constructor
  trivial
  trivial

theorem linterCanaryUnusedTactic : True := by
  skip
  trivial

end ArginfLintCanary
"""

Runner: TypeAlias = Callable[[list[str], Path, "dict[str, str] | None"], tuple[int, str]]
_SubprocessRun: TypeAlias = Callable[..., "subprocess.CompletedProcess[str]"]


@dataclass(frozen=True, slots=True)
class Message:
    severity: str
    kind: str
    line: int
    column: int
    text: str


def _pos(raw: Any) -> tuple[int, int]:
    if isinstance(raw, dict):
        line, col = raw.get("line"), raw.get("column")
        if isinstance(line, int) and isinstance(col, int):
            return line, col
    return 0, 0


def parse_messages(output: str) -> list[Message]:
    """Lean's `--json` output, one message per line. Anything else becomes an error message,
    so unexpected output (a panic, a crash) fails the check instead of being dropped."""
    messages: list[Message] = []
    for line in output.splitlines():
        if not line.strip():
            continue
        try:
            raw = json.loads(line)
        except json.JSONDecodeError:
            raw = None
        if not isinstance(raw, dict) or not isinstance(raw.get("severity"), str):
            messages.append(Message("error", "[output]", 0, 0, line.strip()))
            continue
        kind, data = raw.get("kind"), raw.get("data")
        row, col = _pos(raw.get("pos"))
        messages.append(
            Message(
                severity=raw["severity"],
                kind=kind if isinstance(kind, str) else "[anonymous]",
                line=row,
                column=col,
                text=data if isinstance(data, str) else "",
            )
        )
    return messages


def _allowed(m: Message) -> bool:
    return m.severity == "warning" and m.kind in ALLOWED_KINDS


def _short(text: str) -> str:
    lines = text.strip().splitlines()[:_MAX_LINES]
    return "\n".join(lines)[:_MAX_CHARS]


def findings(label: str, returncode: int, output: str) -> list[str]:
    """Every message but `declaration uses sorry` is a finding; so is a failed run."""
    errors = [
        f"{label}:{m.line}:{m.column}: {m.severity} [{m.kind}]: {_short(m.text)}"
        for m in parse_messages(output)
        if not _allowed(m)
    ]
    if returncode != 0 and not errors:
        errors.append(f"{label}: lean exited with {returncode}")
    return errors


def command(root: Path, path: Path, core: bool) -> tuple[list[str], dict[str, str] | None]:
    """`lean --json` with the linters on. Core-only files use the fast path's outputs
    (`.lake/fast`, built first); everything else runs through `lake env` after `lake build`."""
    cmd = ["lean", "--json", *LINT_OPTIONS, str(path)]
    if core:
        return cmd, {**os.environ, "LEAN_PATH": str(root / ".lake" / "fast")}
    return ["lake", "env", *cmd], None


def run_lean(
    cmd: list[str],
    env: dict[str, str] | None,
    cwd: Path,
    run: _SubprocessRun = subprocess.run,
) -> tuple[int, str]:
    try:
        done = run(
            cmd,
            cwd=cwd,
            env=env,
            check=False,
            capture_output=True,
            text=True,
            timeout=TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired:
        return 124, f"lean timed out after {TIMEOUT_SECONDS} s"
    return done.returncode, done.stdout + done.stderr


def _default_runner(cmd: list[str], cwd: Path, env: dict[str, str] | None) -> tuple[int, str]:
    return run_lean(cmd, env, cwd)


def canary_source(text: str) -> str:
    """The canary, with the same imports as the file it vouches for."""
    imports = [ln.strip() for ln in text.splitlines() if ln.startswith("import ")]
    return "\n".join(imports) + "\n" + _CANARY_BODY


def expected_kinds(core: bool) -> frozenset[str]:
    return CORE_LINTERS if core else CORE_LINTERS | MATHLIB_LINTERS


def canary_errors(returncode: int, output: str, core: bool) -> list[str]:
    messages = parse_messages(output)
    errors = [
        f"lint canary failed to compile: {_short(m.text)}"
        for m in messages
        if m.severity == "error"
    ]
    if returncode != 0 and not errors:
        errors.append(f"lint canary: lean exited with {returncode}")
    missing = sorted(expected_kinds(core) - {m.kind for m in messages})
    if missing:
        errors.append(
            f"lint canary: {', '.join(missing)} did not fire. A Lean or Mathlib bump probably "
            "renamed it: update the linter names in tools/proof_lint.py (maintainers)"
        )
    return errors


def canary(root: Path, path: Path, core: bool, runner: Runner = _default_runner) -> list[str]:
    """Compile the canary with `path`'s imports; errors unless every expected linter fired."""
    src = root / ".lake" / "lint_canary.lean"
    src.parent.mkdir(parents=True, exist_ok=True)
    src.write_text(canary_source(path.read_text(encoding="utf-8")), encoding="utf-8")
    cmd, env = command(root, src, core)
    code, out = runner(cmd, root, env)
    return canary_errors(code, out, core)


def lint_file(root: Path, path: Path, core: bool, runner: Runner = _default_runner) -> list[str]:
    """Canary first (so a silent linter can't pass anything), then the file itself."""
    errors = canary(root, path, core, runner)
    if errors:
        return errors
    cmd, env = command(root, path, core)
    code, out = runner(cmd, root, env)
    try:
        label = path.relative_to(root).as_posix()
    except ValueError:
        label = str(path)
    return findings(label, code, out)


def target(root: Path, h: str, attempt: str | None) -> Path:
    """The file a contributor PR adds: its attempt, or (for a statement PR) its statement."""
    if attempt is not None:
        return root / layout.attempt_path(h, attempt)
    return layout.statement_dir(root, h) / "Statement.lean"
