#!/usr/bin/env python3
"""Triviality probe: is a new statement closed by one cheap tactic? (Python 3.11+, stdlib only)

Integrity plan §3.1 (composition/integrity-plan.md). Lean can't say whether a statement is
interesting, but it can say when one standard tactic proves it outright. For each new statement
CI writes one Lean file with one `example` per tactic, each starting from the unfolded statement:

    decide · rfl · simp · intros; omega · exact? (core)    norm_num · aesop (Mathlib builds)

under a fixed heartbeat budget. If any closes it, the statement is trivial: a contributor PR
fails with the tactic that worked (and, for `exact?`, the library lemma it found). A maintainer
can accept one anyway by adding its hash to `trivial_ok` in curation.toml on main, which this
reads from the base commit, never from the PR. Merge groups and maintainer changes only report.

The probe can only miss (a statement too hard for these tactics passes); it never fails a
statement because Lean broke: an error in the probe run as a whole is reported and passes.

    python3 -m tools.probe check [--fast] [--report-only] [--base <sha>] <hash>...
    python3 -m tools.probe canary [--fast]
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path

from tools import layout

HEARTBEATS = 200_000  # per tactic
TIMEOUT_SECONDS = 600  # per probe file
CORE_TACTICS: tuple[str, ...] = ("decide", "rfl", "simp", "intros; omega", "exact?")
MATHLIB_TACTICS: tuple[str, ...] = ("norm_num", "aesop")
MATHLIB_IMPORTS: tuple[str, ...] = ("Mathlib.Tactic.NormNum", "Aesop")
ALLOW_KEY = "trivial_ok"
CURATION_FILE = "curation.toml"
# Canary goals: the first must be closed (so a renamed tactic can't silently pass everything),
# the second never (it is false).
CANARY_TRIVIAL = "∀ n : Nat, n + 0 = n"
CANARY_FALSE = "(2 : Nat) + 2 = 5"
HELP = (
    "a statement one standard tactic proves outright isn't accepted on its own (integrity plan "
    "§3.1). If it belongs in the catalog anyway (a worked example, or a part a composition "
    "needs), ask a maintainer to add its hash to `trivial_ok` in curation.toml, then re-run"
)

SENTINEL = "__sentinel__"


class ProbeError(RuntimeError):
    """Lean didn't elaborate the probe file: nothing can be judged."""


_DIAG_RE = re.compile(r"^[^\n:]*:(?P<line>\d+):\d+: (?P<sev>error|warning|info): ", re.M)
_TRY_RE = re.compile(r"Try this: (?:exact|refine) (?P<term>[^\n]{1,200})")


@dataclass(frozen=True, slots=True)
class Goal:
    """What to prove: a statement (unfolded first) or, for the canary, a literal Prop."""

    name: str
    target: str
    unfold: str | None = None
    define: str | None = None  # a definition written before the examples (canary only)


@dataclass(frozen=True, slots=True)
class Finding:
    name: str
    tactic: str
    suggestion: str | None = None


@dataclass(frozen=True, slots=True)
class ProbeFile:
    text: str
    ranges: tuple[tuple[str, str, int, int], ...]  # (goal name, tactic, first line, last line)


def statement_goal(h: str) -> Goal:
    const = f"{layout.ROOT_DIR}.«{h}».statement"
    return Goal(h, const, unfold=const)


def probe_file(goals: Sequence[Goal], imports: Sequence[str], tactics: Sequence[str]) -> ProbeFile:
    """One `example` per goal and tactic; line ranges map Lean's messages back to them."""
    lines = [f"import {m}" for m in imports] + [""]
    # One list entry per line: the ranges below count entries as Lean counts lines.
    lines += [ln for g in goals if g.define for ln in g.define.splitlines()] + [""]
    ranges: list[tuple[str, str, int, int]] = []
    for g in goals:
        for t in tactics:
            first = len(lines) + 1
            lines.append(f"set_option maxHeartbeats {HEARTBEATS} in")
            lines.append(f"example : {g.target} := by")
            if g.unfold:
                lines.append(f"  unfold {g.unfold}")
            lines.append(f"  {t}")
            ranges.append((g.name, t, first, len(lines)))
            lines.append("")
    # Last: a goal that must fail. Without its error, Lean didn't elaborate the file (a broken
    # import stops at the header and prints nothing per example), so nothing is judged.
    first = len(lines) + 1
    lines.append(f"example : {CANARY_FALSE} := by")
    lines.append("  decide")
    ranges.append((SENTINEL, "decide", first, len(lines)))
    return ProbeFile("\n".join(lines) + "\n", tuple(ranges))


def parse(output: str, pf: ProbeFile) -> dict[str, Finding]:
    """The first tactic (in probe order) that closed each goal, from Lean's messages."""
    errors: set[int] = set()
    infos: dict[int, list[str]] = {}
    matches = list(_DIAG_RE.finditer(output))
    for i, m in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(output)
        line = int(m.group("line"))
        if m.group("sev") == "error":
            errors.add(line)
        else:
            infos.setdefault(line, []).append(output[m.end() : end])
    found: dict[str, Finding] = {}
    for name, _tactic, first, last in pf.ranges:
        if name == SENTINEL and not any(first <= ln <= last for ln in errors):
            raise ProbeError("Lean did not elaborate the probe file")
    for name, tactic, first, last in pf.ranges:
        if name == SENTINEL:
            continue
        if name in found or any(first <= ln <= last for ln in errors):
            continue
        suggestion = None
        for ln in range(first, last + 1):
            for text in infos.get(ln, []):
                tried = _TRY_RE.search(text)
                if tried:
                    suggestion = tried.group("term").strip()
        found[name] = Finding(name, tactic, suggestion)
    return found


Runner = Callable[[Path, Path | None], str]


def lean_runner(root: Path) -> Runner:
    """Run `lean` on a file: through `lake env`, or with the fast path's LEAN_PATH."""

    def run(path: Path, lean_path: Path | None) -> str:
        cmd = ["lean", str(path)]
        env = None
        if lean_path is None:
            cmd = ["lake", "env", *cmd]
        else:
            env = {**os.environ, "LEAN_PATH": str(lean_path)}
        done = subprocess.run(
            cmd, cwd=root, env=env, capture_output=True, timeout=TIMEOUT_SECONDS, check=False
        )
        return (done.stdout + done.stderr).decode("utf-8", "replace")

    return run


def probe(
    root: Path, goals: Sequence[Goal], imports: Sequence[str], mathlib: bool,
    lean_path: Path | None, run: Runner,
) -> dict[str, Finding]:  # fmt: skip
    tactics = CORE_TACTICS + (MATHLIB_TACTICS if mathlib else ())
    pf = probe_file(goals, [*imports, *(MATHLIB_IMPORTS if mathlib else ())], tactics)
    with tempfile.TemporaryDirectory(prefix="probe-", dir=root) as tmp:
        path = Path(tmp) / "Probe.lean"
        path.write_text(pf.text, encoding="utf-8")
        out = run(path, lean_path)
    return parse(out, pf)


def allowed(root: Path, base: str | None, key: str = ALLOW_KEY) -> set[str]:
    """`key` (default `trivial_ok`) from curation.toml at the base commit (main), never the PR's
    copy."""
    try:
        if base:
            text = subprocess.run(
                ["git", "-C", str(root), "show", f"{base}:{CURATION_FILE}"],
                capture_output=True, text=True, check=True,
            ).stdout  # fmt: skip
        else:
            text = (root / CURATION_FILE).read_text(encoding="utf-8")
        raw = tomllib.loads(text)
    except (OSError, subprocess.CalledProcessError, tomllib.TOMLDecodeError):
        return set()
    value = raw.get(key, [])
    if not isinstance(value, list):
        return set()
    return {v for v in value if isinstance(v, str) and layout.HASH_RE.match(v)}


def describe(f: Finding) -> str:
    how = f"`{f.tactic}` proves it"
    if f.suggestion:
        how += f" (it is `{f.suggestion[:120]}` from the library)"
    return f"statement {f.name} is trivial: {how}"


def check(
    root: Path, hashes: Sequence[str], mathlib: bool, lean_path: Path | None, run: Runner,
    ok: set[str],
) -> tuple[list[str], list[str]]:  # fmt: skip
    """(findings for statements not in `ok`, notes). A failed probe run is a note, not a finding."""
    todo = [h for h in hashes if h not in ok]
    notes = [f"statement {h} is in {ALLOW_KEY}: not probed" for h in hashes if h in ok]
    if not todo:
        return [], notes
    imports = [layout.statement_module(h) for h in todo]
    try:
        found = probe(root, [statement_goal(h) for h in todo], imports, mathlib, lean_path, run)
    except (OSError, subprocess.TimeoutExpired, ProbeError) as err:
        return [], [*notes, f"probe could not run ({type(err).__name__}): not judged"]
    return [describe(found[h]) for h in todo if h in found], notes


def canary_errors(mathlib: bool, lean_path: Path | None, run: Runner, root: Path) -> list[str]:
    # The trivial goal goes through a definition and `unfold`, like a real statement.
    define = f"def probeCanaryStatement : Prop := {CANARY_TRIVIAL}"
    goals = [
        Goal("trivial", "probeCanaryStatement", unfold="probeCanaryStatement", define=define),
        Goal("false", CANARY_FALSE),
    ]
    try:
        found = probe(root, goals, ["Init"], mathlib, lean_path, run)
    except (OSError, subprocess.TimeoutExpired, ProbeError) as err:
        return [f"probe canary could not run: {err}"]
    errors = []
    if "trivial" not in found:
        errors.append(f"probe canary: no tactic closed {CANARY_TRIVIAL!r} (renamed tactic?)")
    if "false" in found:
        errors.append(f"probe canary: {found['false'].tactic!r} closed a false goal")
    return errors


def uses_mathlib(root: Path, hashes: Sequence[str]) -> bool:
    for h in hashes:
        path = layout.statement_dir(root, h) / "Statement.lean"
        if path.is_file() and re.search(r"(?m)^import Mathlib", path.read_text(encoding="utf-8")):
            return True
    return False


def main(argv: list[str] | None = None, run: Runner | None = None, root: Path | None = None) -> int:
    parser = argparse.ArgumentParser(prog="probe")
    sub = parser.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check", help="fail on new statements one cheap tactic proves")
    c.add_argument("--fast", action="store_true", help="the fast path's outputs: core only")
    c.add_argument("--report-only", action="store_true", help="print findings, never fail")
    c.add_argument("--base", default=None, help="read trivial_ok from this commit")
    c.add_argument("hashes", nargs="*")
    k = sub.add_parser("canary", help="the probe still tells trivial from false")
    k.add_argument("--fast", action="store_true")
    args = parser.parse_args(argv)
    root = root or Path.cwd()
    run = run or lean_runner(root)
    lean_path = root / ".lake" / "fast" if args.fast else None
    if args.cmd == "canary":
        errs = canary_errors(not args.fast, lean_path, run, root)
        for e in errs:
            print(f"error: {e}", file=sys.stderr)
        print("probe canary ok" if not errs else "", end="\n" if not errs else "")
        return 1 if errs else 0
    for h in args.hashes:
        if not layout.HASH_RE.match(h):
            print(f"error: {h[:40]!r} is not a statement hash", file=sys.stderr)
            return 2
    if not args.hashes:
        print("no statements to probe")
        return 0
    mathlib = not args.fast and uses_mathlib(root, args.hashes)
    found, notes = check(root, args.hashes, mathlib, lean_path, run, allowed(root, args.base))
    for n in notes:
        print(n)
    if not found:
        print(f"ok: no cheap tactic proves {len(args.hashes)} statement(s)")
        return 0
    level = "warning" if args.report_only else "error"
    for f in found:
        print(f"::{level}::{f}")
    if args.report_only:
        return 0
    print(HELP, file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
