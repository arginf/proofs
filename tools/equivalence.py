#!/usr/bin/env python3
"""Equivalence probe: is a new statement a cheap restatement of one in the catalog?

Integrity plan §3 (reformulation). The fingerprint check (tools/fingerprint.py) catches the same
elaborated term exactly; this catches the next step: a statement one standard tactic shows
equivalent to a catalog statement (an unfolded definition, reordered hypotheses, `¬ ∃` for
`∀ ¬`, ...). For each new statement, its `CANDIDATES` most similar catalog statements
(tools/similar.py) are compared with one `example : new ↔ old` per tactic, both unfolded:

    exact Iff.rfl · simp · constructor <;> intro h <;> simpa using h (core)    aesop (Mathlib)

under probe.HEARTBEATS each. If one closes, a contributor PR fails and points to the original.
An equivalence that needs a real proof is a result, not a restatement, and passes. A maintainer
can accept a statement anyway with `equivalent_ok` in curation.toml (read from the base commit).

Like the triviality probe it can only miss: a run Lean didn't elaborate, or candidates that
can't be built, are notes, never failures. On the fast path only core-only candidates are
compared; when a candidate needs Mathlib, `check --fast` exits 3 and CI takes the full path.

    python3 -m tools.equivalence check [--fast] [--report-only] [--base SHA] [--no-build] HASH...
        # exit 1: a restatement; exit 3 (--fast): a candidate needs Mathlib, take the full path
    python3 -m tools.equivalence canary [--fast]
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

from tools import fingerprint, layout, probe, similar

CANDIDATES = 3  # similar catalog statements compared with each new one
CORE_TACTICS: tuple[str, ...] = (
    "exact Iff.rfl",
    "simp",
    "constructor <;> intro h <;> simpa using h",
)
MATHLIB_TACTICS: tuple[str, ...] = ("aesop",)
ALLOW_KEY = "equivalent_ok"
NEEDS_FULL_PATH = 3  # exit code: a candidate needs Mathlib, so the fast path can't judge
STATEMENT_URL = similar.STATEMENT_URL
CORE_ROOTS = frozenset({"Init", "Std", "Lean"})
CANARY_A = "∀ n : Nat, 0 + n = n"
CANARY_B = "∀ m : Nat, m + 0 = m"
CANARY_FALSE = "(2 : Nat) + 2 = 4 ↔ (2 : Nat) + 2 = 5"
HELP = (
    "a statement one standard tactic shows equivalent to a catalog statement is a restatement, "
    "not a new claim: prove the original, or import it (in a composition, use its hash in "
    "`arginf.py compose`) and bridge the two forms inside your proof, where any tactic is fine. "
    "If it really is a different claim, ask a maintainer to add its hash to `equivalent_ok` in "
    "curation.toml, then re-run"
)
_SEP = ":"

Builder = Callable[[Sequence[str]], list[str]]


def _const(h: str) -> str:
    return f"{layout.ROOT_DIR}.«{h}».statement"


def pair_goal(new: str, old: str) -> probe.Goal:
    return probe.Goal(
        f"{new}{_SEP}{old}", f"{_const(new)} ↔ {_const(old)}", unfold=f"{_const(new)} {_const(old)}"
    )


def candidates(root: Path, new: Sequence[str]) -> dict[str, list[str]]:
    """Each new statement's most similar catalog statements (never another new one)."""
    cat = similar.catalog(root)
    fresh = set(new)
    others = {h: t for h, t in cat.items() if h not in fresh}
    return {
        h: [m.statement for m in similar.rank(cat.get(h, frozenset()), others, limit=CANDIDATES)]
        for h in sorted(fresh)
    }


def core_only(root: Path, pairs: Mapping[str, list[str]]) -> tuple[dict[str, list[str]], int]:
    """Only candidates whose Statement.lean imports nothing but Lean core (the fast path)."""
    from tools import arginf

    def core(h: str) -> bool:
        path = layout.statement_dir(root, h) / layout.STATEMENT_FILE
        if not path.is_file():
            return False
        mods = arginf.imports_of(path.read_text(encoding="utf-8"))
        return all(m.split(".", 1)[0] in CORE_ROOTS for m in mods)

    kept: dict[str, list[str]] = {}
    skipped = 0
    for h, cs in pairs.items():
        ok = [c for c in cs if core(c)]
        skipped += len(cs) - len(ok)
        kept[h] = ok
    return kept, skipped


def fast_builder(root: Path, lean_path: Path) -> Builder:
    """Compile core-only catalog Statement modules into the fast path's output directory."""
    from tools import arginf

    def build(hashes: Sequence[str]) -> list[str]:
        for h in hashes:
            module = layout.statement_module(h)
            src = layout.statement_dir(root, h) / layout.STATEMENT_FILE
            olean = arginf._module_file(lean_path, module).with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            try:
                done = subprocess.run(
                    ["lean", "-R", str(root), "-o", str(olean), str(src)],
                    cwd=root,
                    env={**os.environ, "LEAN_PATH": str(lean_path)},
                    capture_output=True,
                    text=True,
                    timeout=probe.TIMEOUT_SECONDS,
                    check=False,
                )
            except (OSError, subprocess.TimeoutExpired) as err:
                return [f"could not compile catalog statement {h} ({type(err).__name__})"]
            if done.returncode != 0:
                return [f"could not compile catalog statement {h}"]
        return []

    return build


def describe(new: str, old: str, tactic: str) -> str:
    return (
        f"statement {new} says the same as catalog statement {old}: `{tactic}` proves "
        f"{new} ↔ {old}. Work on {STATEMENT_URL.format(old)} instead"
    )


def check(
    root: Path, pairs: Mapping[str, list[str]], mathlib: bool, lean_path: Path | None,
    run: probe.Runner, ok: set[str], build: Builder,
) -> tuple[list[str], list[str]]:  # fmt: skip
    """(findings, notes) for new statements and their candidates. Trouble is a note."""
    notes = [f"statement {h} is in {ALLOW_KEY}: not compared" for h in sorted(pairs) if h in ok]
    todo = {h: cs for h, cs in sorted(pairs.items()) if h not in ok and cs}
    if not todo:
        return [], notes
    olds = sorted({c for cs in todo.values() for c in cs})
    built = build(olds)
    if built:
        return [], [*notes, f"candidates could not be built ({built[0][:200]}): not judged"]
    goals = [pair_goal(h, c) for h, cs in todo.items() for c in cs]
    imports = [layout.statement_module(h) for h in sorted({*todo, *olds})]
    try:
        found = _probe(root, goals, imports, mathlib, lean_path, run)
    except (OSError, subprocess.TimeoutExpired, probe.ProbeError) as err:
        return [], [*notes, f"equivalence probe could not run ({type(err).__name__}): not judged"]
    out: list[str] = []
    for h, cs in todo.items():
        for c in cs:
            f = found.get(f"{h}{_SEP}{c}")
            if f is not None:
                out.append(describe(h, c, f.tactic))
                break
    return out, notes


def _probe(
    root: Path, goals: Sequence[probe.Goal], imports: Sequence[str], mathlib: bool,
    lean_path: Path | None, run: probe.Runner,
) -> dict[str, probe.Finding]:  # fmt: skip
    tactics = CORE_TACTICS + (MATHLIB_TACTICS if mathlib else ())
    extra = ("Aesop",) if mathlib else ()
    pf = probe.probe_file(goals, [*imports, *extra], tactics)
    with tempfile.TemporaryDirectory(prefix="equiv-", dir=root) as tmp:
        path = Path(tmp) / "Equivalence.lean"
        path.write_text(pf.text, encoding="utf-8")
        output = run(path, lean_path)
    return probe.parse(output, pf)


def canary_errors(
    mathlib: bool, lean_path: Path | None, run: probe.Runner, root: Path
) -> list[str]:
    """The probe still tells an equivalent pair (must close) from an inequivalent one."""
    define = f"def equivCanaryA : Prop := {CANARY_A}\ndef equivCanaryB : Prop := {CANARY_B}"
    goals = [
        probe.Goal(
            "same", "equivCanaryA ↔ equivCanaryB", unfold="equivCanaryA equivCanaryB", define=define
        ),
        probe.Goal("different", CANARY_FALSE),
    ]
    try:
        found = _probe(root, goals, ["Init"], mathlib, lean_path, run)
    except (OSError, subprocess.TimeoutExpired, probe.ProbeError) as err:
        return [f"equivalence canary could not run: {err}"]
    errors = []
    if "same" not in found:
        errors.append("equivalence canary: no tactic closed an equivalent pair (renamed tactic?)")
    if "different" in found:
        errors.append(f"equivalence canary: {found['different'].tactic!r} closed a false iff")
    return errors


def allowed(root: Path, base: str | None) -> set[str]:
    """`equivalent_ok` from curation.toml at the base commit (main), never the PR's copy."""
    return probe.allowed(root, base, ALLOW_KEY)


@dataclass(frozen=True)
class Comparison:
    found: list[str]  # restatements: each names the tactic and the original
    notes: list[str]  # what wasn't judged, and why
    needs_full_path: bool = False  # fast path only: a candidate needs Mathlib


def compare(
    root: Path, hashes: Sequence[str], fast: bool, run: probe.Runner, ok: set[str],
    build: Builder | None = None,
) -> Comparison:  # fmt: skip
    """Compare new statements with their similar catalog statements, as CI does. `build`
    defaults to compiling the candidates (fast path) or `lake build` (full path)."""
    lean_path = root / ".lake" / "fast" if fast else None
    pairs = candidates(root, hashes)
    if fast:
        judged, skipped = core_only(root, {h: cs for h, cs in pairs.items() if h not in ok})
        if skipped:
            return Comparison([], [], needs_full_path=True)
        pairs = {**pairs, **judged}
    if build is None:
        build = fast_builder(root, lean_path) if lean_path else fingerprint.lake_builder(root)
    involved = sorted({*pairs, *(c for cs in pairs.values() for c in cs)})
    mathlib = not fast and probe.uses_mathlib(root, involved)
    found, notes = check(root, pairs, mathlib, lean_path, run, ok, build)
    return Comparison(found, notes)


def _built_already(_hashes: Sequence[str]) -> list[str]:
    return []


def main(
    argv: list[str] | None = None, run: probe.Runner | None = None, root: Path | None = None
) -> int:
    parser = argparse.ArgumentParser(prog="equivalence")
    sub = parser.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check", help="fail on new statements a cheap tactic equates to the catalog")
    c.add_argument("--fast", action="store_true", help="the fast path: core-only candidates")
    c.add_argument("--report-only", action="store_true", help="print findings, never fail")
    c.add_argument("--base", default=None, help="read equivalent_ok from this commit")
    c.add_argument("--no-build", action="store_true", help="candidates are built already")
    c.add_argument("hashes", nargs="*")
    k = sub.add_parser("canary", help="the probe still tells equivalent from different")
    k.add_argument("--fast", action="store_true")
    args = parser.parse_args(argv)
    root = root or Path.cwd()
    run = run or probe.lean_runner(root)
    lean_path = root / ".lake" / "fast" if args.fast else None
    if args.cmd == "canary":
        errs = canary_errors(not args.fast, lean_path, run, root)
        for e in errs:
            print(f"error: {e}", file=sys.stderr)
        if not errs:
            print("equivalence canary ok")
        return 1 if errs else 0
    for h in args.hashes:
        if not layout.HASH_RE.match(h):
            print(f"error: {h[:40]!r} is not a statement hash", file=sys.stderr)
            return 2
    if not args.hashes:
        print("no statements to compare")
        return 0
    build = _built_already if args.no_build else None
    got = compare(root, args.hashes, args.fast, run, allowed(root, args.base), build)
    if got.needs_full_path:
        print("a candidate needs Mathlib: take the full path")
        return NEEDS_FULL_PATH
    found, notes = got.found, got.notes
    for n in notes:
        print(n)
    if not found:
        print(f"ok: no cheap restatement among {len(args.hashes)} statement(s)")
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
