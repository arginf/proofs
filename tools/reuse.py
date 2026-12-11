#!/usr/bin/env python3
"""Reuse check: an attempt may not prove again what the catalog has already proved.

Integrity plan §6 (required in CI, Adam 2026-12-10). `tools/lean/Fingerprint.lean --claims`
loads a built attempt and lists its claims: the type of each theorem the attempt declares, and
the type of each closed `have` (a non-dependent `let`) inside their proofs. A claim's term is
serialized exactly as a statement's value is (fingerprint.py), so it matches a catalog statement
when Lean elaborates both to the same term, or when the claim names `Theorems.«x».statement`
itself. Then, for each match with a catalog statement `x` other than the attempt's own:

- the claim's proof uses a proof of `x` (`Theorems.«x».Attempt_<a>.proof`): reuse, fine;
- `x` has a proof: an error naming the module to import and the proof to use instead;
- `x` has none yet: a note: the claim is new work, and can be submitted there as a proof too.

Exact matching only misses (a claim stated another way, or under binders, isn't matched): it
never refuses a proof that doesn't really prove a proved statement again. Statements with
auxiliary definitions (`match_1`, ...) are serialized with them, so claims never match those.
Lean trouble fails the check (it is required, like the same-term check), and the canary on full
builds catches a Lean or Mathlib bump that breaks the script.

    python3 -m tools.reuse check --cache F [--fast] <hash> <attempt>   # exit 3: full path
    python3 -m tools.reuse canary <hash>...                              # full builds
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import TypeAlias

from tools import fingerprint, layout

Spec: TypeAlias = tuple[str, str]  # (statement hash, attempt hash)
ClaimReader: TypeAlias = Callable[[Sequence[Spec]], list["Claim"]]
_Run: TypeAlias = Callable[..., "subprocess.CompletedProcess[bytes]"]
MAX_DECL = 4096  # bytes of a declaration name in Lean's output
STATEMENT_URL = fingerprint.STATEMENT_URL


class ReuseError(Exception):
    """The Lean script failed or wrote something unexpected."""


@dataclass(frozen=True, slots=True)
class Claim:
    statement: str  # the attempt's own statement
    attempt: str
    decl: str  # the declaration it is in (its own type, or a `have` in its proof)
    uses: frozenset[str]  # statements whose proofs its proof uses
    term: str  # fingerprint of the claimed Prop, as a statement's value
    ref: str | None  # the statement it names (`Theorems.«x».statement`), if it is just that


@dataclass(frozen=True, slots=True)
class Outcome:
    errors: list[str]
    notes: list[str] = field(default_factory=list)
    unavailable: bool = False  # missing catalog fingerprints and no way to build them here


def _hashes(field_: bytes, what: str) -> frozenset[str]:
    if field_ == b"-":
        return frozenset()
    out = field_.decode("ascii", "replace").split(",")
    if not all(layout.HASH_RE.match(h) for h in out):
        raise ReuseError(f"malformed {what} {field_[:60]!r}")
    return frozenset(out)


def parse_claims(data: bytes, expected: Sequence[Spec]) -> list[Claim]:
    """`<hash>/<attempt> <uses> <ref> <name length> <term length>\\n<name><term>` records."""
    wanted = {f"{h}/{a}": (h, a) for h, a in expected}
    out: list[Claim] = []
    i = 0
    while i < len(data):
        nl = data.find(b"\n", i)
        if nl < 0:
            raise ReuseError("output ends inside a header")
        header = data[i:nl].split(b" ")
        if len(header) != 5 or not header[3].isdigit() or not header[4].isdigit():
            raise ReuseError(f"malformed header {data[i:nl][:60]!r}")
        spec = wanted.get(header[0].decode("ascii", "replace"))
        if spec is None:
            raise ReuseError(f"claims for an attempt nobody asked for: {header[0][:60]!r}")
        uses = _hashes(header[1], "uses")
        refs = _hashes(header[2], "ref")
        if len(refs) > 1:
            raise ReuseError(f"more than one ref {header[2][:60]!r}")
        n, m = int(header[3]), int(header[4])
        if n > MAX_DECL:
            raise ReuseError("declaration name too long")
        name = data[nl + 1 : nl + 1 + n]
        body = data[nl + 1 + n : nl + 1 + n + m]
        if len(name) != n or len(body) != m:
            raise ReuseError("output truncated")
        out.append(
            Claim(
                spec[0], spec[1], name.decode("utf-8", "replace"), uses,
                fingerprint.term_hash(body), next(iter(refs), None),
            )
        )  # fmt: skip
        i = nl + 1 + n + m
    return out


def lean_claims(
    root: Path, lean_path: Path | None = None, run: _Run = subprocess.run
) -> ClaimReader:
    """Claims of built attempts: through `lake env`, or from the fast path's outputs."""

    def read(specs: Sequence[Spec]) -> list[Claim]:
        if not specs:
            return []
        cmd = [
            "lean",
            "--run",
            fingerprint.LEAN_SCRIPT,
            "--claims",
            *(f"{h}/{a}" for h, a in specs),
        ]
        env = None
        if lean_path is None:
            cmd = ["lake", "env", *cmd]
        else:
            env = {**os.environ, "LEAN_PATH": str(lean_path)}
        try:
            done = run(
                cmd, cwd=root, env=env, capture_output=True,
                timeout=fingerprint.TIMEOUT_SECONDS, check=False,
            )  # fmt: skip
        except (OSError, subprocess.TimeoutExpired) as err:
            raise ReuseError(f"could not run Lean: {err}") from err
        if done.returncode != 0:
            text = (done.stdout[-1000:] + done.stderr[-2000:]).decode("utf-8", "replace")
            raise ReuseError(f"lean exited with {done.returncode}: {text.strip()}")
        return parse_claims(done.stdout, specs)

    return read


def proofs(root: Path) -> dict[str, list[str]]:
    """Each statement with a complete attempt in the tree, and those attempts (sorted)."""
    from tools import arginf

    out: dict[str, list[str]] = {}
    for d in layout.statement_dirs(root):
        if layout.HASH_RE.match(d.name):
            done = sorted(arginf.complete_attempts(root, d.name))
            if done:
                out[d.name] = done
    return out


def review(
    claims: Iterable[Claim], terms: Mapping[str, str], proved: Mapping[str, list[str]]
) -> tuple[list[str], list[str]]:
    """(errors, notes): one per declaration and catalog statement it proves again."""
    by_term: dict[str, list[str]] = {}
    for h, t in terms.items():
        by_term.setdefault(t, []).append(h)
    errors: list[str] = []
    notes: list[str] = []
    seen: set[tuple[str, str, str]] = set()
    for c in claims:
        matches = set(by_term.get(c.term, []))
        if c.ref is not None:
            matches.add(c.ref)
        for x in sorted(matches - {c.statement} - c.uses):
            key = (c.attempt, c.decl, x)
            if key in seen:
                continue
            seen.add(key)
            done = proved.get(x)
            if done:
                p = done[0]
                errors.append(
                    f"{c.decl!r} in attempt {c.attempt} proves statement {x} again, which the "
                    f"catalog has already proved ({STATEMENT_URL.format(x)}): add `import "
                    f"{layout.attempt_module(x, p)}` and use `{layout.attempt_namespace(x, p)}"
                    f".proof` instead"
                )
            else:
                notes.append(
                    f"{c.decl!r} in attempt {c.attempt} proves statement {x}, which has no proof "
                    f"yet: you can submit it there as a proof too ({STATEMENT_URL.format(x)})"
                )
    return errors, notes


def check(
    specs: Sequence[Spec],
    catalog: Iterable[str],
    known: Mapping[str, str],
    fingerprinter: fingerprint.Fingerprinter,
    build: fingerprint.Builder | None,
    read: ClaimReader,
    proved: Mapping[str, list[str]],
) -> Outcome:
    """Review these attempts' claims against every catalog statement's fingerprint."""
    got = fingerprint.terms(catalog, known, fingerprinter, build)
    if got.unavailable or got.errors:
        return Outcome(got.errors, unavailable=got.unavailable)
    try:
        claims = read(specs)
    except ReuseError as err:
        return Outcome([f"reuse: {err}"])
    errors, notes = review(claims, got.computed, proved)
    return Outcome(errors, notes)


def canary_errors(specs: Sequence[Spec], read: ClaimReader) -> list[str]:
    """Every built attempt's `proof` must come back as a claim naming its own statement."""
    try:
        claims = read(specs)
    except ReuseError as err:
        return [f"reuse canary: {err}"]
    found = {(c.statement, c.attempt) for c in claims if c.ref == c.statement}
    return [
        f"reuse canary: no claim for {layout.attempt_namespace(h, a)}.proof (renamed API?)"
        for h, a in specs
        if (h, a) not in found
    ]


def main(argv: list[str] | None = None, root: Path | None = None) -> int:
    parser = argparse.ArgumentParser(prog="reuse")
    sub = parser.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check", help="fail if an attempt proves a proved statement again")
    c.add_argument("--cache", type=Path, required=True)
    c.add_argument("--fast", action="store_true", help="use the fast path's outputs, no lake")
    c.add_argument("statement")
    c.add_argument("attempt")
    k = sub.add_parser("canary", help="read the claims of these statements' complete attempts")
    k.add_argument("hashes", nargs="*")
    args = parser.parse_args(argv)
    root = root or Path.cwd()
    if args.cmd == "canary":
        bad = [h for h in args.hashes if not layout.HASH_RE.match(h)]
        if bad:
            print(f"error: {bad[0][:40]!r} is not a statement hash", file=sys.stderr)
            return 2
        done = proofs(root)
        specs = [(h, a) for h in sorted(set(args.hashes)) for a in done.get(h, [])]
        errors = canary_errors(specs, lean_claims(root))
        for e in errors:
            print(f"error: {e}", file=sys.stderr)
        if not errors:
            print(f"reuse canary ok: {len(specs)} attempt(s) read")
        return 1 if errors else 0
    if not layout.HASH_RE.match(args.statement) or not layout.HASH_RE.match(args.attempt):
        print("error: give a statement hash and an attempt hash", file=sys.stderr)
        return 2
    from tools import incremental

    fast = root / ".lake" / "fast" if args.fast else None
    out = check(
        [(args.statement, args.attempt)],
        incremental.all_statements(root),
        incremental.AuditCache.load(args.cache).terms(incremental.env_key(root)),
        fingerprint.lean_fingerprinter(root, lean_path=fast),
        None if args.fast else fingerprint.lake_builder(root),
        lean_claims(root, lean_path=fast),
        proofs(root),
    )
    if out.unavailable:
        print("catalog fingerprints need the full build: falling back to the full path")
        return fingerprint.EXIT_UNAVAILABLE
    for n in out.notes:
        print(f"::notice title=Reuse::{n}")
    for e in out.errors:
        print(f"::error::{e}")
    if out.errors:
        return 1
    print(f"ok: attempt {args.attempt} proves no proved catalog statement again")
    return 0


if __name__ == "__main__":
    sys.exit(main())
