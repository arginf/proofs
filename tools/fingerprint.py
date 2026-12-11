#!/usr/bin/env python3
"""Same-term duplicates: statements Lean elaborates to the same term (Python 3.11+, stdlib).

A statement's hash covers its text, so `∀ n : Nat, n + 0 = n` and `∀ m : Nat, m + 0 = m` get
different folders although Lean builds the same term from both. This module catches that
exactly, with nothing guessed:

- `tools/lean/Fingerprint.lean` loads the built Statement modules (no initializers, no
  environment extensions, as `leanchecker` does) and writes an injective serialization of each
  `Theorems.«hash».statement` value. Binder names and binder info, `mdata` and `let` flags are
  left out, universe parameters are written by position, and auxiliary definitions in the
  statement's own namespace (`match_1`, ...) are serialized by content. So renamed variables,
  notation, parentheses and implicit binders give the same bytes, and different terms never do.
- The term fingerprint is SHA-256 of those bytes, cut to `TERM_LEN` digits. It's never Lean's
  64-bit `Expr.hash`, so nobody can craft a collision to block someone else's statement.
- Fingerprints are recorded per environment key in the audit cache (`incremental.AuditCache`):
  main records what each merge added, and full-check.yml backfills after a toolchain or Mathlib
  bump (a statement without a fingerprint is pending).
- pr.yml fails a PR (and a merge group) that adds a statement whose fingerprint equals another
  statement's in the tree. Statements in the tree with no recorded fingerprint (merged since the
  cache was written, or queued in the same group) are built and fingerprinted on the spot, up to
  `MAX_MISSING`; past that the check fails instead of skipping.

    python3 -m tools.fingerprint new --base <sha> <hash> ...    # those whose Statement.lean is new
    python3 -m tools.fingerprint check --cache F [--fast] <hash> ...  # exit 3: needs the full path
    python3 -m tools.fingerprint record --cache F <hash> ...    # after `lake build`
    python3 -m tools.fingerprint canary <hash> ...              # full builds: no two of these match
"""

from __future__ import annotations

import argparse
import hashlib
import os
import subprocess
import sys
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import TypeAlias

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import layout
except ImportError:  # pragma: no cover
    import layout  # type: ignore[no-redef, import-not-found]

TERM_LEN = 20
LEAN_SCRIPT = "tools/lean/Fingerprint.lean"
# Catalog statements a check fingerprints itself before giving up (after a bump, until
# full-check.yml has recorded them all).
MAX_MISSING = 200
BATCH = 500  # statements per Lean process
TIMEOUT_SECONDS = 1800
EXIT_UNAVAILABLE = 3  # the fast path can't compare: fall back to the full path
STATEMENT_URL = "https://arginf.com/theorems/{}"

Fingerprinter: TypeAlias = Callable[[Sequence[str]], dict[str, str]]
Builder: TypeAlias = Callable[[Sequence[str]], list[str]]
_Run: TypeAlias = Callable[..., "subprocess.CompletedProcess[bytes]"]


class FingerprintError(Exception):
    """The Lean script failed or wrote something unexpected."""


def term_hash(serialization: bytes) -> str:
    return hashlib.sha256(serialization).hexdigest()[:TERM_LEN]


def parse_output(data: bytes, expected: Sequence[str]) -> dict[str, str]:
    """`<hash> <length>\\n<bytes>` per statement, exactly the `expected` ones, in order."""
    out: dict[str, str] = {}
    i = 0
    for want in expected:
        nl = data.find(b"\n", i)
        if nl < 0:
            raise FingerprintError(f"output ends before {want}")
        header = data[i:nl].split(b" ")
        if len(header) != 2 or not header[1].isdigit():
            raise FingerprintError(f"malformed header {data[i:nl][:60]!r}")
        got, size = header[0].decode("ascii", "replace"), int(header[1])
        if got != want or got in out:
            raise FingerprintError(f"expected {want}, got {got[:40]!r}")
        body = data[nl + 1 : nl + 1 + size]
        if len(body) != size:
            raise FingerprintError(f"{want}: output truncated")
        out[want] = term_hash(body)
        i = nl + 1 + size
    if i != len(data):
        raise FingerprintError(f"{len(data) - i} unexpected trailing bytes")
    return out


def lean_fingerprinter(
    root: Path, lean_path: Path | None = None, run: _Run = subprocess.run
) -> Fingerprinter:
    """Fingerprints from the built modules: through `lake env` after `lake build`, or from the
    fast path's outputs (`lean_path`, core Lean only)."""

    def fingerprint(hashes: Sequence[str]) -> dict[str, str]:
        out: dict[str, str] = {}
        for start in range(0, len(hashes), BATCH):
            batch = list(hashes[start : start + BATCH])
            cmd = ["lean", "--run", LEAN_SCRIPT, *batch]
            env = None
            if lean_path is None:
                cmd = ["lake", "env", *cmd]
            else:
                env = {**os.environ, "LEAN_PATH": str(lean_path)}
            try:
                done = run(
                    cmd, cwd=root, env=env, capture_output=True, timeout=TIMEOUT_SECONDS,
                    check=False,
                )  # fmt: skip
            except (OSError, subprocess.TimeoutExpired) as err:
                raise FingerprintError(f"could not run Lean: {err}") from err
            if done.returncode != 0:
                text = (done.stdout[-1000:] + done.stderr[-2000:]).decode("utf-8", "replace")
                raise FingerprintError(f"lean exited with {done.returncode}: {text.strip()}")
            out.update(parse_output(done.stdout, batch))
        return out

    return fingerprint


def lake_builder(root: Path, run: _Run = subprocess.run) -> Builder:
    """Build these statements' Statement modules (and what they import), nothing else."""

    def build(hashes: Sequence[str]) -> list[str]:
        for start in range(0, len(hashes), BATCH):
            targets = [f"+{layout.statement_module(h)}" for h in hashes[start : start + BATCH]]
            done = run(["lake", "build", *targets], cwd=root, capture_output=True, check=False)
            if done.returncode != 0:
                text = (done.stdout + done.stderr).decode("utf-8", "replace").strip()[-2000:]
                return [f"could not build catalog statements to compare against:\n{text}"]
        return []

    return build


def duplicate_errors(new: Iterable[str], terms: Mapping[str, str]) -> list[str]:
    """One error per new statement whose term another statement in `terms` has too."""
    errors: list[str] = []
    for h in sorted(set(new)):
        term = terms.get(h)
        if term is None:
            errors.append(f"statement {h}: no fingerprint was computed")
            continue
        same = sorted(x for x, t in terms.items() if t == term and x != h)
        if same:
            errors.append(
                f"statement {h} is the same statement as {', '.join(same)}: Lean elaborates "
                f"them to the same term (only names, notation or layout differ). Work on "
                f"{STATEMENT_URL.format(same[0])} instead."
            )
    return errors


@dataclass(frozen=True, slots=True)
class Outcome:
    errors: list[str]
    computed: dict[str, str] = field(default_factory=dict)
    unavailable: bool = False  # missing catalog fingerprints and no way to build them here


def check(
    new: Iterable[str],
    catalog: Iterable[str],
    known: Mapping[str, str],
    fingerprint: Fingerprinter,
    build: Builder | None,
    *,
    max_missing: int = MAX_MISSING,
) -> Outcome:
    """Compare the `new` statements with every statement in `catalog` (the tree).

    `known` holds recorded fingerprints under the current environment. The new statements'
    are always computed (never taken from the cache); catalog statements without one are built
    with `build` and computed, or, with no builder, the outcome is `unavailable`."""
    fresh = sorted(set(new))
    bad = [h for h in fresh if not layout.HASH_RE.match(h)]
    if bad:
        return Outcome([f"not a statement hash: {b[:40]!r}" for b in bad])
    if not fresh:
        return Outcome([])
    out = terms(catalog, known, fingerprint, build, fresh=fresh, max_missing=max_missing)
    if out.errors or out.unavailable:
        return out
    computed = {h: t for h, t in out.computed.items() if h not in known or h in fresh}
    return Outcome(duplicate_errors(fresh, out.computed), computed)


def terms(
    catalog: Iterable[str],
    known: Mapping[str, str],
    fingerprint: Fingerprinter,
    build: Builder | None,
    *,
    fresh: Sequence[str] = (),
    max_missing: int = MAX_MISSING,
) -> Outcome:
    """Every fingerprint in `catalog` plus `fresh`, in `Outcome.computed`: recorded ones from
    `known` (never for `fresh`, always computed), the rest built with `build` and computed. With
    no builder, missing ones make the outcome `unavailable`."""
    in_tree = set(catalog) | set(fresh)
    recorded = {h: t for h, t in known.items() if h in in_tree and h not in fresh}
    missing = sorted(in_tree - set(recorded) - set(fresh))
    if missing and build is None:
        return Outcome([], unavailable=True)
    if len(missing) > max_missing:
        return Outcome(
            [
                f"{len(missing)} statements have no recorded fingerprint under this toolchain "
                f"(more than {max_missing} to build here): full-check.yml is still recording "
                "them after a toolchain or dependency bump. Re-run this check once it has."
            ]
        )
    if missing and build is not None:
        errors = build(missing)
        if errors:
            return Outcome(errors)
    todo = [*sorted(set(fresh)), *missing]
    try:
        computed = fingerprint(todo) if todo else {}
    except FingerprintError as err:
        return Outcome([f"fingerprint: {err}"])
    return Outcome([], {**recorded, **computed})


def new_statements(hashes: Iterable[str], at_base: Callable[[str], bool]) -> list[str]:
    """The statements among `hashes` whose Statement.lean doesn't exist at the base."""
    return [
        h
        for h in sorted(set(hashes))
        if layout.HASH_RE.match(h) and not at_base(layout.statement_path(h))
    ]


def local_duplicates(
    root: Path, h: str, fast: bool, run: _Run = subprocess.run
) -> tuple[list[str], str | None]:
    """`presubmit`'s preview of the check: the new statement against the statements in your
    checkout (CI compares with the whole catalog). Returns errors and a note to print.

    After the full path everything is built already. After the fast path only core Lean is
    available, so a checkout with other statements can't be compared here."""
    catalog = [d.name for d in layout.statement_dirs(root) if layout.HASH_RE.match(d.name)]
    lean_path = root / ".lake" / "fast" if fast else None
    out = check(
        [h],
        catalog,
        {},
        lean_fingerprinter(root, lean_path=lean_path, run=run),
        None if fast else lake_builder(root, run=run),
        max_missing=len(catalog),
    )
    if out.unavailable:
        return [], "same-term check skipped: comparing needs the full build (CI runs it)"
    return out.errors, None


def _git_has(base: str) -> Callable[[str], bool]:
    def has(path: str) -> bool:
        done = subprocess.run(
            ["git", "cat-file", "-e", f"{base}:{path}"], capture_output=True, check=False
        )
        return done.returncode == 0

    return has


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="fingerprint")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("new", help="the statements among these whose Statement.lean is new")
    p.add_argument("--base", required=True)
    p.add_argument("hashes", nargs="*")
    c = sub.add_parser("check", help="fail if a new statement has another statement's term")
    c.add_argument("--cache", type=Path, required=True)
    c.add_argument("--fast", action="store_true", help="use the fast path's outputs, no lake")
    c.add_argument("hashes", nargs="*")
    r = sub.add_parser("record", help="store these built statements' fingerprints in the cache")
    r.add_argument("--cache", type=Path, required=True)
    r.add_argument("hashes", nargs="*")
    k = sub.add_parser("canary", help="fingerprint built statements; fail if two match")
    k.add_argument("--cache", type=Path, help="ignored; accepted for symmetry")
    k.add_argument("hashes", nargs="*")
    args = parser.parse_args(argv)
    from tools import incremental  # the CLI runs as `python3 -m tools.fingerprint`

    root = Path.cwd()
    for h in args.hashes:
        if not layout.HASH_RE.match(h):
            print(f"error: {h[:40]!r} is not a statement hash", file=sys.stderr)
            return 2
    if args.cmd == "new":
        print(" ".join(new_statements(args.hashes, _git_has(args.base))))
        return 0
    if not args.hashes:
        print("no new statements to fingerprint")
        return 0
    if args.cmd == "check":
        env = incremental.env_key(root)
        cache = incremental.AuditCache.load(args.cache)
        fast = root / ".lake" / "fast" if args.fast else None
        out = check(
            args.hashes,
            incremental.all_statements(root),
            cache.terms(env),
            lean_fingerprinter(root, lean_path=fast),
            None if args.fast else lake_builder(root),
        )
        if out.unavailable:
            print("catalog fingerprints need the full build: falling back to the full path")
            return EXIT_UNAVAILABLE
        for e in out.errors:
            print(f"error: {e}", file=sys.stderr)
        if out.errors:
            return 1
        print(f"ok: {len(args.hashes)} new statement(s), no other statement has the same term")
        return 0
    try:
        computed = lean_fingerprinter(root)(args.hashes)
    except FingerprintError as err:
        print(f"error: fingerprint: {err}", file=sys.stderr)
        return 1
    if args.cmd == "record":
        env = incremental.env_key(root)
        cache = incremental.AuditCache.load(args.cache)
        for h, t in computed.items():
            cache.add_term(h, t, env)
        cache.save(args.cache)
        print(f"recorded {len(computed)} fingerprint(s) under {env}")
        return 0
    errors = duplicate_errors(computed, computed)
    for e in errors:
        print(f"error: {e}", file=sys.stderr)
    if errors:
        return 1
    print(f"ok: {len(computed)} built statement(s) fingerprinted, all different")
    return 0


if __name__ == "__main__":
    sys.exit(main())
