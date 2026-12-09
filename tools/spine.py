#!/usr/bin/env python3
"""Atomic, composed or mixed, decided on the elaborated term (Python 3.11+, standard library).

Every statement must be atomic or composed (composition design §2):

- atomic: no closed claim sits under a logical connective. Its `∧`, `→` and so on talk about
  variables bound inside it (Goldbach: `∀ n, 2 < n → Even n → ∃ p q, …`), so none of its parts
  could be a statement on its own.
- composed: `¬ ∧ ∨ → ↔` over other statements (`Theorems.«h».statement`) and nothing else; its
  text is checked lexically by `tools/compose.py`.
- mixed (refused): anything else, for example `¬ X → ∃ f, OneWay f` with raw claims on both
  sides, a claim under a binder that doesn't use it, or another statement under a binder.

`tools/lean/Spine.lean` walks each statement's elaborated value along its logical spine
(`∧ ∨ ¬ → ↔`, `Xor`, `≠`, if-then-else on Props, `∀`/`∃`) without unfolding anything else, and
prints one JSON line per statement. It loads the built modules the way `Fingerprint.lean` does
(no initializers, no environment extensions). This module parses that output strictly, compares
a composed statement's elaborated formula with its text, and turns the rest into errors.

    python3 -m tools.spine check [--fast] <hash> ...   # new statements: fail on mixed
    python3 -m tools.spine canary <hash> ...           # full builds: the sample classifies
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Literal, TypeAlias

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import arginf, compose, layout
except ImportError:  # pragma: no cover
    import arginf  # type: ignore[no-redef, import-not-found]
    import compose  # type: ignore[no-redef, import-not-found]
    import layout  # type: ignore[no-redef, import-not-found]

LEAN_SCRIPT = "tools/lean/Spine.lean"
BATCH = 500
TIMEOUT_SECONDS = 1800
MAX_TEXT = 400  # characters of a pretty-printed piece (Spine.lean cuts at 300)
# Mixed statements merged before the rule. The canary allows exactly these. They stay as history,
# each replaced by a composed statement over new atoms: ccea3a5e… by
# 47314a4f507afae4142a, 23a9ca53… by dbc1388b267b1e9d3bab and c72a0c09… by
# 53fc6d1a1781e111add5.
LEGACY_MIXED = frozenset({"23a9ca539bfc53b51900", "c72a0c096b0abaae6598", "ccea3a5ebd7dad462c47"})

Kind: TypeAlias = Literal["atomic", "composed", "mixed"]
_KINDS: tuple[Kind, ...] = ("atomic", "composed", "mixed")
_PIECE_KINDS = frozenset({"ref", "conn", "binder", "const", "leaf"})
_PATH_RE = re.compile(r"^(?:\.[0-9]{1,4}){0,64}$")
_Run: TypeAlias = Callable[..., "subprocess.CompletedProcess[bytes]"]


@dataclass(frozen=True, slots=True)
class Piece:
    """A closed claim to pull out: its position on the spine, node kind and Lean's text."""

    path: str
    kind: str
    text: str


@dataclass(frozen=True, slots=True)
class Result:
    kind: Kind
    formula: compose.Formula | None  # composed only, None if it uses if-then-else
    raw_formula: str | None
    pieces: tuple[Piece, ...]


Classifier: TypeAlias = Callable[[Sequence[str]], dict[str, Result]]


class SpineError(Exception):
    """The Lean script failed or wrote something unexpected."""


def _piece(obj: object) -> Piece:
    if not isinstance(obj, dict) or set(obj) != {"path", "kind", "text"}:
        raise SpineError("malformed piece")
    path, kind, text = obj["path"], obj["kind"], obj["text"]
    if not (isinstance(path, str) and _PATH_RE.match(path)):
        raise SpineError("malformed piece path")
    if kind not in _PIECE_KINDS:
        raise SpineError("unknown piece kind")
    if not isinstance(text, str) or len(text) > MAX_TEXT:
        raise SpineError("malformed piece text")
    return Piece(path, kind, text)


def parse_output(data: bytes, expected: Sequence[str]) -> dict[str, Result]:
    """One JSON object per line, exactly one for each expected hash, nothing else."""
    want = set(expected)
    out: dict[str, Result] = {}
    for raw in data.decode("utf-8", "strict").splitlines():
        if not raw.strip():
            continue
        try:
            obj = json.loads(raw)
        except json.JSONDecodeError as err:
            raise SpineError("output is not JSON") from err
        if not isinstance(obj, dict) or set(obj) != {"hash", "class", "formula", "pieces"}:
            raise SpineError("unexpected keys")
        h, kind, formula, pieces = obj["hash"], obj["class"], obj["formula"], obj["pieces"]
        if not isinstance(h, str) or h not in want or h in out:
            raise SpineError(f"unexpected statement {str(h)[:40]!r}")
        if kind not in _KINDS:
            raise SpineError(f"{h}: unknown class")
        if not isinstance(pieces, list):
            raise SpineError(f"{h}: malformed pieces")
        parsed = tuple(_piece(p) for p in pieces)
        if (kind == "mixed") != bool(parsed):
            raise SpineError(f"{h}: pieces must be listed exactly for mixed statements")
        if (kind == "composed") != isinstance(formula, str) or (
            formula is not None and not isinstance(formula, str)
        ):
            raise SpineError(f"{h}: a formula must be given exactly for composed statements")
        raw_formula = formula if isinstance(formula, str) else None
        out[h] = Result(
            kind,
            compose.parse_sexpr(raw_formula) if raw_formula is not None else None,
            raw_formula,
            parsed,
        )
    missing = sorted(want - set(out))
    if missing:
        raise SpineError(f"no result for {', '.join(missing)}")
    return out


def errors(
    results: Mapping[str, Result], lexical: Mapping[str, compose.Formula | None]
) -> list[str]:
    """One error per statement that isn't atomic or composed, or whose text and term disagree.

    Text from the term reaches the log only through `repr()`, after a prefix."""
    out: list[str] = []
    for h in sorted(results):
        r = results[h]
        text = lexical.get(h)
        if r.kind == "mixed":
            lines = [
                f"statement {h} joins whole claims with logic in raw Lean. Every statement is "
                "atomic or composed: add each claim below as its own statement (or find it in the "
                "catalog), then join them with `python3 tools/arginf.py compose`:"
            ]
            lines += [f"  at {p.path or 'the root'} ({p.kind}): {p.text[:200]!r}" for p in r.pieces]
            out.append("\n".join(lines))
        elif r.kind == "composed" and r.formula is None:
            out.append(
                f"statement {h} uses if-then-else between whole claims: write it with ¬ ∧ ∨ → ↔ "
                "instead, e.g. (c → A) ∧ (¬c → B)"
            )
        elif r.kind == "composed" and r.formula != text:
            out.append(
                f"statement {h}: Lean elaborated a different formula than the text says, or the "
                "text isn't the canonical form `arginf.py compose` writes"
            )
        elif r.kind == "atomic" and text is not None:
            out.append(f"statement {h}: the text is composed but Lean elaborated an atom")
    return out


def canary_errors(results: Mapping[str, Result]) -> list[str]:
    """Full builds: every built statement classifies, and only `LEGACY_MIXED` may be mixed."""
    out = [
        f"canary: statement {h} is mixed"
        for h, r in sorted(results.items())
        if r.kind == "mixed" and h not in LEGACY_MIXED
    ]
    out += [
        f"canary: statement {h} has an unreadable formula"
        for h, r in sorted(results.items())
        if r.kind == "composed" and r.formula is None
    ]
    return out


def lean_env(lean_path: Path) -> dict[str, str]:
    return {**os.environ, "LEAN_PATH": str(lean_path)}


def lean_classifier(
    root: Path, lean_path: Path | None = None, run: _Run = subprocess.run
) -> Classifier:
    """Classify built statements: through `lake env` after `lake build`, or from the fast path's
    outputs (`lean_path`, core Lean only)."""

    def classify(hashes: Sequence[str]) -> dict[str, Result]:
        out: dict[str, Result] = {}
        for start in range(0, len(hashes), BATCH):
            batch = list(hashes[start : start + BATCH])
            cmd = ["lean", "--run", LEAN_SCRIPT, *batch]
            env = None
            if lean_path is None:
                cmd = ["lake", "env", *cmd]
            else:
                env = lean_env(lean_path)
            try:
                done = run(
                    cmd, cwd=root, env=env, capture_output=True, timeout=TIMEOUT_SECONDS,
                    check=False,
                )  # fmt: skip
            except (OSError, subprocess.TimeoutExpired) as err:
                raise SpineError(f"could not run Lean: {err}") from err
            if done.returncode != 0:
                text = (done.stdout[-1000:] + done.stderr[-2000:]).decode("utf-8", "replace")
                raise SpineError(f"lean exited with {done.returncode}: {text.strip()!r}")
            out.update(parse_output(done.stdout, batch))
        return out

    return classify


def lexical_formulas(root: Path, hashes: Sequence[str]) -> dict[str, compose.Formula | None]:
    out: dict[str, compose.Formula | None] = {}
    for h in hashes:
        path = root / layout.statement_path(h)
        out[h] = (
            arginf.composed_formula(path.read_text(encoding="utf-8")) if path.is_file() else None
        )
    return out


def check(root: Path, hashes: Sequence[str], classify: Classifier) -> list[str]:
    try:
        results = classify(hashes)
    except SpineError as err:
        return [f"spine: {err}"]
    return errors(results, lexical_formulas(root, hashes))


def main(
    argv: list[str] | None = None, classify: Classifier | None = None, root: Path | None = None
) -> int:
    parser = argparse.ArgumentParser(prog="spine")
    sub = parser.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check", help="fail unless each new statement is atomic or composed")
    c.add_argument("--fast", action="store_true", help="use the fast path's outputs, no lake")
    c.add_argument("hashes", nargs="*")
    k = sub.add_parser("canary", help="classify built statements; fail on new mixed ones")
    k.add_argument("hashes", nargs="*")
    args = parser.parse_args(argv)
    root = root or Path.cwd()
    for h in args.hashes:
        if not layout.HASH_RE.match(h):
            print(f"error: {h[:40]!r} is not a statement hash", file=sys.stderr)
            return 2
    if not args.hashes:
        print("no statements to classify")
        return 0
    if classify is None:
        fast = root / ".lake" / "fast" if getattr(args, "fast", False) else None
        classify = lean_classifier(root, lean_path=fast)
    if args.cmd == "check":
        errs = check(root, args.hashes, classify)
    else:
        try:
            errs = canary_errors(classify(args.hashes))
        except SpineError as err:
            errs = [f"spine: {err}"]
    for e in errs:
        print(f"error: {e}", file=sys.stderr)
    if errs:
        return 1
    print(f"ok: {len(args.hashes)} statement(s), each atomic or composed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
