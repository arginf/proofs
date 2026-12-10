"""Faithfulness check: seeded statements against the upstream theorems they restate.

Python 3.11+, stdlib only. A seeded statement (a `sources.toml` entry with `origin`, `decl` and
`file`) is arginf's restatement of an upstream theorem. Its text is compiled inside the upstream
library at the origin's pinned commit, and Lean must find it definitionally equal to the
upstream declaration's type with universe parameters set to 0 (seeded statements specialise
`Type*` to `Type`). That is the importer's own round trip (`lean/Extract.lean`, `roundTrips`),
so imported and seeded statements meet the same test.

`plan` writes the checker's inputs for one origin; `.github/workflows/faithful.yml` builds the
upstream modules and runs the checker in a container (upstream code is untrusted), and
`report` reads its output strictly: a missing, unknown or malformed line never counts as a
match. Statements that import other statements are skipped: their text names arginf
statements that don't exist upstream.
"""

from __future__ import annotations

import json
import re
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

try:  # `python3 tools/x.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import arginf, layout, sources
except ImportError:  # pragma: no cover
    import arginf  # type: ignore[no-redef, import-not-found]
    import layout  # type: ignore[no-redef, import-not-found]
    import sources  # type: ignore[no-redef, import-not-found]

MAX_REASON = 300
_PART = r"(?:[A-Za-z_][A-Za-z0-9_'!?]*|«[A-Za-z0-9_. ]+»)"
_DECL_RE = re.compile(rf"^{_PART}(?:\.{_PART})*$")
_FILE_RE = re.compile(r"^[A-Za-z0-9_]+(?:/[A-Za-z0-9_]+)*\.lean$")
_REPO_RE = re.compile(r"^https://github\.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)$")
_IMPORT_RE = re.compile(r"(?m)^import\s+(\S+)")


class FaithfulError(ValueError):
    """The plan can't be made (unknown origin, bad sources)."""


@dataclass(frozen=True, slots=True)
class Target:
    hash: str
    decl: str  # the upstream declaration
    module: str  # its module, as a dotted name
    text: str  # our statement's Prop, normalized to one line


@dataclass(frozen=True, slots=True)
class Plan:
    origin: str
    repository: str  # owner/name on GitHub
    commit: str
    targets: tuple[Target, ...]
    modules: tuple[str, ...]  # sorted, unique
    skipped: tuple[str, ...]  # "<hash>: reason"


def target_error(decl: str, file: str) -> str | None:
    """Why a `decl`/`file` pair can't be passed to the checker, or None."""
    if not _DECL_RE.match(decl):
        return f"declaration name {decl!r} is not a plain Lean name"
    if not _FILE_RE.match(file):
        return f"file {file!r} is not a plain relative .lean path"
    return None


def origins(root: Path) -> list[str]:
    """Origin keys that have at least one seeded statement, sorted."""
    srcs = _load(root)
    return sorted({c.origin.key for c in srcs.citations.values() if c.origin and c.decl})


def _load(root: Path) -> sources.Sources:
    srcs, errors = sources.load(root)
    if errors:
        raise FaithfulError("sources.toml has errors: " + "; ".join(errors[:5]))
    return srcs


def plan(root: Path, origin: str) -> Plan:
    srcs = _load(root)
    o = srcs.origins.get(origin)
    if o is None:
        raise FaithfulError(f"no origin {origin!r} in sources.toml")
    m = _REPO_RE.match(o.url)
    if m is None:
        raise FaithfulError(f"origin {origin!r} is not a GitHub repository URL")
    targets: list[Target] = []
    skipped: list[str] = []
    for h in sorted(srcs.citations):
        c = srcs.citations[h]
        if c.origin is None or c.origin.key != origin or c.decl is None or c.file is None:
            continue
        if err := target_error(c.decl, c.file):
            skipped.append(f"{h}: {err}")
            continue
        text = (layout.statement_dir(root, h) / "Statement.lean").read_text(encoding="utf-8")
        if any(i.startswith("Theorems.") for i in _IMPORT_RE.findall(text)):
            skipped.append(f"{h}: imports other statements, which don't exist upstream")
            continue
        module = c.file.removesuffix(".lean").replace("/", ".")
        targets.append(Target(h, c.decl, module, arginf.extract_statement(text)))
    modules = tuple(sorted({t.module for t in targets}))
    return Plan(origin, m.group(1), o.commit, tuple(targets), modules, tuple(skipped))


def lake_target(module: str) -> str:
    """A module name as `lake build` parses it: «quote» parts that aren't identifiers (`68`,
    `20_51`)."""
    ident = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
    return ".".join(c if ident.match(c) else f"«{c}»" for c in module.split("."))


def request_lines(p: Plan) -> str:
    """The checker's input: one JSON object per target."""
    rows = ({"hash": t.hash, "decl": t.decl, "text": t.text} for t in p.targets)
    return "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows)


def _reason(why: str) -> str:
    one = " ".join(why.split()).replace("`", "'")
    return one[: MAX_REASON - 1] + "…" if len(one) > MAX_REASON else one


def parse_results(p: Plan, out: str) -> dict[str, str | None]:
    """hash -> None (matches upstream) or why not. Anything unexpected is a failure."""
    wanted = {t.hash for t in p.targets}
    got: dict[str, str | None] = {}
    failed: dict[str, str] = {}
    for line in out.splitlines():
        try:
            row: Any = json.loads(line)
        except ValueError:
            continue
        if not isinstance(row, dict) or row.get("hash") not in wanted:
            continue
        h, ok, why = row["hash"], row.get("ok"), row.get("why")
        if not isinstance(ok, bool) or not isinstance(why, str):
            failed[h] = "malformed checker output"
        elif ok:
            got[h] = None
        else:
            failed[h] = _reason(why) or "not equal to the upstream statement"
    results: dict[str, str | None] = {}
    for h in sorted(wanted):
        if h in failed:
            results[h] = failed[h]
        elif h in got:
            results[h] = None
        else:
            results[h] = "no result from the checker"
    return results


def report(p: Plan, results: dict[str, str | None]) -> str:
    bad = {h: why for h, why in results.items() if why is not None}
    by_hash = {t.hash: t for t in p.targets}
    lines = [
        f"## Faithfulness: {p.origin} @ {p.commit[:12]}",
        "",
        f"{len(results) - len(bad)} of {len(results)} statements are definitionally equal to "
        "the upstream theorem they restate.",
        "",
    ]
    if bad:
        lines += ["Not confirmed (a person checks these):", ""]
        for h, why in bad.items():
            lines.append(f"- `{h}` vs `{by_hash[h].decl}`: {why}")
        lines.append("")
    if p.skipped:
        lines += ["Skipped:", ""]
        lines += [f"- {s}" for s in p.skipped]
        lines.append("")
    return "\n".join(lines)


def checker_source(lean_dir: Path) -> str:
    """Spine.lean's walker, Extract.lean without its `main`, then Faithful.lean."""
    spine = (lean_dir / "Spine.lean").read_text(encoding="utf-8")
    extract = (lean_dir / "Extract.lean").read_text(encoding="utf-8")
    head, sep, _ = spine.partition("\ndef main")
    body, sep2, _ = extract.partition("\nunsafe def main")
    if not (sep and sep2):
        raise FaithfulError("Spine.lean or Extract.lean has no main to cut at")
    faithful = (lean_dir / "Faithful.lean").read_text(encoding="utf-8")
    return head.rstrip() + "\n\n" + body.rstrip() + "\n\n" + faithful


def main(argv: Sequence[str] | None = None) -> int:
    import argparse
    import sys

    ap = argparse.ArgumentParser(prog="faithful")
    sub = ap.add_subparsers(dest="cmd", required=True)
    o = sub.add_parser("origins", help="print origin keys with seeded statements")
    o.add_argument("--root", default=".")
    pl = sub.add_parser("plan", help="write the checker's inputs; print repository and commit")
    for flag in ("--root", "--origin", "--out"):
        pl.add_argument(flag, required=True)
    rp = sub.add_parser("report", help="read the checker's output; exit 1 on any mismatch")
    for flag in ("--root", "--origin", "--results", "--summary"):
        rp.add_argument(flag, required=True)
    args = ap.parse_args(argv)
    try:
        root = Path(args.root)
        if args.cmd == "origins":
            print(json.dumps(origins(root)))
            return 0
        p = plan(root, args.origin)
        if args.cmd == "plan":
            out = Path(args.out)
            out.mkdir(parents=True, exist_ok=True)
            (out / "request.jsonl").write_text(request_lines(p), encoding="utf-8")
            (out / "modules.txt").write_text("".join(m + "\n" for m in p.modules), "utf-8")
            targets = "".join(lake_target(m) + "\n" for m in p.modules)
            (out / "targets.txt").write_text(targets, encoding="utf-8")
            lean_dir = Path(__file__).resolve().parent / "lean"
            (out / "Run.lean").write_text(checker_source(lean_dir), encoding="utf-8")
            print(f"repository={p.repository}")
            print(f"commit={p.commit}")
            print(f"count={len(p.targets)}")
            return 0
        out_text = Path(args.results).read_text(encoding="utf-8")
        results = parse_results(p, out_text)
        text = report(p, results)
        Path(args.summary).write_text(text, encoding="utf-8")
        print(text)
        return 1 if any(why is not None for why in results.values()) else 0
    except (FaithfulError, OSError, arginf.ToolError) as err:
        print(f"faithful: {err}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
