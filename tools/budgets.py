"""Reviewed heartbeat budgets above the default cap, per statement (stdlib only).

A declaration in a theorem folder may set `maxHeartbeats` up to `safety.OPTION_CAPS` (4,000,000).
Some proofs need more, typically a large `decide` (the kernel's evaluation counts against the
same budget). `budgets.toml` at the repository root raises the cap for every attempt on one
statement, up to `CEILING`, with a reason:

    [[budget]]
    statement = "<statement hash>"
    max_heartbeats = 20000000
    reason = "decide over all 4-colourings of the graph"

The file lives outside Theorems/, so only a maintainer-reviewed PR can change it, and automerge
reads it from main, never from the PR it is judging. An invalid file grants nothing (every
attempt keeps the default cap) and fails check-all. The lean job's 60-minute limit still bounds
a whole PR.
"""

from __future__ import annotations

import re
import tomllib
from collections.abc import Mapping
from pathlib import Path
from typing import Any

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import layout, safety
except ImportError:  # pragma: no cover
    import layout  # type: ignore[no-redef, import-not-found]
    import safety  # type: ignore[no-redef, import-not-found]

BUDGETS_FILE = "budgets.toml"
DEFAULT = safety.OPTION_CAPS["maxHeartbeats"]
CEILING = 40_000_000
MAX_REASON = 200
_KEYS = ("statement", "max_heartbeats", "reason")
_HASH_RE = re.compile(rf"^[0-9a-f]{{{layout.HASH_LEN}}}$")


def _entry(i: int, raw: object) -> tuple[tuple[str, int] | None, list[str]]:
    where = f"{BUDGETS_FILE}: budget {i + 1}"
    if not isinstance(raw, dict):
        return None, [f"{where}: not a table"]
    errors = [f"{where}: unknown key" for k in raw if k not in _KEYS]
    h, n, reason = raw.get("statement"), raw.get("max_heartbeats"), raw.get("reason")
    if not isinstance(h, str) or not _HASH_RE.match(h):
        errors.append(f"{where}: statement must be a {layout.HASH_LEN}-digit statement hash")
    if isinstance(n, bool) or not isinstance(n, int) or not DEFAULT < n <= CEILING:
        errors.append(
            f"{where}: max_heartbeats must be an integer above {DEFAULT} and at most {CEILING}"
        )
    if (
        not isinstance(reason, str)
        or not reason.strip()
        or len(reason) > MAX_REASON
        or any(c in reason for c in "\r\n`")
    ):
        errors.append(
            f"{where}: reason must be one line of 1 to {MAX_REASON} characters, no backticks"
        )
    if errors:
        return None, errors
    assert isinstance(h, str) and isinstance(n, int)
    return (h, n), []


def parse(text: str) -> tuple[dict[str, int], list[str]]:
    """Statement hash -> heartbeat cap, or {} and every error (never echoing content)."""
    try:
        raw: dict[str, Any] = tomllib.loads(text)
    except tomllib.TOMLDecodeError:
        return {}, [f"{BUDGETS_FILE} is not valid TOML"]
    errors = [f"{BUDGETS_FILE}: unknown top-level key" for k in raw if k != "budget"]
    entries = raw.get("budget", [])
    if not isinstance(entries, list):
        return {}, errors + [f"{BUDGETS_FILE}: budget must be an array of tables"]
    out: dict[str, int] = {}
    for i, e in enumerate(entries):
        got, errs = _entry(i, e)
        errors += errs
        if got is not None:
            if got[0] in out:
                errors.append(f"{BUDGETS_FILE}: budget {i + 1}: a second budget for one statement")
            out[got[0]] = got[1]
    return ({}, errors) if errors else (out, [])


def load(root: Path) -> tuple[dict[str, int], list[str]]:
    path = root / BUDGETS_FILE
    if not path.is_file():
        return {}, []
    return parse(path.read_text(encoding="utf-8"))


def cap(budgets: Mapping[str, int], h: str) -> int:
    return budgets.get(h, DEFAULT)


def errors(root: Path) -> list[str]:
    """check-all: the file parses and every budget names a statement in the repository."""
    got, errs = load(root)
    return errs + [
        f"{BUDGETS_FILE}: budget for unknown statement {h}"
        for h in got
        if not (layout.statement_dir(root, h) / "Statement.lean").is_file()
    ]
