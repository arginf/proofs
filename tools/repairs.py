"""Reviewed repairs for imported upstream code that no longer compiles on arginf's pins.

Upstream libraries build on their own Lean and Mathlib; arginf compiles everything on one pin, so
some upstream proofs drift (a lemma renamed, a `simp` call that now loops). `repairs.toml` at the
repository root holds two kinds of fix, both added by ordinary maintainer-reviewed PRs:

- `[[patch]]`: replace one exact piece of one upstream module, at one upstream commit. The
  importer applies every matching patch to upstream's text before porting, on every run, so a
  rerun never loses a fix. A patch that no longer matches exactly once is an issue for a person,
  never a guess.
- `tactics`: replacement tactics, tried in order by the repair search on a failing proof line.

Neither can weaken anything: replacements and tactics must pass the theorem-folder allowlist and
may not contain `sorry` or `admit`, the ported file is checked again, and the kernel checks that
the repaired proof proves the unchanged statement. A repair changes how something is proved,
never what.
"""

from __future__ import annotations

import json
import re
import tomllib
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import safety
except ImportError:  # pragma: no cover
    import safety  # type: ignore[no-redef, import-not-found]

REPAIRS_FILE = "repairs.toml"
MAX_TEXT = 4000  # characters of `find` or `replace`
MAX_REASON = 200
MAX_TACTIC = 200
MAX_TACTICS = 100
_ORIGIN_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,63}$")
_COMMIT_RE = re.compile(r"^[0-9a-f]{40}$")
_MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
_GIVE_UP_RE = re.compile(r"(?<![\w.'])(?:sorry|admit)(?![\w'!?])")
_PATCH_KEYS = ("origin", "commit", "module", "find", "replace", "reason")
_TOP_KEYS = frozenset({"patch", "tactics"})


@dataclass(frozen=True, slots=True)
class Patch:
    origin: str  # sources.toml origin key
    commit: str  # the upstream commit whose text `find` comes from
    module: str  # upstream module name
    find: str  # exact text, which must occur exactly once in the module
    replace: str
    reason: str  # one line, shown in the import PR and in the attempt's `changes`


@dataclass(frozen=True, slots=True)
class Repairs:
    patches: tuple[Patch, ...]
    tactics: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class Applied:
    texts: dict[str, str]  # every module's text, patched where a patch matched
    applied: dict[str, tuple[str, ...]]  # module -> reasons of the patches applied, in order
    issues: tuple[str, ...]  # stale, ambiguous or unused patches, for a person


def _toml(v: str) -> str:
    """A TOML basic string (JSON's escapes are a subset of TOML's)."""
    return json.dumps(v, ensure_ascii=False)


def _code_errors(code: str) -> list[str]:
    errors = safety._body_errors(code, attribute_commands=True)
    if _GIVE_UP_RE.search(code):
        errors.append("`sorry` and `admit` are not repairs")
    return errors


def _patch(i: int, raw: object) -> tuple[Patch | None, list[str]]:
    where = f"patch {i + 1}"
    if not isinstance(raw, dict):
        return None, [f"{where}: not a table"]
    errors = [f"{where}: unknown key {k!r}" for k in raw if k not in _PATCH_KEYS]
    vals: dict[str, str] = {}
    for k in _PATCH_KEYS:
        v = raw.get(k)
        if not isinstance(v, str):
            errors.append(f"{where}: {k} is missing or not a string")
        else:
            vals[k] = v
    if errors:
        return None, errors
    if not _ORIGIN_RE.match(vals["origin"]):
        errors.append(f"{where}: origin must be a sources.toml origin key")
    if not _COMMIT_RE.match(vals["commit"]):
        errors.append(f"{where}: commit must be 40 lowercase hex digits")
    if not _MODULE_RE.match(vals["module"]):
        errors.append(f"{where}: module must be a Lean module name")
    for k in ("find", "replace"):
        if not vals[k].strip() or len(vals[k]) > MAX_TEXT:
            errors.append(f"{where}: {k} must be 1 to {MAX_TEXT} characters")
    r = vals["reason"]
    if not r.strip() or len(r) > MAX_REASON or any(c in r for c in "\r\n`"):
        errors.append(f"{where}: reason must be one line of 1 to {MAX_REASON} characters")
    errors += [f"{where}: replace: {e}" for e in _code_errors(vals["replace"])]
    if vals["find"] == vals["replace"]:
        errors.append(f"{where}: replace changes nothing")
    if errors:
        return None, errors
    return Patch(**vals), []


def _tactics(raw: object) -> tuple[tuple[str, ...], list[str]]:
    if not isinstance(raw, list):
        return (), ["tactics must be a list of strings"]
    if len(raw) > MAX_TACTICS:
        return (), [f"tactics: at most {MAX_TACTICS}"]
    errors: list[str] = []
    seen: set[str] = set()
    for i, t in enumerate(raw):
        where = f"tactic {i + 1}"
        if not isinstance(t, str):
            errors.append(f"{where}: not a string")
            continue
        if not t.strip() or len(t) > MAX_TACTIC or "\n" in t or "\r" in t:
            errors.append(f"{where}: must be one line of 1 to {MAX_TACTIC} characters")
        errors += [f"{where}: {e}" for e in _code_errors(t)]
        if t in seen:
            errors.append(f"{where}: duplicate")
        seen.add(t)
    return tuple(raw), errors


def parse(text: str) -> tuple[Repairs | None, list[str]]:
    """The repairs file, or None and every error (by entry number, never echoing content)."""
    try:
        raw: dict[str, Any] = tomllib.loads(text)
    except tomllib.TOMLDecodeError:
        return None, [f"{REPAIRS_FILE} is not valid TOML"]
    errors = [f"unknown key {k!r}" for k in raw if k not in _TOP_KEYS]
    tactics, errs = _tactics(raw.get("tactics", []))
    errors += errs
    patches: list[Patch] = []
    raw_patches = raw.get("patch", [])
    if not isinstance(raw_patches, list):
        errors.append("patch must be an array of tables")
        raw_patches = []
    seen: set[tuple[str, str, str, str]] = set()
    for i, rp in enumerate(raw_patches):
        p, errs = _patch(i, rp)
        errors += errs
        if p is not None:
            key = (p.origin, p.commit, p.module, p.find)
            if key in seen:
                errors.append(f"patch {i + 1}: duplicate of an earlier patch")
            seen.add(key)
            patches.append(p)
    if errors:
        return None, errors
    return Repairs(tuple(patches), tactics), []


def load(root: Path) -> tuple[Repairs | None, list[str]]:
    path = root / REPAIRS_FILE
    if not path.is_file():
        return Repairs((), ()), []
    return parse(path.read_text(encoding="utf-8"))


def apply(patches: Sequence[Patch], origin: str, commit: str, texts: Mapping[str, str]) -> Applied:
    """Every patch for this origin and commit, applied in file order to upstream module text."""
    out = dict(texts)
    applied: dict[str, list[str]] = {}
    issues: list[str] = []
    for p in patches:
        if p.origin != origin or p.commit != commit:
            continue
        if p.module not in out:
            issues.append(f"repairs.toml: a patch for {p.module} names a module not in this import")
            continue
        n = out[p.module].count(p.find)
        if n != 1:
            issues.append(
                f"repairs.toml: a patch for {p.module} matches {n} times, not once; "
                "update or remove it"
            )
            continue
        out[p.module] = out[p.module].replace(p.find, p.replace)
        applied.setdefault(p.module, []).append(p.reason)
    return Applied(out, {m: tuple(rs) for m, rs in applied.items()}, tuple(issues))
