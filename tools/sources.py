"""Where seeded statements come from: citations and licences (Python 3.11+, stdlib only).

sources.toml lives outside Theorems/, so only a maintainer can change it, and it never touches a
statement's hash (theorem files can't hold comments, so attribution can't live in them).

    [origins.<key>]                 # a repository whose Lean text a statement was adapted from
    name = "Formal Conjectures"
    url = "https://github.com/<owner>/<repo>"
    commit = "<40 hex>"             # the pinned revision the text was taken from
    license = "Apache-2.0"          # SPDX id; must be in IMPORTABLE_LICENSES
    changes = "..."                 # what was changed (Apache-2.0 section 4(b))

    [statements."<hash>"]
    title = "Twin prime conjecture"
    references = ["https://..."]    # the mathematical sources: cited, never copied
    origin = "<key>"                # optional; with it, decl, file and copyright are required
    decl = "TwinPrimes.twin_primes"
    file = "FormalConjectures/Wikipedia/TwinPrimes.lean"
    line = 31                       # optional
    copyright = "Copyright 2025 The Formal Conjectures Authors"
    solved = { note = "...", by = ["..."], date = "2026-11", references = ["https://..."] }
                                    # optional: answered elsewhere; by/date optional

`solved` marks a statement whose answer is known outside arginf (a paper, a formal proof
elsewhere). It stays provable here; the site shows the note and links next to it.

    [externals."<attempt hash>"]    # a proof from elsewhere, ported by a maintainer
    statement = "<hash>"            # must be marked `solved` above
    by = ["..."]                    # the proof's authors, as its source names them
    date = "2026-11"                # optional: the source's own date
    license = "Apache-2.0"          # the proof's licence; must be in IMPORTABLE_LICENSES
    copyright = "Copyright 2026 ..."
    references = ["https://..."]    # stable links to the proof that was ported
    changes = "..."                 # what porting changed

An external proof is an ordinary attempt folder (built, kernel-checked and audited like any
other), so others can import it or continue it. It is labelled with its authors, never credited
to a contributor, and contributors' badges are measured against it: no "first proof" or credit
after it landed, and "shortest" only for a strictly shorter proof (tools/ledger.py, provenance.py).

    [revoked."<attempt hash>"]      # a maintainer withdraws that proof's 💡 and credit
    statement = "<hash>"
    reason = "Copied from an earlier source."   # shown on the site in place of the badge
    date = "2026-12-11"             # when it was revoked

A revoked proof stays a proof (it still counts for Verified and can be imported); only its 💡
and its cap credit go, and the next earliest proof is first (tools/provenance.py, ledger.py).
External proofs are never revoked: remove the `externals` entry instead.

A statement without `origin` is our own formalization of the cited references. Prose from
sources under share-alike or all-rights-reserved terms is never copied here: only links.
"""

from __future__ import annotations

import datetime
import re
import tomllib
import unicodedata
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import layout
except ImportError:  # pragma: no cover
    import layout  # type: ignore[no-redef, import-not-found]

SOURCES_FILE = "sources.toml"

# Licences whose text can be copied into this Apache-2.0 repository with attribution.
# Share-alike (CC-BY-SA, GPL) and unlicensed text is refused: cite it in `references` instead.
IMPORTABLE_LICENSES = frozenset(
    {"Apache-2.0", "MIT", "BSD-2-Clause", "BSD-3-Clause", "CC0-1.0", "CC-BY-4.0"}
)

MAX_TEXT = 200
MAX_CHANGES = 1000
MAX_REFERENCES = 20
_ORIGIN_KEY_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,63}$")
_REPO_URL_RE = re.compile(r"^https://github\.com/[A-Za-z0-9][A-Za-z0-9-]{0,38}/[A-Za-z0-9._-]+$")
_COMMIT_RE = re.compile(r"^[0-9a-f]{40}$")
LEAN_RE = re.compile(r"^leanprover/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?$")
_DECL_RE = re.compile(r"^[^\s\"`]{1,300}$")
_PATH_PART_RE = re.compile(r"^[A-Za-z0-9_.«»-]+$")
_URL_RE = re.compile(r"^https://[A-Za-z0-9.-]+\.[A-Za-z]{2,}(?:[/?#][^\s<>\"`]*)?$")

# Links that don't change under a "solved" claim: a DOI, an arXiv abstract, a GitHub file pinned to
# a commit, or a dated Wayback Machine snapshot. Live pages need a snapshot. CI checks the shape
# only (offline); a maintainer checks the snapshot exists before merging.
_STABLE_RES = (
    re.compile(r"^https://doi\.org/10\.[^\s]+$"),
    re.compile(r"^https://arxiv\.org/abs/(?:\d{4}\.\d{4,5}|[a-z.-]+/\d{7})(?:v\d+)?$"),
    re.compile(r"^https://github\.com/[A-Za-z0-9-]+/[A-Za-z0-9._-]+/blob/[0-9a-f]{40}/[^\s]+$"),
    re.compile(r"^https://web\.archive\.org/web/\d{14}/https?://[^\s]+$"),
)

_ORIGIN_KEYS = frozenset({"name", "url", "commit", "license", "changes"})
_ORIGIN_VERSIONS = frozenset({"lean", "mathlib"})  # optional, together: what upstream builds on
_ENTRY_REQUIRED = frozenset({"title", "references"})
_ORIGIN_ONLY = frozenset({"origin", "decl", "file", "line", "copyright"})
_ENTRY_KEYS = _ENTRY_REQUIRED | _ORIGIN_ONLY | {"solved"}
_SOLVED_REQUIRED = frozenset({"note", "references"})
_SOLVED_KEYS = _SOLVED_REQUIRED | {"by", "date"}
MAX_AUTHORS = 30
_EXTERNAL_REQUIRED = frozenset({"statement", "by", "license", "copyright", "references", "changes"})
_EXTERNAL_KEYS = _EXTERNAL_REQUIRED | {"date"}
_REVOKED_KEYS = frozenset({"statement", "reason", "date"})
_DATE_RE = re.compile(r"^(\d{4})(?:-(\d{2})(?:-(\d{2}))?)?$")
MAX_NOTE = 500


@dataclass(frozen=True, slots=True)
class Origin:
    key: str
    name: str
    url: str
    commit: str
    license: str
    changes: str
    lean: str | None = None  # upstream's toolchain, leanprover/lean4:vX.Y.Z[-rcN]
    mathlib: str | None = None  # upstream's Mathlib commit


@dataclass(frozen=True, slots=True)
class Solved:
    """The statement's answer is known elsewhere; it stays provable in arginf."""

    note: str
    references: tuple[str, ...]
    by: tuple[str, ...] = ()  # names as the cited source gives them: claimed, not verified
    date: str | None = None  # the evidence's own date (YYYY, YYYY-MM or YYYY-MM-DD)


@dataclass(frozen=True, slots=True)
class Citation:
    hash: str
    title: str
    references: tuple[str, ...]
    origin: Origin | None = None
    decl: str | None = None
    file: str | None = None
    line: int | None = None
    copyright: str | None = None
    solved: Solved | None = None

    def permalink(self) -> str | None:
        if self.origin is None or self.file is None:
            return None
        anchor = f"#L{self.line}" if self.line is not None else ""
        return f"{self.origin.url}/blob/{self.origin.commit}/{self.file}{anchor}"

    def record(self) -> dict[str, Any]:
        """The citation as index.json and the published detail files show it."""
        origin: dict[str, Any] | None = None
        if self.origin is not None:
            origin = {
                "name": self.origin.name,
                "url": self.origin.url,
                "commit": self.origin.commit,
                "license": self.origin.license,
                "copyright": self.copyright,
                "changes": self.origin.changes,
                "lean": self.origin.lean,
                "mathlib": self.origin.mathlib,
                "file": self.file,
                "decl": self.decl,
                "line": self.line,
                "permalink": self.permalink(),
            }
        solved: dict[str, Any] | None = None
        if self.solved is not None:
            solved = {
                "note": self.solved.note,
                "by": list(self.solved.by),
                "date": self.solved.date,
                "references": list(self.solved.references),
            }
        return {
            "title": self.title,
            "references": list(self.references),
            "origin": origin,
            "solved": solved,
        }


@dataclass(frozen=True, slots=True)
class External:
    """A proof from elsewhere, ported into an attempt folder by a maintainer."""

    attempt: str
    statement: str
    by: tuple[str, ...]  # as the cited source names them: claimed, not verified
    license: str
    copyright: str
    references: tuple[str, ...]
    changes: str
    date: str | None = None

    def record(self) -> dict[str, Any]:
        """The label index.json shows on the attempt."""
        return {
            "by": list(self.by),
            "date": self.date,
            "license": self.license,
            "copyright": self.copyright,
            "references": list(self.references),
            "changes": self.changes,
        }


@dataclass(frozen=True, slots=True)
class Revoked:
    """A maintainer's withdrawal of one proof's 💡 and credit (copied work, spam)."""

    attempt: str
    statement: str
    reason: str
    date: str

    def record(self) -> dict[str, Any]:
        """What index.json shows on the attempt, in place of the badge."""
        return {"reason": self.reason, "date": self.date}


@dataclass(frozen=True, slots=True)
class Sources:
    origins: dict[str, Origin] = field(default_factory=dict)
    citations: dict[str, Citation] = field(default_factory=dict)
    externals: dict[str, External] = field(default_factory=dict)  # by attempt hash
    revoked: dict[str, Revoked] = field(default_factory=dict)  # by attempt hash


def _text_error(value: object, limit: int = MAX_TEXT) -> str | None:
    """Plain one-line text: no control, format (bidi, zero-width) or surrogate characters."""
    if not isinstance(value, str):
        return "must be a string"
    if not value.strip():
        return "must not be empty"
    if len(value) > limit:
        return f"must be at most {limit} characters"
    if any(unicodedata.category(ch) in {"Cc", "Cf", "Cs", "Co", "Cn"} for ch in value):
        return "must not contain control or invisible characters"
    return None


def _path_error(value: object) -> str | None:
    if not isinstance(value, str) or not value.endswith(".lean") or len(value) > 300:
        return "must be a relative path to a .lean file"
    parts = value.split("/")
    if any(p in {"", ".", ".."} or not _PATH_PART_RE.match(p) for p in parts):
        return "must be a relative path to a .lean file"
    return None


def _url_error(value: object) -> str | None:
    if not isinstance(value, str) or len(value) > 500 or not _URL_RE.match(value):
        return "must be an https:// URL"
    return None


def _reference_errors(where: str, refs: object, stable: bool = False) -> list[str]:
    if not isinstance(refs, list):
        return [f"{where}: references must be a list of https:// URLs"]
    if not refs:
        return [f"{where}: needs at least one reference"]
    if len(refs) > MAX_REFERENCES:
        return [f"{where}: at most {MAX_REFERENCES} references"]
    errors = [f"{where}: reference {r!r} {err}" for r in refs if (err := _url_error(r))]
    if errors:
        return errors
    seen: set[str] = set()
    for r in refs:
        if r in seen:
            errors.append(f"{where}: duplicate reference {r!r}")
        seen.add(r)
        if stable and not any(p.match(r) for p in _STABLE_RES):
            errors.append(
                f"{where}: reference {r!r} must be a stable link (doi.org, arxiv.org/abs, a "
                "GitHub file at a 40-digit commit, or a dated web.archive.org snapshot)"
            )
    return errors


def _parse_solved(where: str, raw: object) -> tuple[Solved | None, list[str]]:
    where = f"{where}.solved"
    if not isinstance(raw, dict):
        return None, [f"{where}: solved must be a table with note and references"]
    errors = [f"{where}: unknown key {k!r}" for k in raw if k not in _SOLVED_KEYS]
    errors += [f"{where}: missing key {k!r}" for k in sorted(_SOLVED_REQUIRED - raw.keys())]
    if errors:
        return None, errors
    if err := _text_error(raw["note"], MAX_NOTE):
        errors.append(f"{where}: note {err}")
    errors += _reference_errors(where, raw["references"], stable=True)
    by = raw.get("by", [])
    errors += _names_errors(where, by) if "by" in raw else []
    date = raw.get("date")
    if date is not None and (err := _date_error(date)):
        errors.append(f"{where}: date {err}")
    if errors:
        return None, errors
    return Solved(raw["note"], tuple(raw["references"]), tuple(by), date), []


def _names_errors(where: str, by: object) -> list[str]:
    if not isinstance(by, list) or not by or len(by) > MAX_AUTHORS:
        return [f"{where}: by must be a non-empty list of names (at most {MAX_AUTHORS})"]
    errors = [f"{where}: by {name!r} {err}" for name in by if (err := _text_error(name))]
    if len(set(map(str, by))) != len(by):
        errors.append(f"{where}: by lists a name twice")
    return errors


def _license_error(value: object) -> str | None:
    if value in IMPORTABLE_LICENSES:
        return None
    return (
        f"license {value!r} does not allow importing its text; "
        f"use one of {sorted(IMPORTABLE_LICENSES)} or cite it in references instead"
    )


def _parse_external(
    root: Path, a: str, raw: object, citations: dict[str, Citation]
) -> tuple[External | None, list[str]]:
    where = f"{SOURCES_FILE}: externals.{a}"
    if not layout.HASH_RE.match(a):
        return None, [f"{where}: not an attempt hash"]
    if not isinstance(raw, dict):
        return None, [f"{where}: must be a table"]
    errors = [f"{where}: unknown key {k!r}" for k in raw if k not in _EXTERNAL_KEYS]
    errors += [f"{where}: missing key {k!r}" for k in sorted(_EXTERNAL_REQUIRED - raw.keys())]
    if errors:
        return None, errors
    h = raw["statement"]
    if not isinstance(h, str) or not layout.HASH_RE.match(h):
        return None, [f"{where}: statement must be a statement hash"]
    if not (layout.attempt_dir(root, h, a) / "Attempt.lean").is_file():
        return None, [f"{where}: no attempt {a} on statement {h}"]
    c = citations.get(h)
    if c is None or c.solved is None:
        errors.append(
            f"{where}: statement {h} is not marked solved elsewhere (add `solved` to its entry)"
        )
    errors += _names_errors(where, raw["by"])
    if err := _license_error(raw["license"]):
        errors.append(f"{where}: {err}")
    if err := _text_error(raw["copyright"]):
        errors.append(f"{where}: copyright {err}")
    if err := _text_error(raw["changes"], MAX_CHANGES):
        errors.append(f"{where}: changes {err}")
    errors += _reference_errors(where, raw["references"], stable=True)
    date = raw.get("date")
    if date is not None and (err := _date_error(date)):
        errors.append(f"{where}: date {err}")
    if errors:
        return None, errors
    return (
        External(
            attempt=a,
            statement=h,
            by=tuple(raw["by"]),
            license=raw["license"],
            copyright=raw["copyright"],
            references=tuple(raw["references"]),
            changes=raw["changes"],
            date=date,
        ),
        [],
    )


def _parse_revoked(
    root: Path, a: str, raw: object, externals: dict[str, External]
) -> tuple[Revoked | None, list[str]]:
    where = f"{SOURCES_FILE}: revoked.{a}"
    if not layout.HASH_RE.match(a):
        return None, [f"{where}: not an attempt hash"]
    if not isinstance(raw, dict):
        return None, [f"{where}: must be a table"]
    errors = [f"{where}: unknown key {k!r}" for k in raw if k not in _REVOKED_KEYS]
    errors += [f"{where}: missing key {k!r}" for k in sorted(_REVOKED_KEYS - raw.keys())]
    if errors:
        return None, errors
    h = raw["statement"]
    if not isinstance(h, str) or not layout.HASH_RE.match(h):
        return None, [f"{where}: statement must be a statement hash"]
    if not (layout.attempt_dir(root, h, a) / "Attempt.lean").is_file():
        errors.append(f"{where}: no attempt {a} on statement {h}")
    if a in externals:
        errors.append(f"{where}: an external proof is never revoked (edit its externals entry)")
    if err := _text_error(raw["reason"]):
        errors.append(f"{where}: reason {err}")
    date = raw["date"]
    if (err := _date_error(date)) or not isinstance(date, str) or len(date) != 10:
        errors.append(f"{where}: date {err or 'must be YYYY-MM-DD'}")
    if errors:
        return None, errors
    return Revoked(attempt=a, statement=h, reason=raw["reason"], date=date), []


def _date_error(value: object) -> str | None:
    """YYYY, YYYY-MM or YYYY-MM-DD, a real calendar date from 1600 on."""
    m = _DATE_RE.match(value) if isinstance(value, str) else None
    if m is None:
        return "must be a string YYYY, YYYY-MM or YYYY-MM-DD"
    y, mo, d = int(m.group(1)), m.group(2), m.group(3)
    try:
        datetime.date(y, int(mo or 1), int(d or 1))
    except ValueError:
        return "is not a real date"
    return None if y >= 1600 else "is before 1600"


def _parse_origin(key: str, raw: object) -> tuple[Origin | None, list[str]]:
    where = f"{SOURCES_FILE}: origins.{key}"
    if not _ORIGIN_KEY_RE.match(key):
        return None, [f"{where}: origin keys are lowercase letters, digits and dashes"]
    if not isinstance(raw, dict):
        return None, [f"{where}: must be a table"]
    errors = [
        f"{where}: unknown key {k!r}" for k in raw if k not in _ORIGIN_KEYS | _ORIGIN_VERSIONS
    ]
    errors += [f"{where}: missing key {k!r}" for k in sorted(_ORIGIN_KEYS - raw.keys())]
    if len(_ORIGIN_VERSIONS & raw.keys()) == 1:
        errors.append(f"{where}: lean and mathlib go together")
    if errors:
        return None, errors
    if err := _text_error(raw["name"]):
        errors.append(f"{where}: name {err}")
    if err := _text_error(raw["changes"], MAX_CHANGES):
        errors.append(f"{where}: changes {err}")
    url = raw["url"]
    if not isinstance(url, str) or not _REPO_URL_RE.match(url) or ".." in url:
        errors.append(f"{where}: url must be https://github.com/<owner>/<repo>")
    if not isinstance(raw["commit"], str) or not _COMMIT_RE.match(raw["commit"]):
        errors.append(f"{where}: commit must be a full 40-digit commit hash")
    if err := _license_error(raw["license"]):
        errors.append(f"{where}: {err}")
    lean, mathlib = raw.get("lean"), raw.get("mathlib")
    if lean is not None and not (isinstance(lean, str) and LEAN_RE.match(lean)):
        errors.append(f"{where}: lean must be leanprover/lean4:vX.Y.Z or vX.Y.Z-rcN")
    if mathlib is not None and not (isinstance(mathlib, str) and _COMMIT_RE.match(mathlib)):
        errors.append(f"{where}: mathlib must be a full 40-digit commit hash")
    if errors:
        return None, errors
    return (
        Origin(key, raw["name"], url, raw["commit"], raw["license"], raw["changes"], lean, mathlib),
        [],
    )


def _parse_entry(
    root: Path, h: str, raw: object, origins: dict[str, Origin]
) -> tuple[Citation | None, list[str]]:
    where = f"{SOURCES_FILE}: statements.{h}"
    if not layout.HASH_RE.match(h):
        return None, [f"{where}: not a statement hash"]
    if not layout.statement_dir(root, h).is_dir():
        return None, [f"{where}: no statement folder for this hash"]
    if not isinstance(raw, dict):
        return None, [f"{where}: must be a table"]
    errors = [f"{where}: unknown key {k!r}" for k in raw if k not in _ENTRY_KEYS]
    errors += [f"{where}: missing key {k!r}" for k in sorted(_ENTRY_REQUIRED - raw.keys())]
    has_origin = "origin" in raw
    if has_origin:
        need = sorted(_ORIGIN_ONLY - {"line"} - raw.keys())
        errors += [f"{where}: missing key {k!r}" for k in need]
    else:
        extra = sorted(_ORIGIN_ONLY & raw.keys())
        errors += [f"{where}: {k!r} is allowed only with origin" for k in extra]
    if errors:
        return None, errors

    if err := _text_error(raw["title"]):
        errors.append(f"{where}: title {err}")
    refs = raw["references"]
    errors += _reference_errors(where, refs)
    solved: Solved | None = None
    if "solved" in raw:
        solved, errs = _parse_solved(where, raw["solved"])
        errors += errs

    origin: Origin | None = None
    line: int | None = None
    if has_origin:
        origin = origins.get(raw["origin"]) if isinstance(raw["origin"], str) else None
        if origin is None:
            errors.append(f"{where}: unknown origin {raw['origin']!r}")
        if not isinstance(raw["decl"], str) or not _DECL_RE.match(raw["decl"]):
            errors.append(f"{where}: decl must be a Lean declaration name")
        if err := _path_error(raw["file"]):
            errors.append(f"{where}: file {err}")
        if err := _text_error(raw["copyright"]):
            errors.append(f"{where}: copyright {err}")
        if "line" in raw:
            v = raw["line"]
            if isinstance(v, bool) or not isinstance(v, int) or v < 1:
                errors.append(f"{where}: line must be a positive integer")
            else:
                line = v
    if errors:
        return None, errors
    return (
        Citation(
            hash=h,
            title=raw["title"],
            references=tuple(refs),
            origin=origin,
            decl=raw.get("decl"),
            file=raw.get("file"),
            line=line,
            copyright=raw.get("copyright"),
            solved=solved,
        ),
        [],
    )


def parse(root: Path, text: str) -> tuple[Sources, list[str]]:
    """Valid citations keyed by statement hash, and every problem found."""
    try:
        raw: dict[str, Any] = tomllib.loads(text)
    except tomllib.TOMLDecodeError as err:
        return Sources(), [f"{SOURCES_FILE}: {err}"]
    tables = {"origins", "statements", "externals", "revoked"}
    errors = [f"{SOURCES_FILE}: unknown table {k!r}" for k in raw if k not in tables]
    origins: dict[str, Origin] = {}
    raw_origins = raw.get("origins", {})
    if not isinstance(raw_origins, dict):
        errors.append(f"{SOURCES_FILE}: origins must be a table")
        raw_origins = {}
    for key, value in raw_origins.items():
        o, errs = _parse_origin(key, value)
        errors += errs
        if o is not None:
            origins[key] = o
    citations: dict[str, Citation] = {}
    raw_statements = raw.get("statements", {})
    if not isinstance(raw_statements, dict):
        errors.append(f"{SOURCES_FILE}: statements must be a table")
        raw_statements = {}
    for h, value in raw_statements.items():
        c, errs = _parse_entry(root, h, value, origins)
        errors += errs
        if c is not None:
            citations[h] = c
    externals: dict[str, External] = {}
    raw_externals = raw.get("externals", {})
    if not isinstance(raw_externals, dict):
        errors.append(f"{SOURCES_FILE}: externals must be a table")
        raw_externals = {}
    for a, value in raw_externals.items():
        x, errs = _parse_external(root, a, value, citations)
        errors += errs
        if x is not None:
            externals[a] = x
    revoked: dict[str, Revoked] = {}
    raw_revoked = raw.get("revoked", {})
    if not isinstance(raw_revoked, dict):
        errors.append(f"{SOURCES_FILE}: revoked must be a table")
        raw_revoked = {}
    for a, value in raw_revoked.items():
        r, errs = _parse_revoked(root, a, value, externals)
        errors += errs
        if r is not None:
            revoked[a] = r
    return Sources(origins, citations, externals, revoked), errors


def load(root: Path) -> tuple[Sources, list[str]]:
    path = root / SOURCES_FILE
    if not path.is_file():
        return Sources(), []
    return parse(root, path.read_text(encoding="utf-8"))


def external_record(srcs: Sources, a: str) -> dict[str, Any] | None:
    x = srcs.externals.get(a)
    return x.record() if x is not None else None


def revoked_record(srcs: Sources, a: str) -> dict[str, Any] | None:
    r = srcs.revoked.get(a)
    return r.record() if r is not None else None


def record(srcs: Sources, h: str) -> dict[str, Any] | None:
    c = srcs.citations.get(h)
    return c.record() if c is not None else None
