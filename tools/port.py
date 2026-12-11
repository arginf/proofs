"""`arginf.py port`: a Lean file that compiles for you, as an attempt on one statement.

The importer ports whole upstream libraries; this ports one file with the same porter, so a
proof written in ordinary Lean (docstrings, comments, `#eval`, linter options, the module
system's `public import`) becomes an attempt the theorem-folder rules accept:

- comments, `#` commands and options outside our caps are dropped (dropped options are noted,
  since a proof may have needed one); allowed `set_option`s are kept as they are;
- imports are kept (normalized to plain `import`); ones outside the allowlist are errors;
- the file's code goes inside the attempt's namespace, followed by
  `theorem proof : Theorems.«<hash>».statement := @<decl>`, so the audit checks that your
  declaration's type is exactly the statement;
- what the allowlist still refuses (a string literal, a `macro`, `native_decide`) is listed
  for you to fix by hand; the attempt is written either way, so you can edit and `seal` it.

Unlike an import, `port` sets no section-wide heartbeat budget: the file keeps its own.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import arginf, importer, layout
except ImportError:  # pragma: no cover
    import arginf  # type: ignore[no-redef, import-not-found]
    import importer  # type: ignore[no-redef, import-not-found]
    import layout  # type: ignore[no-redef, import-not-found]

_PART = r"(?:[A-Za-z_][A-Za-z0-9_']*|«[^»\n]+»)"
_DECL_RE = re.compile(rf"^{_PART}(?:\.{_PART})*$")
_IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(.+?)\s*$")
_PROOF_DECL_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]\n]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance)\s+proof(?![\w'.])"
)
_DROPPED = "was dropped"


@dataclass(frozen=True, slots=True)
class PortResult:
    attempt: str  # the new attempt's hash (its folder name)
    errors: tuple[str, ...]  # what a person must fix before CI accepts the attempt
    notes: tuple[str, ...]  # what the porter changed or dropped that may matter


def _imports(code: str, own: str) -> list[str]:
    out: list[str] = []
    for line in code.splitlines():
        if m := _IMPORT_RE.match(line):
            for mod in m.group(1).split():
                if mod != own and mod not in out:
                    out.append(mod)
    return out


def _declares(code: str, decl: str) -> bool:
    last = re.findall(_PART, decl)[-1]
    kinds = r"(?:theorem|lemma|def|abbrev|instance)"
    return bool(re.search(rf"\b{kinds}\s+(?:\S+\.)?{re.escape(last)}(?![\w'.])", code))


def port_file(root: Path, h: str, text: str, decl: str, parent: str | None = None) -> PortResult:
    """Write a new attempt on statement `h` from a Lean file proving it by `decl`."""
    if (
        not layout.HASH_RE.match(h)
        or not (layout.statement_dir(root, h) / "Statement.lean").is_file()
    ):
        raise arginf.ToolError(f"no statement {h!r}")
    if not _DECL_RE.match(decl):
        raise arginf.ToolError(f"{decl!r} is not a Lean declaration name")
    if re.findall(_PART, decl)[-1] == "proof":
        raise arginf.ToolError("the attempt defines `proof` itself: rename your declaration")
    if parent is not None and not layout.attempt_dir(root, h, parent).is_dir():
        raise arginf.ToolError(f"no attempt {parent} on statement {h}")
    code = arginf.strip_comments(text)
    imports = _imports(code, layout.statement_module(h))
    ported = importer.port_module("input", text, budget={})
    notes = [i for i in ported.issues if _DROPPED in i] + list(ported.rewrites)
    errors = [i for i in ported.issues if _DROPPED not in i]
    if not _declares(ported.code, decl):
        errors.append(f"no declaration named `{decl}` found in the file")
    if _PROOF_DECL_RE.search(ported.code):
        errors.append("the file declares something named `proof`: rename it (the attempt adds it)")
    statement = f"{layout.statement_namespace(h)}.statement"
    body = "\n".join(
        [*(f"import {m}" for m in imports), "", ported.code.strip(), "",
         f"theorem proof : {statement} := @{decl}"]
    )  # fmt: skip
    a = arginf.attempt_hash(body, parent)
    folder = layout.attempt_dir(root, h, a)
    if folder.exists():
        raise arginf.ToolError(f"attempt {a} already exists: this file was ported before")
    arginf._write_attempt(folder, h, a, body, parent)
    errors += [e for e in arginf.check_attempt(folder) if e not in errors]
    return PortResult(a, tuple(errors), tuple(notes))
