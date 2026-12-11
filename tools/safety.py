"""Lexical allowlist for theorem folders (Python 3.11+, standard library only).

Lean can run code while it compiles a file (`#eval`, `run_cmd`, macros, elaborators, simprocs)
and while it imports one (`initialize`). CI compiles untrusted Lean on the same runner that
decides whether a proof is verified, so theorem folders may hold only plain declarations.
This module is the first layer. The second is CI's kernel re-check (`leanchecker`), which
replays every declaration in a fresh kernel without running initializers.

The rules are deliberately strict: a proof that needs something refused here can be merged
by a maintainer after review.
"""

from __future__ import annotations

import re
from pathlib import Path

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import layout
except ImportError:  # pragma: no cover
    import layout  # type: ignore[no-redef, import-not-found]

MAX_BYTES = 512 * 1024
MAX_DIGITS = 20
ROOT_DIR = layout.ROOT_DIR
ALLOWED_IMPORT_ROOTS = frozenset({"Init", "Std", "Lean", "Mathlib", "Cslib", "CslibFrontier"})
# Theorems.«ab».«hash».Statement or …attempts.«cd».«attempt».Attempt: shard checked against the
# hash, HASH_LEN digits (tools/layout.py).
_THEOREM_IMPORT_RE = layout.THEOREM_MODULE_RE
_MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")

# Commands and modifiers that run code, extend the parser, add axioms or skip checks.
FORBIDDEN_KEYWORDS = frozenset(
    {
        "axiom",
        "opaque",
        "unsafe",
        "partial",
        "extern",
        "export",
        "initialize",
        "builtin_initialize",
        "run_cmd",
        "run_elab",
        "run_meta",
        "run_tac",
        "by_elab",
        "elab",
        "elab_rules",
        "macro",
        "macro_rules",
        "syntax",
        "declare_syntax_cat",
        "notation",
        "notation3",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "binder_predicate",
        "native_decide",
        "simproc",
        "dsimproc",
        "simproc_decl",
        "dsimproc_decl",
        "builtin_simproc",
        "builtin_dsimproc",
        "register_option",
        "register_builtin_option",
        "register_simp_attr",
        "declare_config_elab",
        "add_decl_doc",
        "include_str",
        "implemented_by",
    }
)
# Name components that reach IO, the compiler, or the elaborator from ordinary terms.
FORBIDDEN_NAMES = frozenset(
    {
        "IO",
        "EIO",
        "BaseIO",
        "unsafeBaseIO",
        "unsafeIO",
        "unsafeEIO",
        "unsafeCast",
        "ptrAddrUnsafe",
        "Elab",
        "Meta",
        "MetaM",
        "CoreM",
        "TermElabM",
        "TacticM",
        "CommandElabM",
        "Compiler",
        "Parser",
        "Environment",
        "evalExpr",
        "evalConst",
        "addDecl",
        "ofReduceBool",
        "ofReduceNat",
        "reduceBool",
        "reduceNat",
        "trustCompiler",
        "native",
        "dbgTrace",
        "dbg_trace",
        "dbgTraceIfShared",
        "System",
        "Process",
        "FS",
    }
)
ALLOWED_ATTRIBUTES = frozenset({"simp", "local", "reducible", "irreducible", "instance"})
# Per declaration. Lean's default is 200,000 heartbeats; 0 (unlimited) is never allowed, since it
# could hold a runner until the lean job's 60-minute timeout.
OPTION_CAPS = {
    "maxHeartbeats": 4_000_000,
    "maxRecDepth": 10_000,
    "synthInstance.maxHeartbeats": 400_000,
    "synthInstance.maxSize": 1_000,
}
# Keywords that start a new command: never allowed inside a statement's body.
_COMMAND_KEYWORDS = frozenset(
    {
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "instance",
        "example",
        "structure",
        "class",
        "inductive",
        "namespace",
        "section",
        "end",
        "variable",
        "universe",
        "set_option",
        "mutual",
        "noncomputable",
        "private",
        "protected",
        "import",
    }
)
# Invisible or direction-changing characters (Trojan Source), and C0 controls but \t \n \r.
_BAD_CHARS_RE = re.compile(
    "[\x00-\x08\x0b\x0c\x0e-\x1f\x7f\u200b-\u200f\u2028-\u202e\u2060-\u2069\ufeff]"
)
# An identifier: «quoted» parts or runs of word characters, joined by dots. Lean does not allow
# λ, Π or Σ inside identifiers, so they are separators here (Python counts them as letters).
_IDENT_RE = re.compile(r"(?:«[^»\n]*»|[^\W\d]\w*[!?']*|\w+)(?:\.(?:«[^»\n]*»|\w+[!?']*))*")
_NOT_IDENT = str.maketrans({"λ": " ", "Π": " ", "Σ": " "})
_LONG_NUMERAL_RE = re.compile(
    rf"(?<![\w«])(?:0[xX][0-9a-fA-F_]{{{MAX_DIGITS + 1},}}|[0-9_]{{{MAX_DIGITS + 1},}})"
)
_HASH_CMD_RE = re.compile(r"#[^\s\[(]")
_SET_OPTION_RE = re.compile(r"\bset_option\s+([A-Za-z_][\w.]*)\s+(\S+)")
_ATTR_RE = re.compile(r"@\[([^\[\]]*)\]")
# An `attribute [...]` command at the start of a line, with the rest of its first line and any
# indented continuation lines (the names). It ends at the next line that starts in column 0.
_ATTR_CMD_RE = re.compile(
    r"(?m)^[ \t]*attribute[ \t]*\[([^\[\]\n]*)\]((?:[^\n]*)(?:\n[ \t]+[^\n]*)*)"
)
# What an attribute command may apply. `local` and `in` keep it out of every importing file.
COMMAND_ATTRIBUTES = frozenset({"simp", "reducible", "irreducible", "instance"})
_NAME_RE = re.compile(r"^" + _IDENT_RE.pattern + r"$")


class UnterminatedCommentError(ValueError):
    """A `/-` block comment that never closes."""


def strip_comments(text: str) -> str:
    """Remove Lean `--` and nested `/- -/` comments, leaving string literals intact."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        two = text[i : i + 2]
        if depth:
            if two == "/-":
                depth, i = depth + 1, i + 2
            elif two == "-/":
                depth, i = depth - 1, i + 2
                if depth == 0:
                    out.append(" ")
            else:
                i += 1
            continue
        if two == "/-":
            depth, i = 1, i + 2
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i : j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise UnterminatedCommentError("unterminated block comment")
    return "".join(out)


def _identifiers(code: str) -> list[str]:
    return _IDENT_RE.findall(code.translate(_NOT_IDENT))


def _components(ident: str) -> list[str]:
    return [p.strip("«»") for p in re.findall(r"«[^»]*»|[^.]+", ident)]


def _split_imports(code: str) -> tuple[list[str], str, list[str]]:
    """Leading `import` lines, the rest of the file, and errors for misplaced imports."""
    lines = code.splitlines()
    imports: list[str] = []
    i = 0
    while i < len(lines) and (not lines[i].strip() or lines[i].startswith("import")):
        if lines[i].strip():
            imports.append(lines[i])
        i += 1
    rest = "\n".join(lines[i:])
    errors = [] if not re.search(r"(?m)^\s*import\b", rest) else ["imports must come first"]
    return imports, rest, errors


def _import_errors(imports: list[str], allow_theorems: bool = True) -> list[str]:
    errors: list[str] = []
    for line in imports:
        m = re.fullmatch(r"import\s+(\S+)\s*", line)
        if not m:
            errors.append(f"malformed import line: {line.strip()[:80]}")
            continue
        mod = m.group(1)
        if mod.startswith(f"{ROOT_DIR}."):
            if not (allow_theorems and _THEOREM_IMPORT_RE.match(mod)):
                errors.append(f"import {mod}: only Statement or Attempt modules of {ROOT_DIR}/")
        elif not _MODULE_RE.match(mod) or mod.split(".", 1)[0] not in ALLOWED_IMPORT_ROOTS:
            errors.append(
                f"import {mod} is outside the allowlist ({', '.join(sorted(ALLOWED_IMPORT_ROOTS))})"
            )
    return errors


def _attribute_command_errors(code: str) -> list[str]:
    """`attribute [local A, ...] names` or `attribute [A, ...] names in`: nothing global."""
    errors: list[str] = []
    found = list(_ATTR_CMD_RE.finditer(code))
    if sum(1 for i in _identifiers(code) if i == "attribute") != len(found):
        errors.append("`attribute` must start a line: `attribute [local simp] f` or `... in`")
    for m in found:
        words = m.group(2).split()
        scoped = "in" in words
        names = words[: words.index("in")] if scoped else words
        entries = [e.split() for e in m.group(1).split(",")]
        ok_entries = all(
            (len(e) == 2 and e[0] == "local" and e[1] in COMMAND_ATTRIBUTES)
            or (scoped and len(e) == 1 and e[0] in COMMAND_ATTRIBUTES)
            for e in entries
        )
        ok_names = bool(names) and all(
            _NAME_RE.match(n) and n not in _COMMAND_KEYWORDS and n not in FORBIDDEN_KEYWORDS
            for n in names
        )
        if not (ok_entries and ok_names):
            shown = " ".join(m.group(0).split())[:80]
            errors.append(
                f"{shown!r}: attribute commands must be local (`attribute [local instance] f`) "
                f"or scoped to the next declaration (`attribute [instance] f in`), with only "
                f"{', '.join(sorted(COMMAND_ATTRIBUTES))}"
            )
    return errors


def _body_errors(
    code: str, attribute_commands: bool, max_heartbeats: int = OPTION_CAPS["maxHeartbeats"]
) -> list[str]:
    """Rules for everything after the imports, shared by statements and attempts."""
    errors: list[str] = []
    if attribute_commands:
        errors += _attribute_command_errors(code)
    elif "attribute" in _identifiers(code):
        errors.append("`attribute` is not allowed in statements")
    if '"' in code:
        errors.append("string literals are not allowed")
    if "`" in code:
        errors.append("quotations and name literals (`) are not allowed")
    if m := _HASH_CMD_RE.search(code):
        errors.append(
            f"`{code[m.start() : m.start() + 12].split()[0]}`: commands starting with # are not "
            "allowed (write `# s` with a space for Finset.card)"
        )
    if m := _LONG_NUMERAL_RE.search(code):
        errors.append(f"numeral longer than {MAX_DIGITS} digits: {m.group(0)[:30]}…")
    seen_kw: set[str] = set()
    seen_names: set[str] = set()
    for ident in _identifiers(code):
        if ident in FORBIDDEN_KEYWORDS:
            seen_kw.add(ident)
        for part in _components(ident):
            if part in FORBIDDEN_NAMES:
                seen_names.add(part)
            if part in FORBIDDEN_KEYWORDS and not ident.startswith("«"):
                seen_kw.add(part)
    errors += [f"`{kw}` is not allowed in theorem folders" for kw in sorted(seen_kw)]
    errors += [f"names under `{n}` are not allowed in theorem folders" for n in sorted(seen_names)]
    # Attributes: only @[simp], @[local simp], @[reducible], ...
    if code.count("@[") != len(_ATTR_RE.findall(code)):
        errors.append("malformed attribute: only plain @[simp]-style attributes are allowed")
    for inner in _ATTR_RE.findall(code):
        words = [w for w in re.split(r"[\s,]+", inner.strip()) if w]
        bad = [w for w in words if w not in ALLOWED_ATTRIBUTES]
        if bad or not words:
            errors.append(
                f"attribute @[{inner.strip()}]: only {', '.join(sorted(ALLOWED_ATTRIBUTES))}"
            )
    # Options: named limits only, with caps.
    uses = len(re.findall(r"\bset_option\b", code))
    found = _SET_OPTION_RE.findall(code)
    if uses != len(found):
        errors.append("malformed set_option")
    for name, value in found:
        cap = max_heartbeats if name == "maxHeartbeats" else OPTION_CAPS.get(name)
        if cap is None:
            errors.append(f"set_option {name}: only {', '.join(sorted(OPTION_CAPS))}")
        elif not value.isdigit() or not 0 < int(value) <= cap:
            errors.append(f"set_option {name} {value}: must be between 1 and {cap}")
    return errors


def _common_errors(text: str) -> tuple[str | None, list[str]]:
    if len(text.encode("utf-8")) > MAX_BYTES:
        return None, [f"file is larger than {MAX_BYTES // 1024} KiB"]
    if m := _BAD_CHARS_RE.search(text):
        return None, [f"invisible or control character U+{ord(m.group(0)):04X} is not allowed"]
    try:
        return strip_comments(text), []
    except UnterminatedCommentError as err:
        return None, [str(err)]


def attempt_errors(
    path: Path | str,
    text: str,
    max_heartbeats: int = OPTION_CAPS["maxHeartbeats"],
    wrapped: bool = True,
) -> list[str]:
    """Errors for an Attempt.lean, or [] if it is plain Lean.

    `max_heartbeats`: the statement's cap (a reviewed budgets.toml entry may raise it).
    `wrapped`: the text is a whole Attempt.lean, so everything must stay inside its attempt
    namespace (`namespace_errors`). Only the importer's checks of loose upstream code pass
    False."""
    code, errors = _common_errors(text)
    if code is None:
        return [f"{path}: {e}" for e in errors]
    imports, rest, errors = _split_imports(code)
    errors += _import_errors(imports)
    errors += _body_errors(rest, attribute_commands=True, max_heartbeats=max_heartbeats)
    if wrapped:
        errors += namespace_errors(rest)
    elif _ROOT_PREFIX in _identifiers(rest) or any(
        _ROOT_PREFIX in _components(i) for i in _identifiers(rest)
    ):
        errors.append(_ROOT_ERROR)
    return [f"{path}: {e}" for e in errors]


# Reserved names (Adam, 2026-12-11): an attempt declares names only inside its own namespace,
# so nobody can squat `Imported.*` (written only by the importer, under Support/) or a name a
# future Mathlib adds. The audit's declared-constants check is the elaborated guarantee.
_ROOT_PREFIX = "_root_"
_ROOT_ERROR = "`_root_` is not allowed: declare names inside the attempt's own namespace"
_ATTEMPT_NS_RE = re.compile(rf"^namespace ({ROOT_DIR}\.«[0-9a-f]+»\.Attempt_[0-9a-f]+)$")
_SCOPE_LINE_RE = re.compile(
    r"^\s*(?:(?:noncomputable\s+)?(namespace|section)\b(.*)|(end)\b(.*)|(mutual)\s*)$"
)


def namespace_errors(rest: str) -> list[str]:
    """`rest` (after imports, comments stripped) must be `namespace <attempt ns>` … `end <attempt
    ns>`, with every scope the code opens closed inside it and no `_root_` name."""
    errors: list[str] = []
    if any(_ROOT_PREFIX in _components(i) for i in _identifiers(rest)):
        errors.append(_ROOT_ERROR)
    lines = [ln for ln in rest.splitlines() if ln.strip()]
    m = _ATTEMPT_NS_RE.match(lines[0].strip()) if lines else None
    if m is None or lines[-1].strip() != f"end {m.group(1)}":
        return [*errors, "the file must be one attempt namespace: code stays in its own namespace"]
    depth = 0
    for ln in lines[1:-1]:
        sm = _SCOPE_LINE_RE.match(ln)
        if sm is None:
            continue
        if sm.group(1) or sm.group(5):
            depth += 1
        elif sm.group(3):
            depth -= 1
            if depth < 0:
                errors.append(
                    "an `end` leaves the attempt's namespace: code stays in its own namespace"
                )
                break
    else:
        if depth != 0:
            errors.append("a scope is left open: code stays in its own namespace")
    return errors


def statement_errors(path: Path | str, text: str, h: str) -> list[str]:
    """Errors for a Statement.lean: imports, then only `def statement : Prop := ...`."""
    code, errors = _common_errors(text)
    if code is None:
        return [f"{path}: {e}" for e in errors]
    imports, rest, errors = _split_imports(code)
    errors += _import_errors(imports)
    errors += _body_errors(rest, attribute_commands=False)
    ns = re.escape(f"{ROOT_DIR}.«{h}»")
    m = re.fullmatch(
        rf"namespace {ns} def statement : Prop := (.+) end {ns}", " ".join(rest.split())
    )
    if not m:
        errors.append(
            f"must be imports, then `namespace {ROOT_DIR}.«{h}»`, `def statement : Prop := ...` "
            f"and `end {ROOT_DIR}.«{h}»`, with nothing else"
        )
    else:
        body = m.group(1)
        if re.search(r"\bsorry\b", body):
            errors.append("a statement may not contain sorry")
        cmds = sorted({i for i in _identifiers(body) if i in _COMMAND_KEYWORDS})
        if cmds or "@[" in body:
            errors.append(
                f"the statement body may not start new commands ({', '.join(cmds) or '@['})"
            )
    return [f"{path}: {e}" for e in errors]
