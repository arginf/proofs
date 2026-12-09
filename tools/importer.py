"""Import a licensed Lean proof from elsewhere as arginf statements and external proofs.

Pure parts only (Python 3.11+, stdlib): no I/O, no Lean, no network. Design:
external-imports/design.md in the project files. The pipeline around these functions (fetch,
build upstream in an isolated job, extract with lean/Extract.lean, open a draft PR) is phase 2.

- `parse_request`: the import's inputs, checked strictly (an issue form feeds them).
- `parse_extract`: the extractor's JSON lines, one per constant in the target's closure.
- `module_imports`, `topo_order`: upstream's module graph, read from its import lines.
- `plan`: which lemmas become statements (atomic granularity: every named theorem whose type is
  Mathlib-only, directly or after unfolding upstream definitions, and atomic or composed), and
  how upstream modules are grouped into attempt files ("chunks") without import cycles.
- `port_module`: upstream text to allowlisted attempt code, reporting what needs a person.
- `render_sources`: the sources.toml entries an import appends (origin with upstream's Lean and
  Mathlib, a cited `solved` entry per new statement, an `externals` entry per attempt).

Chunks: every module goes into the attempt of its *owner*, the topologically first statement
module that (transitively) imports it. A chunk then only imports chunks of earlier owners, so
attempt imports are acyclic. Each chunk is carried by the first statement in it; the other
statements in that chunk get one-line attempts that import the carrier.
"""

from __future__ import annotations

import heapq
import json
import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Any

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import layout, safety, sources
except ImportError:  # pragma: no cover
    import layout  # type: ignore[no-redef, import-not-found]
    import safety  # type: ignore[no-redef, import-not-found]
    import sources  # type: ignore[no-redef, import-not-found]

MAX_STATEMENTS_PER_PR = 50
MAX_NAME = 300
# Lean names: dotted components; numeric components appear in private names (`_private.M.0.x`).
_DECL_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'!?]*(?:\.(?:[A-Za-z_][A-Za-z0-9_'!?]*|\d+))*$")
_MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
_KINDS = frozenset({"theorem", "def", "axiom", "inductive", "ctor", "rec", "opaque", "quot"})
_PLACEMENTS = frozenset({"direct", "unfolded", "inside"})
_CLASSES = frozenset({"atomic", "composed", "mixed", "error"})
_IMPORTABLE = frozenset({"direct", "unfolded"})
_STATEMENT_CLASSES = frozenset({"atomic", "composed"})

_REQUIRED = frozenset(
    {"origin", "name", "repository", "commit", "license", "copyright", "by", "lean", "mathlib",
     "target", "statement"}
)  # fmt: skip
_KEYS = _REQUIRED | {"date"}


class ImportPlanError(ValueError):
    """The inputs can't be planned (missing target, a module cycle, a bad cap)."""


@dataclass(frozen=True, slots=True)
class ImportRequest:
    origin: str  # sources.toml origin key
    name: str
    repository: str  # https://github.com/<owner>/<repo>
    commit: str  # 40 hex
    license: str  # in sources.IMPORTABLE_LICENSES
    copyright: str
    by: tuple[str, ...]
    lean: str  # upstream's toolchain, leanprover/lean4:vX.Y.Z[-rcN]
    mathlib: str  # upstream's Mathlib commit, 40 hex
    target: str  # the declaration that proves the statement
    statement: str  # the existing statement hash it proves
    date: str | None = None


def _bad_key(key: str, raw: Mapping[str, Any]) -> str | None:
    v = raw[key]
    if key == "origin":
        return None if isinstance(v, str) and sources._ORIGIN_KEY_RE.match(v) else "bad key"
    if key in {"name", "copyright"}:
        return sources._text_error(v)
    if key == "repository":
        ok = isinstance(v, str) and bool(sources._REPO_URL_RE.match(v)) and ".." not in v
        return None if ok else "must be https://github.com/<owner>/<repo>"
    if key in {"commit", "mathlib"}:
        return None if isinstance(v, str) and sources._COMMIT_RE.match(v) else "must be 40 hex"
    if key == "license":
        return None if v in sources.IMPORTABLE_LICENSES else "does not allow importing"
    if key == "by":
        errs = sources._names_errors(key, v)
        return "; ".join(errs) if errs else None
    if key == "date":
        return sources._date_error(v)
    if key == "lean":
        return None if isinstance(v, str) and sources.LEAN_RE.match(v) else "must be a Lean release"
    if key == "target":
        ok = isinstance(v, str) and len(v) <= MAX_NAME and bool(_DECL_RE.match(v))
        return None if ok else "must be a declaration name"
    if key == "statement":
        return None if isinstance(v, str) and layout.HASH_RE.match(v) else "not a hash"
    return "unknown key"  # pragma: no cover


def parse_request(raw: Mapping[str, Any]) -> tuple[ImportRequest | None, list[str]]:
    errors = [f"import request: unknown key {k!r}" for k in raw if k not in _KEYS]
    errors += [f"import request: missing key {k!r}" for k in sorted(_REQUIRED - raw.keys())]
    if errors:
        return None, errors
    for key in sorted(raw):
        if err := _bad_key(key, raw):
            errors.append(f"import request: {key} {err}")
    if errors:
        return None, errors
    return (
        ImportRequest(
            origin=raw["origin"],
            name=raw["name"],
            repository=raw["repository"],
            commit=raw["commit"],
            license=raw["license"],
            copyright=raw["copyright"],
            by=tuple(raw["by"]),
            lean=raw["lean"],
            mathlib=raw["mathlib"],
            target=raw["target"],
            statement=raw["statement"],
            date=raw.get("date"),
        ),
        [],
    )


@dataclass(frozen=True, slots=True)
class Decl:
    """One constant from the extractor (lean/Extract.lean)."""

    name: str
    kind: str
    module: str
    internal: bool
    users: int
    cross_module_users: int
    type_size: int
    placement: str | None  # direct | unfolded | inside (theorems only)
    cls: str | None  # atomic | composed | mixed | error (statement candidates only)


def _count(v: object) -> int:
    if isinstance(v, bool) or not isinstance(v, int) or v < 0:
        raise ValueError("not a count")
    return v


def _decl(r: object) -> Decl:
    if not isinstance(r, dict):
        raise ValueError("not an object")
    name, module, kind = r.get("name"), r.get("module"), r.get("kind")
    if not isinstance(name, str) or len(name) > MAX_NAME or not _DECL_RE.match(name):
        raise ValueError("bad name")
    if not isinstance(module, str) or not _MODULE_RE.match(module):
        raise ValueError("bad module")
    if kind not in _KINDS:
        raise ValueError("bad kind")
    placement, cls = r.get("as"), r.get("class")
    if placement is not None and placement not in _PLACEMENTS:
        raise ValueError("bad placement")
    if cls is not None and cls not in _CLASSES:
        raise ValueError("bad class")
    if not isinstance(r.get("internal"), bool):
        raise ValueError("bad internal")
    return Decl(
        name=name,
        kind=str(kind),
        module=module,
        internal=bool(r["internal"]),
        users=_count(r.get("users")),
        cross_module_users=_count(r.get("crossModuleUsers")),
        type_size=_count(r.get("typeSize")),
        placement=placement,
        cls=cls,
    )


def parse_extract(text: str) -> tuple[list[Decl], list[str]]:
    """Valid rows, and an error per malformed line (reported by number, never echoed)."""
    decls: list[Decl] = []
    errors: list[str] = []
    for n, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        try:
            decls.append(_decl(json.loads(line)))
        except (ValueError, TypeError) as err:
            errors.append(f"extract line {n}: {err}")
    return decls, errors


_IMPORT_LINE_RE = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)")


def module_imports(text: str, library: set[str]) -> list[str]:
    """Upstream modules this file imports (Mathlib and core are dropped), in file order."""
    out: list[str] = []
    for line in text.splitlines():
        m = _IMPORT_LINE_RE.match(line)
        if m and m.group(1) in library and m.group(1) not in out:
            out.append(m.group(1))
    return out


def topo_order(graph: Mapping[str, Sequence[str]]) -> list[str]:
    """Every module after the modules it imports; ties broken by name."""
    deps = {m: {d for d in ds if d in graph} for m, ds in graph.items()}
    users: dict[str, list[str]] = {m: [] for m in graph}
    for m, ds in deps.items():
        for d in ds:
            users[d].append(m)
    waiting = {m: len(ds) for m, ds in deps.items()}
    ready = [m for m, n in waiting.items() if n == 0]
    heapq.heapify(ready)
    order: list[str] = []
    while ready:
        m = heapq.heappop(ready)
        order.append(m)
        for u in users[m]:
            waiting[u] -= 1
            if waiting[u] == 0:
                heapq.heappush(ready, u)
    if len(order) != len(graph):
        raise ImportPlanError("upstream modules import each other in a cycle")
    return order


@dataclass(frozen=True, slots=True)
class Chunk:
    """Upstream modules ported into one attempt file, in dependency order."""

    owner: str
    modules: tuple[str, ...]
    imports: tuple[str, ...]  # owners of the chunks this one imports


@dataclass(frozen=True, slots=True)
class PlannedStatement:
    decl: str
    module: str
    chunk: str  # owner of the chunk holding the lemma's code
    hash: str | None  # an existing statement (the target); None: created by the import
    carries_chunk: str | None  # the chunk this statement's attempt holds, if it is the carrier


@dataclass(frozen=True, slots=True)
class Plan:
    statements: tuple[PlannedStatement, ...]
    chunks: tuple[Chunk, ...]
    skipped: tuple[str, ...]  # named theorems that stay inside attempts
    batches: tuple[tuple[PlannedStatement, ...], ...]  # one PR each, in merge order


def _closure(graph: Mapping[str, Sequence[str]], m: str) -> set[str]:
    seen: set[str] = set()
    todo = [m]
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        todo.extend(d for d in graph.get(x, ()) if d in graph)
    return seen


def plan(
    req: ImportRequest,
    decls: Sequence[Decl],
    graph: Mapping[str, Sequence[str]],
    max_statements: int = MAX_STATEMENTS_PER_PR,
) -> Plan:
    if max_statements < 1:
        raise ImportPlanError("max_statements must be at least 1")
    named = {d.name: d for d in decls}
    target = named.get(req.target)
    if target is None or target.kind != "theorem":
        raise ImportPlanError("the target theorem is not in the extract")
    chosen = [
        d
        for d in decls
        if d.name == req.target
        or (
            d.kind == "theorem"
            and not d.internal
            and d.placement in _IMPORTABLE
            and d.cls in _STATEMENT_CLASSES
        )
    ]
    for d in chosen:
        if d.module not in graph:
            raise ImportPlanError("a statement's module is not in the module graph")
    chosen_names = {d.name for d in chosen}
    skipped = tuple(
        d.name
        for d in decls
        if d.kind == "theorem" and not d.internal and d.name not in chosen_names
    )
    order = topo_order(graph)
    index = {m: i for i, m in enumerate(order)}
    stmt_modules = sorted({d.module for d in chosen}, key=index.__getitem__)
    owner: dict[str, str] = {}
    for s in stmt_modules:  # topological order: the first owner to reach a module keeps it
        for m in _closure(graph, s):
            owner.setdefault(m, s)
    chunks: list[Chunk] = []
    for s in stmt_modules:
        mods = tuple(sorted((m for m, o in owner.items() if o == s), key=index.__getitem__))
        deps = {owner[d] for m in mods for d in graph[m] if d in owner} - {s}
        if any(index[d] >= index[s] for d in deps):
            raise ImportPlanError("chunk imports would form a cycle")  # pragma: no cover
        chunks.append(Chunk(s, mods, tuple(sorted(deps, key=index.__getitem__))))
    ordered = sorted(chosen, key=lambda d: (index[owner[d.module]], index[d.module], d.name))
    carried: set[str] = set()
    statements: list[PlannedStatement] = []
    for d in ordered:
        c = owner[d.module]
        carries = c if c not in carried else None
        carried.add(c)
        h = req.statement if d.name == req.target else None
        statements.append(PlannedStatement(d.name, d.module, c, h, carries))
    batches = tuple(
        tuple(statements[i : i + max_statements]) for i in range(0, len(statements), max_statements)
    )
    return Plan(tuple(statements), tuple(chunks), skipped, batches)


# Porting text -----------------------------------------------------------------------------------

_SKIP_LINE_RE = re.compile(
    r"^\s*(?:module\s*$|(?:public\s+|private\s+)?(?:meta\s+)?import\s|#[A-Za-z])"
)
_OPTION_RE = re.compile(r"\bset_option\s+([A-Za-z_][\w.]*)\s+(\S+)(\s+in\b)?\s*")
_NAMESPACE_RE = re.compile(r"^\s*namespace\s+(\S+)\s*$")
_SECTION_RE = re.compile(r"^\s*(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$")
_END_RE = re.compile(r"^\s*end(?:\s+(\S+))?\s*$")
_PRIVATE_RE = re.compile(
    r"^\s*private\s+(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance|structure)\s+"
    r"([^\s:({\[]+)"
)
_ATTRIBUTE_CMD_RE = re.compile(r"^\s*attribute\b")


CHANGES = (
    "Ported by the arginf importer: comments, docstrings and # commands removed; "
    "@[expose] dropped and public sections made plain sections; set_option kept only within "
    "arginf's caps; upstream modules grouped into attempt files that import each other."
)


@dataclass(frozen=True, slots=True)
class Placed:
    """A planned statement once its folders exist: the hashes the sources entries point at."""

    decl: str
    module: str
    statement: str  # statement hash (the target's existing one, or the new one)
    attempt: str  # the sealed attempt holding (or importing) its proof
    line: int | None = None  # where upstream declares it, if the extractor knows
    title: str | None = None  # defaults to the declaration name


def _toml(v: str) -> str:
    """A TOML basic string. JSON's escapes are a subset of TOML's, so this can't break out."""
    return json.dumps(v, ensure_ascii=False)


def _toml_list(vs: Sequence[str]) -> str:
    return "[" + ", ".join(map(_toml, vs)) + "]"


def _file(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def _permalink(req: ImportRequest, p: Placed) -> str:
    anchor = f"#L{p.line}" if p.line is not None else ""
    return f"{req.repository}/blob/{req.commit}/{_file(p.module)}{anchor}"


def solved_note(req: ImportRequest, decl: str) -> str:
    """Says where the proof lives and what it builds on, even when the port is a checkpoint."""
    lean = req.lean.removeprefix("leanprover/lean4:")
    tail = f"as {decl}, which builds there on Lean {lean} with Mathlib {req.mathlib[:12]}."
    note = f"Proved in {req.name} {tail}"
    return note if len(note) <= sources.MAX_NOTE else f"Proved upstream {tail}"


def render_sources(
    req: ImportRequest, placed: Sequence[Placed], existing: sources.Sources
) -> tuple[str, list[str]]:
    """sources.toml text to append for an import, and what a person must do by hand.

    Adds the origin (with upstream's Lean and Mathlib), a cited `solved` entry for every new
    statement, and an `externals` entry for every attempt. Never rewrites an existing entry.
    """
    out: list[str] = []
    issues: list[str] = []
    o = existing.origins.get(req.origin)
    if o is None:
        out.append(
            f"\n[origins.{req.origin}]\n"
            f"name = {_toml(req.name)}\n"
            f"url = {_toml(req.repository)}\n"
            f"commit = {_toml(req.commit)}\n"
            f"license = {_toml(req.license)}\n"
            f"changes = {_toml(CHANGES)}\n"
            f"lean = {_toml(req.lean)}\n"
            f"mathlib = {_toml(req.mathlib)}\n"
        )
    elif (o.url, o.commit, o.license, o.lean, o.mathlib) != (
        req.repository, req.commit, req.license, req.lean, req.mathlib
    ):  # fmt: skip
        issues.append(
            f"origin {req.origin} already exists with another repository, commit, licence or "
            "versions: pick a new origin key"
        )
    by = _toml_list(req.by)
    date = f"date = {_toml(req.date)}\n" if req.date is not None else ""
    for p in placed:
        if not (layout.HASH_RE.match(p.statement) and layout.HASH_RE.match(p.attempt)):
            raise ImportPlanError("a placed statement has a malformed statement or attempt hash")
        if p.line is not None and p.line < 1:
            raise ImportPlanError("a placed statement has a non-positive line")
        link = _permalink(req, p)
        c = existing.citations.get(p.statement)
        if c is None:
            line = f"line = {p.line}\n" if p.line is not None else ""
            solved = (
                f"solved = {{ note = {_toml(solved_note(req, p.decl))}, by = {by}, "
                + (f"date = {_toml(req.date)}, " if req.date is not None else "")
                + f"references = {_toml_list([link])} }}\n"
            )
            out.append(
                f'\n[statements."{p.statement}"]\n'
                f"title = {_toml(p.title or p.decl)}\n"
                f"origin = {_toml(req.origin)}\n"
                f"decl = {_toml(p.decl)}\n"
                f"file = {_toml(_file(p.module))}\n"
                f"{line}"
                f"copyright = {_toml(req.copyright)}\n"
                f"references = {_toml_list([link])}\n"
                f"{solved}"
            )
        elif c.solved is None:
            issues.append(
                f"statement {p.statement} has an entry without solved: add a solved note "
                f"naming {p.decl} and Lean {req.lean} with Mathlib {req.mathlib}"
            )
        if p.attempt in existing.externals:
            issues.append(f"attempt {p.attempt} is already an external proof")
            continue
        out.append(
            f'\n[externals."{p.attempt}"]\n'
            f"statement = {_toml(p.statement)}\n"
            f"by = {by}\n"
            f"{date}"
            f"license = {_toml(req.license)}\n"
            f"copyright = {_toml(req.copyright)}\n"
            f"references = {_toml_list([link])}\n"
            f"changes = {_toml(CHANGES)}\n"
        )
    return "".join(out), issues


@dataclass(frozen=True, slots=True)
class Ported:
    code: str
    issues: tuple[str, ...]  # what a person must fix, by module and ported line
    privates: tuple[str, ...]  # private names, to check for collisions within a chunk


def _keep_option(name: str, value: str) -> bool:
    cap = safety.OPTION_CAPS.get(name)
    return cap is not None and value.isdigit() and 0 < int(value) <= cap


def _port_line(line: str) -> str:
    line = line.replace("@[expose]", "").replace("public section", "section")

    def option(m: re.Match[str]) -> str:
        return m.group(0) if _keep_option(m.group(1), m.group(2)) else ""

    return _OPTION_RE.sub(option, line).rstrip()


def _issues(module: str, lines: list[str]) -> list[str]:
    out: list[str] = []
    for n, line in enumerate(lines, 1):
        where = f"{module}: ported line {n}"
        if _ATTRIBUTE_CMD_RE.match(line):
            out.append(f"{where}: `attribute` is not allowed; rewrite it by hand")
        for attrs in safety._ATTR_RE.findall(line):
            for a in (x.strip() for x in attrs.split(",")):
                if a and a.split()[0] not in safety.ALLOWED_ATTRIBUTES:
                    out.append(f"{where}: attribute {a.split()[0]!r} is not allowed")
        if '"' in line:
            out.append(f"{where}: string literal")
        if "`" in line:
            out.append(f"{where}: quotation or name literal")
    return out


def port_module(module: str, text: str) -> Ported:
    """Upstream module text as attempt code: no comments, imports, module-system markers or
    `#` commands; options only within our caps; every scope it opens closed at the end."""
    code = safety.strip_comments(text)
    lines = [_port_line(ln) for ln in code.splitlines() if not _SKIP_LINE_RE.match(ln)]
    stack: list[str | None] = []  # namespace names, None for an anonymous section
    for ln in lines:
        if m := _NAMESPACE_RE.match(ln):
            stack.append(m.group(1))
        elif m := _SECTION_RE.match(ln):
            stack.append(m.group(1))
        elif (m := _END_RE.match(ln)) and stack:
            stack.pop()
    closers = [f"end {name}" if name else "end" for name in reversed(stack)]
    body = re.sub(r"\n{3,}", "\n\n", "\n".join(lines)).strip()
    out = "\n".join(["section", "", body, "", *closers, "end"]) + "\n"
    privates = tuple(m.group(1) for ln in lines if (m := _PRIVATE_RE.match(ln)))
    issues = _issues(module, out.splitlines())
    # Anything else the allowlist refuses (for example a declaration whose name has a forbidden
    # component, such as `Foo.native`): reported by the allowlist's own wording.
    for e in safety.attempt_errors(module, "import Mathlib\n\n" + out):
        if not any(k in e for k in _REPORTED_BY_LINE):
            issues.append(e)
    return Ported(out, tuple(issues), privates)


_REPORTED_BY_LINE = ("attribute", "string literal", "quotation")
