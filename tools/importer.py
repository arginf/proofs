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

import dataclasses
import heapq
import json
import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import arginf, layout, repairs, safety, sources, titles
    from tools.guard import IMPORT_BOT, IMPORT_BRANCH
except ImportError:  # pragma: no cover
    import arginf  # type: ignore[no-redef, import-not-found]
    import layout  # type: ignore[no-redef, import-not-found]
    import repairs  # type: ignore[no-redef, import-not-found]
    import safety  # type: ignore[no-redef, import-not-found]
    import sources  # type: ignore[no-redef, import-not-found]
    import titles  # type: ignore[no-redef, import-not-found]
    from guard import IMPORT_BOT, IMPORT_BRANCH  # type: ignore[no-redef, import-not-found]

MAX_STATEMENTS_PER_PR = 50
# Section-wide budgets for ported code (10x Lean's defaults, within safety.OPTION_CAPS).
# Upstream compiled with its own narrow imports; here a carrier sees everything its statement
# and Mathlib bring in, so instance and simp searches have more to try. Batch 1 of the Lin
# import timed out at the defaults in two carriers.
IMPORT_HEARTBEATS = {"maxHeartbeats": 2_000_000, "synthInstance.maxHeartbeats": 200_000}
MAX_NAME = 300
MAX_STATEMENT = 20_000  # characters of pretty-printed statement text from the extractor
MAX_DEPS = 5_000  # upstream constants one declaration may use (Extract.lean's `deps`)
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
     "target", "module", "statement"}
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
    module: str  # upstream's root module: building it builds the target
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
    if key == "module":
        ok = isinstance(v, str) and len(v) <= MAX_NAME and bool(_MODULE_RE.match(v))
        return None if ok else "must be a module name"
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
            module=raw["module"],
            statement=raw["statement"],
            date=raw.get("date"),
        ),
        [],
    )


# The import issue form's headings (.github/ISSUE_TEMPLATE/import.yml) and the keys they fill.
FORM_FIELDS = {
    "Origin key": "origin",
    "Name": "name",
    "Repository": "repository",
    "Commit": "commit",
    "Licence (SPDX)": "license",
    "Copyright line": "copyright",
    "Authors (one per line, as the source names them)": "by",
    "Date of the proof": "date",
    "Lean toolchain": "lean",
    "Mathlib commit": "mathlib",
    "Root module": "module",
    "Target declaration": "target",
    "Statement hash": "statement",
}
_NO_RESPONSE = "_No response_"
MAX_FORM = 20_000


def parse_issue_form(body: str) -> dict[str, Any]:
    """An issue-form body as raw request fields; `parse_request` still checks every value.

    Only the form's own headings, each once, with nothing before the first one; a `---` line
    ends the form (tools that file issues may append a footer after one)."""
    if len(body) > MAX_FORM:
        raise ImportPlanError("the issue body is too long")
    raw: dict[str, Any] = {}
    key: str | None = None
    lines: list[str] = []

    def flush() -> None:
        if key is None:
            return
        value = "\n".join(lines).strip()
        if value and value != _NO_RESPONSE:
            parts = [v.strip() for v in value.splitlines() if v.strip()]
            raw[key] = parts if key == "by" else value
        lines.clear()

    for line in body.replace("\r\n", "\n").split("\n"):
        if line.strip() == "---":  # a footer some tools append after a rule ends the form
            break
        if line.startswith("### "):
            flush()
            k = FORM_FIELDS.get(line[4:].strip())
            if k is None:
                raise ImportPlanError("the issue body has a heading the form doesn't")
            if k in raw or k == key:
                raise ImportPlanError("the issue body repeats a heading")
            key = k
        elif key is None:
            if line.strip():
                raise ImportPlanError("the issue body has text before the first heading")
        else:
            lines.append(line)
    flush()
    return raw


def module_files(up: Path, modules: Sequence[str]) -> tuple[dict[str, Path], list[str]]:
    """Each upstream module's source file: at the repository root or one folder down (`src/`).

    Exactly one candidate must exist, as a regular file inside `up` (no links)."""
    roots = [up] + sorted(d for d in up.iterdir() if d.is_dir() and not d.is_symlink()
                          and not d.name.startswith("."))  # fmt: skip
    files: dict[str, Path] = {}
    errors: list[str] = []
    for m in modules:
        if not _MODULE_RE.match(m):
            errors.append("a module name is malformed")
            continue
        rel = Path(*m.split(".")).with_suffix(".lean")
        found = [r / rel for r in roots if (r / rel).is_file() or (r / rel).is_symlink()]
        if len(found) != 1:
            errors.append(f"module {m}: {len(found)} source files found, need exactly one")
            continue
        f = found[0]
        steps = [up.joinpath(*f.relative_to(up).parts[: i + 1]) for i in range(len(rel.parts) + 1)]
        if any(x.is_symlink() for x in steps if x != up):
            errors.append(f"module {m}: its source file is a link")
            continue
        files[m] = f
    return files, errors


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
    statement: str | None = None  # the type as Mathlib-only text, if the extractor printed it
    line: int | None = None  # where upstream declares it
    deps: tuple[str, ...] = ()  # upstream constants its type and value use, first-seen order
    range: tuple[int, int] | None = None  # 1-based inclusive lines of its declaring command


def _count(v: object) -> int:
    if isinstance(v, bool) or not isinstance(v, int) or v < 0:
        raise ValueError("not a count")
    return v


def _deps(v: object) -> tuple[str, ...]:
    if v is None:
        return ()
    if not isinstance(v, list) or len(v) > MAX_DEPS:
        raise ValueError("bad deps")
    for d in v:
        if not isinstance(d, str) or len(d) > MAX_NAME or not _DECL_RE.match(d):
            raise ValueError("bad dep")
    return tuple(dict.fromkeys(v))


def _range(v: object) -> tuple[int, int] | None:
    if v is None:
        return None
    if not isinstance(v, list) or len(v) != 2:
        raise ValueError("bad range")
    first, last = _count(v[0]), _count(v[1])
    if first < 1 or last < first:
        raise ValueError("bad range")
    return first, last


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
    text, line = r.get("statement"), r.get("line")
    if text is not None and (not isinstance(text, str) or len(text) > MAX_STATEMENT):
        raise ValueError("bad statement text")
    if line is not None and (_count(line) < 1):
        raise ValueError("bad line")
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
        statement=text,
        line=line,
        deps=_deps(r.get("deps")),
        range=_range(r.get("range")),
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


def base_imports(text: str, library: set[str]) -> list[str]:
    """Imports outside the upstream library (Mathlib, core, ...), in file order."""
    out: list[str] = []
    for line in text.splitlines():
        m = _IMPORT_LINE_RE.match(line)
        if m and m.group(1) not in library and m.group(1) not in out:
            out.append(m.group(1))
    return out


def statement_imports(
    graph: Mapping[str, Sequence[str]], base: Mapping[str, Sequence[str]]
) -> dict[str, tuple[str, ...]]:
    """What a statement from each module imports: the base imports of the module and of every
    upstream module it imports, transitively, so the statement and its proof see what upstream
    saw rather than all of Mathlib. (This was meant for an upstream `simp` that timed out in
    batch 1 of the Lin import, but that one times out with upstream's exact imports too: it is
    Mathlib drift, fixed by a patch in repairs.toml.) A root a statement may not import widens
    it to `Mathlib`; nothing at all is `Init`."""
    out: dict[str, tuple[str, ...]] = {}
    for m in graph:
        seen, todo, imps = {m}, [m], set[str]()
        while todo:
            x = todo.pop()
            imps.update(base.get(x, ()))
            for d in graph.get(x, ()):
                if d in graph and d not in seen:
                    seen.add(d)
                    todo.append(d)
        if "Mathlib" in imps or any(
            i.split(".", 1)[0] not in safety.ALLOWED_IMPORT_ROOTS for i in imps
        ):
            out[m] = ("Mathlib",)
        else:
            out[m] = tuple(sorted(imps)) or ("Init",)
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


def statement_ok(text: str | None) -> bool:
    """Whether extracted text makes a Statement.lean our rules accept (else it stays inside)."""
    if text is None or "\n" in text.strip():
        return False
    try:
        h, file = arginf.statement_file(text)
    except arginf.ToolError:
        return False
    return not safety.statement_errors("Statement.lean", file, h)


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
            and statement_ok(d.statement)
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

# The module-system header `module` starts in column 0; an indented `module` is Mathlib's tactic
# (batch 1 of the Lin import lost every `module` tactic line to an unanchored match).
_SKIP_LINE_RE = re.compile(
    r"^(?:module\s*$|\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s|\s*#[A-Za-z])"
)
_OPTION_RE = re.compile(r"\bset_option\s+([A-Za-z_][\w.]*)\s+(\S+)(\s+in\b)?\s*")
_NAMESPACE_RE = re.compile(r"^\s*namespace\s+(\S+)\s*$")
_SECTION_RE = re.compile(r"^\s*(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$")
_END_RE = re.compile(r"^\s*end(?:\s+(\S+))?\s*$")
_PRIVATE_RE = re.compile(
    r"^\s*private\s+(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance|structure)\s+"
    r"([^\s:({\[]+)"
)
_ATTRIBUTE_CMD_RE = re.compile(r"^(\s*attribute\s*\[)([^\[\]]*)(\].*)$")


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
    repairs: tuple[str, ...] = ()  # reasons of reviewed patches in the code this attempt holds


def with_titles(placed: Sequence[Placed], texts: Mapping[str, str]) -> tuple[Placed, ...]:
    """Give each placed statement the stylized title upstream's docstring gives it, if any
    (`titles.stylized_title`); the rest keep the declaration name. `texts` is upstream's raw
    module text, which `Placed.line` points into."""
    out: list[Placed] = []
    for p in placed:
        text = texts.get(p.module)
        title = None if text is None or p.line is None else titles.stylized_title(text, p.line)
        out.append(dataclasses.replace(p, title=title) if title is not None else p)
    return tuple(out)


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


def changes_note(repaired: Sequence[str]) -> str:
    """An attempt's `changes`: what porting changes, plus any reviewed repairs (licences such as
    Apache-2.0 section 4(b) require stating modifications)."""
    if not repaired:
        return CHANGES
    head = f"{CHANGES} Repaired for arginf's Lean and Mathlib (repairs.toml): "
    note = head + "; ".join(repaired) + "."
    if len(note) <= sources.MAX_CHANGES:
        return note
    return head + f"{len(repaired)} reviewed patches."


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
            f"changes = {_toml(changes_note(p.repairs))}\n"
        )
    return "".join(out), issues


@dataclass(frozen=True, slots=True)
class Carrier:
    """An attempt this batch writes that holds upstream code (the repair search's input)."""

    statement: str
    attempt: str
    modules: tuple[str, ...]  # upstream modules ported into it, in file order

    def record(self) -> dict[str, Any]:
        return {
            "statement": self.statement,
            "attempt": self.attempt,
            "path": layout.attempt_path(self.statement, self.attempt),
            "module": layout.attempt_module(self.statement, self.attempt),
            "modules": list(self.modules),
        }


@dataclass(frozen=True, slots=True)
class Built:
    placed: tuple[Placed, ...]  # this batch's statements, in order
    issues: tuple[str, ...]  # what a person must fix before the draft PR can merge
    rewrites: tuple[str, ...] = ()  # what the porter changed; the PR's Lean build checks them
    repairs: tuple[str, ...] = ()  # reviewed patches applied, as "<module>: <reason>"
    carriers: tuple[Carrier, ...] = ()  # this batch's attempts that hold upstream code


@dataclass(frozen=True, slots=True)
class _Files:
    planned: PlannedStatement
    hash: str
    statement: str | None  # Statement.lean text for a new statement
    attempt: str
    code: str


def _layout_files(
    plan: Plan,
    named: Mapping[str, Decl],
    ported: Mapping[str, Ported],
    imports_of: Mapping[str, tuple[str, ...]] | None = None,
    renames: Mapping[str, str] | None = None,
) -> list[_Files]:
    """Every statement's files, computed in plan order (carriers before what imports them)."""
    chunks = {c.owner: c for c in plan.chunks}
    carrier: dict[str, tuple[str, str]] = {}
    out: list[_Files] = []
    for s in plan.statements:
        if s.hash is not None:
            h, stext = s.hash, None
        else:
            text = named[s.decl].statement
            if text is None:  # pragma: no cover - plan() only chooses decls with text
                raise ImportPlanError("a planned statement has no statement text")
            mods = (
                chunks[s.carries_chunk].modules
                if s.carries_chunk is not None
                else (named[s.decl].module,)
            )
            h, stext = arginf.statement_file(text, _union_imports(mods, imports_of))
        decl = rename_name(s.decl, renames or {})  # the name as the ported code declares it
        proof = f"theorem proof : {layout.statement_namespace(h)}.statement := @{decl}"
        if s.carries_chunk is not None:
            c = chunks[s.carries_chunk]
            deps = [carrier[o] for o in c.imports]
            missing = [m for m in c.modules if m not in ported]
            if missing:
                raise ImportPlanError("a chunk module has no ported text")
            # Upstream code keeps its own names: it steps out of the attempt's namespace, so its
            # namespace-relative references resolve across chunks exactly as they did upstream.
            # The name after `end`/`namespace` is a placeholder: attempt_text writes the real one.
            ns = layout.attempt_namespace(h, "0")
            body = "\n\n".join(ported[m].code.strip() for m in c.modules)
            parts = [f"end {ns}", body, f"namespace {ns}", proof]
        else:
            deps = [carrier[s.chunk]]
            parts = [proof]
        imports = [f"import {layout.attempt_module(*x)}" for x in deps]
        code = "\n".join(imports + ["", "\n\n".join(parts)]).strip()
        a = arginf.attempt_hash(code, None)
        if s.carries_chunk is not None:
            carrier[s.carries_chunk] = (h, a)
        out.append(_Files(s, h, stext, a, code))
    return out


def _union_imports(
    modules: Sequence[str], imports_of: Mapping[str, tuple[str, ...]] | None
) -> tuple[str, ...]:
    if imports_of is None:
        return ("Mathlib",)
    imps = {i for m in modules for i in imports_of.get(m, ("Mathlib",))}
    if "Mathlib" in imps:
        return ("Mathlib",)
    return tuple(sorted(imps - {"Init"})) or ("Init",)


def _chunk_issues(chunk: Chunk, ported: Mapping[str, Ported]) -> list[str]:
    issues = [i for m in chunk.modules for i in ported[m].issues]
    seen: dict[str, str] = {}
    for m in chunk.modules:
        for name in ported[m].privates:
            if name in seen:
                issues.append(
                    f"private name {name} is declared in both {seen[name]} and {m}, which share "
                    f"the attempt file of {chunk.owner}: rename one"
                )
            seen.setdefault(name, m)
    return issues


def materialize(
    root: Path,
    req: ImportRequest,
    plan: Plan,
    decls: Sequence[Decl],
    ported: Mapping[str, Ported],
    batch: int,
    imports_of: Mapping[str, tuple[str, ...]] | None = None,
    renames: Mapping[str, str] | None = None,
) -> Built:
    """Write batch `batch`'s statement and attempt folders under `root`.

    Deterministic: every batch recomputes the same hashes, and earlier batches must already be
    merged (their attempts are imported). Existing statements are reused, never rewritten."""
    if not 0 <= batch < len(plan.batches):
        raise ImportPlanError("no such batch")
    del req  # the request's fields live in sources.toml (render_sources), not in Lean files
    named = {d.name: d for d in decls}
    files = _layout_files(plan, named, ported, imports_of, renames or {})
    first = sum(len(b) for b in plan.batches[:batch])
    mine = files[first : first + len(plan.batches[batch])]
    for f in files[:first]:
        if not (layout.attempt_dir(root, f.hash, f.attempt) / "Attempt.lean").is_file():
            raise ImportPlanError(f"batch {batch} needs the earlier batches merged first")
    chunks = {c.owner: c for c in plan.chunks}
    issues: list[str] = []
    rewrites: list[str] = []
    fixes: list[str] = []
    carriers: list[Carrier] = []
    placed: list[Placed] = []
    for f in mine:
        sdir = layout.statement_dir(root, f.hash)
        if f.statement is not None and not sdir.exists():
            sdir.mkdir(parents=True)
            (sdir / "Statement.lean").write_text(f.statement, encoding="utf-8")
        adir = layout.attempt_dir(root, f.hash, f.attempt)
        if not adir.exists():
            adir.mkdir(parents=True)
            text = arginf.attempt_text(f.hash, f.attempt, f.code)
            (adir / "Attempt.lean").write_text(text, encoding="utf-8")
            (adir / "attempt.toml").write_text('parent = ""\n', encoding="utf-8")
        if f.planned.carries_chunk is not None:
            issues += _chunk_issues(chunks[f.planned.carries_chunk], ported)
            rewrites += [
                r for m in chunks[f.planned.carries_chunk].modules for r in ported[m].rewrites
            ]
        repaired: list[str] = []
        if f.planned.carries_chunk is not None:
            carriers.append(Carrier(f.hash, f.attempt, chunks[f.planned.carries_chunk].modules))
            for m in chunks[f.planned.carries_chunk].modules:
                repaired += ported[m].repairs
                fixes += [f"{m}: {r}" for r in ported[m].repairs]
        d = named[f.planned.decl]
        placed.append(
            Placed(d.name, d.module, f.hash, f.attempt, line=d.line, repairs=tuple(repaired))
        )
    return Built(tuple(placed), tuple(issues), tuple(rewrites), tuple(fixes), tuple(carriers))


@dataclass(frozen=True, slots=True)
class Ported:
    code: str
    issues: tuple[str, ...]  # what a person must fix, by module and ported line
    privates: tuple[str, ...]  # private names, to check for collisions within a chunk
    rewrites: tuple[str, ...] = ()  # safe changes the porter made, by module and ported line
    repairs: tuple[str, ...] = ()  # reasons of the reviewed patches applied before porting


def _keep_option(name: str, value: str) -> bool:
    cap = safety.OPTION_CAPS.get(name)
    return cap is not None and value.isdigit() and 0 < int(value) <= cap


# Options that only change linting or implicit-argument style: dropping them can't break a proof
# that compiled upstream.
_HARMLESS_OPTIONS = frozenset({"autoImplicit", "relaxedAutoImplicit"})


def _port_line(line: str) -> str:
    line = line.replace("@[expose]", "").replace("public section", "section")

    def option(m: re.Match[str]) -> str:
        return m.group(0) if _keep_option(m.group(1), m.group(2)) else ""

    return _OPTION_RE.sub(option, line).rstrip()


def _rewrite_attributes(line: str) -> str:
    """`@[instance_reducible]` (not on our list) becomes the stronger `@[reducible]`."""
    return safety._ATTR_RE.sub(
        lambda m: "@["
        + ", ".join("reducible" if a.strip() == "instance_reducible" else a.strip()
                    for a in m.group(1).split(","))
        + "]",
        line,
    )  # fmt: skip


def _instance_name(name: str, used: set[str]) -> str:
    base = "instImport_" + "_".join(p for p in re.split(r"[^\w']+", name) if p)
    out, n = base, 1
    while out in used:
        n += 1
        out = f"{base}_{n}"
    used.add(out)
    return out


def _rewrite_attribute_command(first: str, names: list[str], used: set[str]) -> list[str] | None:
    """A global `attribute [a, b] names` whose attributes are all allowed, as allowed code with
    the same reach: each `instance` becomes `@[instance] abbrev instImport_<name> := @name`
    (global, like tagging the declaration itself; a local instance would end at the enclosing
    `end` while later code still needs it), and the others become `attribute [local a] names`.
    None when it is already local or scoped, or not something we can make safe."""
    m = _ATTRIBUTE_CMD_RE.match(first)
    if m is None or "in" in names:
        return None
    entries = [e.split() for e in m.group(2).split(",")]
    if not all(len(e) == 1 and e[0] in safety.COMMAND_ATTRIBUTES for e in entries):
        return None
    if not names or not all(safety._NAME_RE.match(n) for n in names):
        return None
    indent = first[: len(first) - len(first.lstrip())]
    out = []
    if any(e[0] == "instance" for e in entries):
        out += [f"{indent}@[instance] abbrev {_instance_name(n, used)} := @{n}" for n in names]
    rest = [e[0] for e in entries if e[0] != "instance"]
    if rest:
        out.append(f"{indent}attribute [{', '.join(f'local {a}' for a in rest)}] {' '.join(names)}")
    return out


def _issues(module: str, lines: list[str]) -> list[str]:
    out: list[str] = []
    code = "\n".join(lines)
    for m in safety._ATTR_CMD_RE.finditer(code):
        if safety._attribute_command_errors(m.group(0)):
            n = code.count("\n", 0, m.start()) + 1
            out.append(
                f"{module}: ported line {n}: `attribute` must be local or end in `in`, with "
                f"only {', '.join(sorted(safety.COMMAND_ATTRIBUTES))}; rewrite it by hand"
            )
    for n, line in enumerate(lines, 1):
        where = f"{module}: ported line {n}"
        for attrs in safety._ATTR_RE.findall(line):
            for a in (x.strip() for x in attrs.split(",")):
                if a and a.split()[0] not in safety.ALLOWED_ATTRIBUTES:
                    out.append(f"{where}: attribute {a.split()[0]!r} is not allowed")
        if '"' in line:
            out.append(f"{where}: string literal")
        if "`" in line:
            out.append(f"{where}: quotation or name literal")
    return out


def port_module(module: str, text: str, budget: Mapping[str, int] = IMPORT_HEARTBEATS) -> Ported:
    """Upstream module text as attempt code: no comments, imports, module-system markers or
    `#` commands; options only within our caps; every scope it opens closed at the end.

    `budget`: section-wide options set first (imports raise heartbeats; `port` sets none)."""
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
    options = [f"set_option {k} {v}" for k, v in budget.items()]
    src_lines = ["section", *options, "", *body.split("\n"), "", *closers, "end"]
    out_lines: list[str] = []
    rewrites: list[str] = []
    used: set[str] = set()
    i = 0
    while i < len(src_lines):
        ln, i = src_lines[i], i + 1
        if _ATTRIBUTE_CMD_RE.match(ln):
            j = i
            while j < len(src_lines) and src_lines[j][:1] in (" ", "\t") and src_lines[j].strip():
                j += 1
            names = (ln.split("]", 1)[1] + " " + " ".join(src_lines[i:j])).split()
            new = _rewrite_attribute_command(ln, names, used)
            if new is not None:
                i = j
                shown = "; ".join(x.strip() for x in new)
                rewrites.append(f"{module}: ported line {len(out_lines) + 1}: {shown[:240]}")
                out_lines += new
                continue
        new_ln = _rewrite_attributes(ln)
        if new_ln != ln:
            rewrites.append(f"{module}: ported line {len(out_lines) + 1}: {new_ln.strip()[:120]}")
        out_lines.append(new_ln)
    out = "\n".join(out_lines) + "\n"
    privates = tuple(m.group(1) for ln in lines if (m := _PRIVATE_RE.match(ln)))
    issues = _issues(module, out.splitlines())
    dropped = sorted(
        {m.group(1) for ln in code.splitlines() for m in _OPTION_RE.finditer(ln)
         if not _keep_option(m.group(1), m.group(2))
         and m.group(1) not in _HARMLESS_OPTIONS and not m.group(1).startswith("linter.")}
    )  # fmt: skip
    issues += [
        f"{module}: set_option {name} was dropped (outside our caps); if a proof now times "
        "out or fails, it may have needed it"
        for name in dropped
    ]
    # Anything else the allowlist refuses (for example a declaration whose name has a forbidden
    # component, such as `Foo.native`): reported by the allowlist's own wording.
    for e in safety.attempt_errors(module, "import Mathlib\n\n" + out):
        if not any(k in e for k in _REPORTED_BY_LINE):
            issues.append(e)
    return Ported(out, tuple(issues), privates, tuple(rewrites))


_REPORTED_BY_LINE = ("attribute", "string literal", "quotation")


# Workflow glue (.github/workflows/import.yml) -------------------------------------------------


# Names upstream declares that our allowlist refuses as a name part (Lin's `SeriesPole.native`
# field). Renaming them can't add a capability: the result still passes the allowlist, Lean
# compiles it and the axiom audit runs. Names upstream only uses (`IO.println`) are never renamed:
# they stay refused for a person.
_DECL_KW = r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)"


def _declared(code: str, name: str) -> bool:
    n = re.escape(name)
    if re.search(rf"\b{_DECL_KW}\s+(?:[^\s:(]*\.)?«?{n}»?(?![\w'!?])", code):
        return True
    # A structure field or constructor on its own line: `  native : Nat`, `| native (x : α)`.
    return bool(re.search(rf"(?m)^\s*(?:\|\s*)?«?{n}»?\s*(?::|\(|\[|\{{)", code))


def _rename_idents(text: str, renames: Mapping[str, str]) -> str:
    probe = text.translate(safety._NOT_IDENT)  # same length: spans line up with `text`
    out: list[str] = []
    last = 0
    for m in safety._IDENT_RE.finditer(probe):
        parts = re.findall(r"«[^»\n]*»|[^.]+", text[m.start() : m.end()])
        new = [
            (f"«{renames[p[1:-1]]}»" if p.startswith("«") else renames[p])
            if p.strip("«»") in renames
            else p
            for p in parts
        ]
        out += [text[last : m.start()], ".".join(new)]
        last = m.end()
    return "".join(out) + text[last:]


def rename_name(name: str, renames: Mapping[str, str]) -> str:
    return _rename_idents(name, renames)


def rename_forbidden(
    texts: Mapping[str, str], decls: Sequence[Decl]
) -> tuple[dict[str, str], dict[str, str]]:
    """Every module's text with refused name parts that upstream declares renamed (`native` ->
    `native_`, more underscores if that is taken), and the renames made."""
    code = {m: safety.strip_comments(t) for m, t in texts.items()}
    used = {p for c in code.values() for i in safety._identifiers(c) for p in safety._components(i)}
    declared = {p for d in decls for p in safety._components(d.name)}
    renames: dict[str, str] = {}
    for name in sorted(safety.FORBIDDEN_NAMES & used):
        if name in declared or any(_declared(c, name) for c in code.values()):
            new = name + "_"
            while new in used:
                new += "_"
            renames[name] = new
    if not renames:
        return dict(texts), {}
    return {m: _rename_idents(t, renames) for m, t in texts.items()}, renames


def extractor_source(spine: str, extract: str) -> str:
    """lean/Spine.lean's walker (everything before its `main`) followed by lean/Extract.lean."""
    head, sep, _ = spine.partition("\ndef main")
    if not sep:
        raise ImportPlanError("Spine.lean has no main to cut at")
    return head.rstrip() + "\n\n" + extract


def pin_errors(req: ImportRequest, toolchain: str, manifest: str) -> list[str]:
    """Upstream's own pins must be the ones the request (and the solved note) names."""
    errors: list[str] = []
    if toolchain.strip() != req.lean:
        errors.append("upstream's lean-toolchain is not the requested Lean release")
    try:
        packages = json.loads(manifest).get("packages")
    except (ValueError, AttributeError):
        packages = None
    if not isinstance(packages, list):
        return errors + ["upstream's lake-manifest.json has no package list"]
    revs = [p.get("rev") for p in packages if isinstance(p, dict) and p.get("name") == "mathlib"]
    if revs != [req.mathlib]:
        errors.append("upstream's lake-manifest.json does not pin the requested Mathlib commit")
    return errors


_NOTICE_PROOFS = "\nSome proofs under Theorems/ were ported"
_NOTICE_NONE = "(none yet)\n"
_NOTICE_PROBLEMS = "\nThe mathematical problems"
LICENSE_NAMES = {
    "Apache-2.0": "the Apache License, Version 2.0",
    "MIT": "the MIT License",
    "BSD-2-Clause": "the BSD 2-Clause License",
    "BSD-3-Clause": "the BSD 3-Clause License",
    "CC0-1.0": "CC0 1.0 Universal",
    "CC-BY-4.0": "the Creative Commons Attribution 4.0 International License",
}


def update_notice(notice: str, req: ImportRequest) -> str:
    """NOTICE with the origin and its copyright line added (each once)."""
    if _NOTICE_PROOFS not in notice or _NOTICE_PROBLEMS not in notice:
        raise ImportPlanError("NOTICE does not have the expected sections")
    if req.repository not in notice:
        block = (
            f"- {req.name}\n  {req.repository}\n  {req.copyright}\n"
            f"  Licensed under {LICENSE_NAMES[req.license]} ({req.license}).\n"
        )
        head, tail = notice.split(_NOTICE_PROOFS, 1)
        notice = head.rstrip("\n") + "\n\n" + block + _NOTICE_PROOFS + tail
    head, tail = notice.split(_NOTICE_PROBLEMS, 1)
    if req.copyright not in head.split(_NOTICE_PROOFS, 1)[1]:
        head = head.replace(_NOTICE_NONE, "")
        head = head.rstrip("\n")
        head += ("\n\n" if head.endswith(":") else "\n") + req.copyright + "\n"
    return head + _NOTICE_PROBLEMS + tail


def _request_from_json(path: Path) -> ImportRequest:
    req, errors = parse_request(json.loads(path.read_text(encoding="utf-8")))
    if req is None:
        raise ImportPlanError("; ".join(errors))
    return req


def _markdown_safe(text: str) -> str:
    return text.replace("`", "'").replace("<", "‹").replace(">", "›")


def our_pins(root: Path) -> tuple[str, str] | None:
    """arginf's Lean release and Mathlib commit, or None if either can't be read."""
    try:
        lean = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
        packages = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
        revs = [p.get("rev") for p in packages["packages"] if p.get("name") == "mathlib"]
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        return None
    if len(revs) != 1 or not isinstance(revs[0], str) or not sources._COMMIT_RE.match(revs[0]):
        return None
    if not sources.LEAN_RE.match(lean):
        return None
    return lean, revs[0]


def _pins_line(lean: str, mathlib: str) -> str:
    return f"Lean {lean.removeprefix('leanprover/lean4:')}, Mathlib {mathlib[:12]}"


def summary(
    req: ImportRequest,
    p: Plan,
    batch: int,
    built: Built,
    extract_errors: int,
    ours: tuple[str, str] | None = None,
) -> str:
    """The draft PR's body: what this batch adds and what a person must do."""
    lines = [
        f"Import from {req.repository} at {req.commit[:12]} ({_pins_line(req.lean, req.mathlib)}): "
        f"batch {batch + 1} of {len(p.batches)}.",
        "",
    ]
    if ours is not None:
        lines.append(
            f"Pins: upstream: {_pins_line(req.lean, req.mathlib)}; arginf: {_pins_line(*ours)}."
        )
        if ours != (req.lean, req.mathlib):
            lines.append(
                "Versions differ: some upstream proofs may need repairs (🔧). If a file "
                "fails here, add a reviewed patch to repairs.toml and rerun the import."
            )
        lines.append("")
    lines += [
        f"Statements in this batch ({len(built.placed)}):",
        *(f"- `{x.decl}` → `{x.statement}` (attempt `{x.attempt}`)" for x in built.placed),
        "",
    ]
    if built.issues:
        lines += ["Needs a person before this can merge:", "```"]
        lines += [_markdown_safe(i) for i in built.issues]
        lines += ["```", ""]
    if built.repairs:
        lines += ["🔧 Repaired with reviewed patches from repairs.toml:", "```"]
        lines += [_markdown_safe(r) for r in built.repairs]
        lines += ["```", ""]
    if built.rewrites:
        lines += [
            "Rewritten automatically (the Lean build checks these; no action unless it fails):",
            "```",
        ]
        lines += [_markdown_safe(r) for r in built.rewrites]
        lines += ["```", ""]
    if p.skipped:
        lines += [
            f"Theorems that stay inside attempts ({len(p.skipped)}), for decompose later:",
            "```",
            *(_markdown_safe(s) for s in p.skipped[:200]),
            "```",
            "",
        ]
    if extract_errors:
        lines.append(f"{extract_errors} extractor lines were malformed and ignored.")
    return "\n".join(lines) + "\n"


def _build(args: Any) -> int:
    root, up = Path(args.root), Path(args.upstream)
    req = _request_from_json(Path(args.request))
    toolchain = (up / "lean-toolchain").read_text(encoding="utf-8")
    manifest = (up / "lake-manifest.json").read_text(encoding="utf-8")
    if errors := pin_errors(req, toolchain, manifest):
        raise ImportPlanError("; ".join(errors))
    modules = [m.strip() for m in Path(args.modules).read_text(encoding="utf-8").splitlines()]
    files, errors = module_files(up, [m for m in modules if m])
    if errors:
        raise ImportPlanError("; ".join(errors[:20]))
    texts: dict[str, str] = {}
    for m, f in files.items():
        if f.stat().st_size > safety.MAX_BYTES:
            raise ImportPlanError(f"module {m} is larger than {safety.MAX_BYTES} bytes")
        texts[m] = f.read_text(encoding="utf-8")
    graph = {m: module_imports(t, set(texts)) for m, t in texts.items()}
    imports_of = statement_imports(
        graph, {m: base_imports(t, set(texts)) for m, t in texts.items()}
    )
    decls, extract_errors = parse_extract(Path(args.extract).read_text(encoding="utf-8"))
    p = plan(req, decls, graph, max_statements=args.max_statements)
    fixes, errors = repairs.load(root)
    if fixes is None:
        raise ImportPlanError("; ".join(errors[:20]))
    patches = fixes.patches
    if args.extra_repairs:  # what the repair search found this run (tools/repair_search.py)
        extra, errors = repairs.parse(Path(args.extra_repairs).read_text(encoding="utf-8"))
        if extra is None:
            raise ImportPlanError("; ".join(errors[:20]))
        patches += extra.patches
    upstream = dict(texts)  # Placed.line points into upstream's own text
    texts, renames = rename_forbidden(texts, decls)
    patched = repairs.apply(patches, req.origin, req.commit, texts)
    ported = {
        m: dataclasses.replace(port_module(m, patched.texts[m]), repairs=patched.applied.get(m, ()))
        for c in p.chunks
        for m in c.modules
    }
    built = materialize(root, req, p, decls, ported, args.batch, imports_of, renames)
    existing, errors = sources.load(root)
    if errors:
        raise ImportPlanError("sources.toml has errors already: " + "; ".join(errors[:5]))
    placed = with_titles(built.placed, upstream)
    text, issues = render_sources(req, placed, existing)
    renamed = tuple(
        f"renamed `{a}` to `{b}` in every upstream module: upstream declares it and our "
        "allowlist refuses it as a name part"
        for a, b in renames.items()
    )
    built = Built(
        placed,
        patched.issues + built.issues + tuple(issues),
        renamed + built.rewrites,
        built.repairs,
        built.carriers,
    )
    if args.layout:
        records = [c.record() for c in built.carriers]
        Path(args.layout).write_text(json.dumps(records, indent=1) + "\n", encoding="utf-8")
    src = root / sources.SOURCES_FILE
    old = src.read_text(encoding="utf-8") if src.is_file() else ""
    src.write_text(old.rstrip("\n") + "\n" + text, encoding="utf-8")
    notice = root / "NOTICE"
    notice.write_text(update_notice(notice.read_text(encoding="utf-8"), req), encoding="utf-8")
    Path(args.summary).write_text(
        summary(req, p, args.batch, built, len(extract_errors), our_pins(root)),
        encoding="utf-8",
    )
    return 0


def _request(args: Any) -> int:
    raw = parse_issue_form(Path(args.body).read_text(encoding="utf-8"))
    req, errors = parse_request(raw)
    if req is None:
        raise ImportPlanError("; ".join(errors))
    record = {k: getattr(req, k) for k in ImportRequest.__dataclass_fields__}
    record["by"] = list(req.by)
    Path(args.out).write_text(json.dumps(record, ensure_ascii=False), encoding="utf-8")
    slug = req.repository.removeprefix("https://github.com/")
    outputs = {
        "repository": slug,
        "commit": req.commit,
        "lean": req.lean,
        "module": req.module,
        "target": req.target,
        "origin": req.origin,
    }
    for k, v in outputs.items():
        print(f"{k}={v}")
    return 0


@dataclass(frozen=True)
class NextBatch:
    """What a merged batch PR starts: batch `batch` (0-based) of the import in issue `issue`."""

    issue: int
    origin: str
    batch: int
    total: int

    @property
    def done(self) -> bool:
        return self.batch >= self.total


_BATCH_BRANCH_RE = re.compile(
    r"^" + re.escape(IMPORT_BRANCH) + r"([a-z0-9][a-z0-9-]{0,63})-([1-9]\d{0,3})$"
)
_REQUESTED_RE = re.compile(r"\ARequested in #([1-9]\d{0,9})\.")


def next_batch(event: Mapping[str, Any]) -> NextBatch | None:
    """The batch to build after a `pull_request_target` closed event, or None.

    Only a merged PR opened by the import bot from its own infra/import-<origin>-<k> branch in
    this repository into main counts, and its title and body must be the ones the workflow
    wrote. The body is editable only by people with write access, who could run the workflow
    by hand anyway; the batch still has to plan the same way from the approved issue.
    """
    pr = event.get("pull_request")
    if (
        event.get("action") != "closed"
        or not isinstance(pr, Mapping)
        or pr.get("merged") is not True
    ):
        return None
    user, head, base = pr.get("user"), pr.get("head"), pr.get("base")
    if not (isinstance(user, Mapping) and isinstance(head, Mapping) and isinstance(base, Mapping)):
        return None
    if user.get("login") != IMPORT_BOT or user.get("type") != "Bot" or base.get("ref") != "main":
        return None
    head_repo, base_repo = head.get("repo"), base.get("repo")
    if not (isinstance(head_repo, Mapping) and isinstance(base_repo, Mapping)):
        return None
    if head_repo.get("full_name") is None or head_repo.get("full_name") != base_repo.get(
        "full_name"
    ):
        return None
    ref, title, body = head.get("ref"), pr.get("title"), pr.get("body")
    if not (isinstance(ref, str) and isinstance(title, str) and isinstance(body, str)):
        return None
    m = _BATCH_BRANCH_RE.match(ref)
    if m is None:
        return None
    origin, k = m.group(1), int(m.group(2))
    if title != f"Import {origin}, batch {k}":
        return None
    issue = _REQUESTED_RE.match(body)
    total = re.search(rf"\bbatch {k} of ([1-9]\d{{0,3}})\.", body)
    if issue is None or total is None or int(total.group(1)) < k:
        return None
    return NextBatch(int(issue.group(1)), origin, k, int(total.group(1)))


def _next(args: Any) -> int:
    event = json.loads(Path(args.event).read_text(encoding="utf-8"))
    nxt = next_batch(event) if isinstance(event, Mapping) else None
    if nxt is not None:
        print(f"issue={nxt.issue}")
        print(f"origin={nxt.origin}")
        print(f"batch={nxt.batch}")
        print(f"total={nxt.total}")
        print(f"done={'true' if nxt.done else 'false'}")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    import argparse
    import sys

    ap = argparse.ArgumentParser(prog="importer")
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("request", help="issue body -> checked request JSON; prints outputs")
    r.add_argument("body")
    r.add_argument("out")
    e = sub.add_parser("extractor", help="print the Lean extractor (Spine walker + Extract)")
    e.add_argument("out")
    b = sub.add_parser("build", help="write one batch's folders, sources.toml and NOTICE")
    for flag in ("--request", "--upstream", "--extract", "--modules", "--root", "--summary"):
        b.add_argument(flag, required=True)
    b.add_argument("--batch", type=int, default=0)
    b.add_argument("--max-statements", type=int, default=MAX_STATEMENTS_PER_PR)
    b.add_argument("--extra-repairs", help="more [[patch]] entries, from the repair search")
    b.add_argument("--layout", help="write this batch's carriers as JSON (repair search input)")
    n = sub.add_parser("next", help="merged batch PR event -> the next batch's outputs, or none")
    n.add_argument("event")
    args = ap.parse_args(argv)
    try:
        if args.cmd == "request":
            return _request(args)
        if args.cmd == "next":
            return _next(args)
        if args.cmd == "extractor":
            lean = Path(__file__).resolve().parent / "lean"
            src = extractor_source(
                (lean / "Spine.lean").read_text(encoding="utf-8"),
                (lean / "Extract.lean").read_text(encoding="utf-8"),
            )
            Path(args.out).write_text(src, encoding="utf-8")
            return 0
        return _build(args)
    except (ImportPlanError, OSError, ValueError, arginf.ToolError) as err:
        print(f"importer: {err}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
