"""Declaration-level slicing of upstream Lean modules (pure: no I/O, no Lean).

An import turns every upstream command a chosen statement's proof reaches into its own support
module (stress-test decision, 2026-12-11): a definition, a structure with its projections, a
`mutual` block or a helper lemma, with the namespaces, sections, `open`s and `variable`s
around it replayed. A statement's attempt holds only its own theorem. Proof-step promotion
reuses `closure` (keyed by declaration name) to copy a step's local dependencies.

Inputs are the extractor's rows (`Node`: name, module, deps, range; Extract.lean) and the raw
module text. Lines are 1-based and inclusive everywhere.
"""

from __future__ import annotations

import re
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field


@dataclass(frozen=True)
class Node:
    """One upstream constant: what its type and value use, and where it is declared."""

    name: str
    module: str
    deps: tuple[str, ...] = ()
    range: tuple[int, int] | None = None


@dataclass(frozen=True)
class Command:
    """One top-level command of a module, by line span."""

    module: str
    first: int
    last: int
    kind: str  # decl | namespace | section | end | scope | attribute | mutual | other
    name: str | None = None  # namespace or section name


@dataclass(frozen=True)
class Unit:
    """One support module (or, for a statement, its attempt): a single upstream command and the
    other units it imports directly."""

    command: Command
    deps: tuple[Command, ...]  # in `Graph.order`
    statement: str | None = None  # set when this command declares a chosen statement


@dataclass(frozen=True)
class Graph:
    """Every command the statements' proofs reach, each its own unit, deps first."""

    order: tuple[Command, ...]
    units: Mapping[Command, Unit]
    statements: Mapping[str, Command]
    errors: tuple[str, ...] = field(default=())
    # `private` declarations used outside their own command: the importer drops their
    # `private` (a private name is invisible outside its file). Mangled names, sorted.
    publicize: tuple[str, ...] = ()


class SliceError(ValueError):
    pass


def origin_namespace(origin: str) -> str:
    """The namespace every declaration imported from `origin` lives in (Adam, 2026-12-11: one
    namespace per origin, so dot notation works across support modules). The only place the
    scheme is written: if an origin later names exactly one upstream commit, change it here."""
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,63}", origin):  # sources.toml's origin keys
        raise SliceError("bad origin key")
    return f"Imported.«{origin}»"


# Masking: comments and string/char literal bodies become spaces, newlines stay, so line and
# column positions are unchanged and no keyword inside a comment or string is ever seen.


def mask(text: str) -> str:
    out = list(text)
    i, n, depth = 0, len(text), 0

    def blank(a: int, b: int) -> None:
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "

    while i < n:
        two = text[i : i + 2]
        if depth:
            if two == "/-":
                depth += 1
                blank(i, i + 2)
                i += 2
            elif two == "-/":
                depth -= 1
                blank(i, i + 2)
                i += 2
            else:
                blank(i, i + 1)
                i += 1
            continue
        if two == "/-":
            depth = 1
            blank(i, i + 2)
            i += 2
        elif two == "--":
            j = text.find("\n", i)
            j = n if j < 0 else j
            blank(i, j)
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            blank(i, j + 1)
            i = j + 1
        elif text[i] == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!?")):
            m = re.match(r"'(?:\\.|[^\\'\n])'", text[i:])
            if m:
                blank(i, i + m.end())
                i += m.end()
            else:
                i += 1
        else:
            i += 1
    if depth:
        raise SliceError("unterminated block comment")
    return "".join(out)


_MODIFIERS = frozenset(
    {"private", "protected", "public", "noncomputable", "unsafe", "partial", "nonrec",
     "scoped", "local", "meta"}
)  # fmt: skip
_DECL_WORDS = frozenset(
    {"theorem", "lemma", "def", "abbrev", "instance", "example", "structure", "class",
     "inductive", "coinductive", "axiom", "opaque", "irreducible_def", "alias"}
)  # fmt: skip
_SCOPE_WORDS = frozenset(
    {"open", "variable", "universe", "include", "omit", "set_option", "export"}
)  # fmt: skip
_OTHER_WORDS = frozenset(
    {"import", "module", "macro", "macro_rules", "syntax", "notation", "infix", "infixl",
     "infixr", "prefix", "postfix", "elab", "elab_rules", "declare_syntax_cat", "initialize",
     "run_cmd", "add_decl_doc", "assert_not_exists", "suppress_compilation", "compile_inductive",
     "register_simp_attr", "unseal", "seal"}
)  # fmt: skip
_WORD_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?.]*|@\[|#")
_ATTRS_ONLY_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)+$")
_IN_SUFFIX_RE = re.compile(r"\bin\s*$")
_NAME_AFTER_RE = re.compile(r"^\s*(?:noncomputable\s+)?(?:namespace|section)\s+([^\s]+)")


def _start_kind(line: str) -> str | None:
    """The kind of command a column-0 line starts, or None for a continuation line."""
    if not line or line[0] in " \t":
        return None
    words = _WORD_RE.findall(line)
    if not words:
        return None
    if words[0] == "#":
        return "other"
    if words[0] == "@[":
        return "attrs" if _ATTRS_ONLY_RE.match(line) else "decl"
    if words[:2] == ["deriving", "instance"]:
        return "decl"
    w: list[str] = [str(x) for x in words if x not in _MODIFIERS]
    first = w[0] if w else str(words[0])
    if words[0] == "public" and first == "section":
        return "other"  # module-system marker, closed by the end of the file (the porter drops it)
    if words[0] == "noncomputable" and first == "section":
        return "section"
    if first in ("namespace", "section", "end", "mutual") and first == words[0]:
        return first
    if first == "attribute":
        return "scope" if re.match(r"\s*attribute\s*\[\s*(?:local|scoped)\b", line) else "attribute"
    if first in _SCOPE_WORDS and first == words[0]:
        return "scope"
    if first in _DECL_WORDS:
        return "decl"
    if first in _OTHER_WORDS or words[0] in _OTHER_WORDS:
        return "other"
    return None


def commands(module: str, text: str) -> tuple[Command, ...]:
    """The module's top-level commands. A `mutual … end` block is one command, and `open … in`
    style prefixes belong to the command they prefix."""
    lines = mask(text).split("\n")
    starts: list[tuple[int, str]] = []
    mutual = False
    pending_in = False
    for i, ln in enumerate(lines, 1):
        kind = _start_kind(ln)
        if kind is None:
            continue
        if mutual:
            if kind == "end":
                mutual = False
            continue
        if pending_in:
            pending_in = kind == "attrs" or (
                kind in ("scope", "attribute") and bool(_IN_SUFFIX_RE.search(ln))
            )
            continue
        starts.append((i, kind))
        if kind == "attrs":
            pending_in = True
            starts[-1] = (i, "prefixed")
            continue
        if kind == "mutual":
            mutual = True
        if kind in ("scope", "attribute") and _IN_SUFFIX_RE.search(ln):
            pending_in = True
            starts[-1] = (i, "prefixed")
    raw = text.split("\n")
    out: list[Command] = []
    for k, (first, start) in enumerate(starts):
        nxt = starts[k + 1][0] if k + 1 < len(starts) else len(lines) + 1
        last = nxt - 1
        last = _trim_trailing_comments(raw, lines, first, last)
        kind = "decl" if start in ("prefixed", "mutual") else start
        name = None
        if kind in ("namespace", "section"):
            m = _NAME_AFTER_RE.match(lines[first - 1])
            name = m.group(1) if m else None
        elif kind == "end":
            rest = lines[first - 1].split()[1:]
            name = rest[0] if rest else None
        out.append(Command(module, first, last, kind, name))
    return tuple(out)


def _trim_trailing_comments(raw: list[str], masked: list[str], first: int, last: int) -> int:
    """Drop the comment-only and blank lines at a command's end (a doc comment there belongs to
    the next command), but only where the kept part still closes every comment it opens."""
    j = last
    while j > first and not masked[j - 1].strip():
        j -= 1
    for cut in range(j, last + 1):
        try:
            mask("\n".join(raw[first - 1 : cut]))
        except SliceError:
            continue
        return cut
    return last  # pragma: no cover - the whole span always closes its comments


def _command_at(index: Sequence[Command], line: int) -> Command | None:
    for c in index:
        if c.first <= line <= c.last:
            return c
    return None


def _home(nodes: Mapping[str, Node], name: str) -> str | None:
    """The declaration a name is placed with: itself if it has a range, else the longest
    dotted prefix that has one (`foo._proof_1` → `foo`), else None (regenerated by Lean, such
    as `_auxLemma`s: followed through, never copied)."""
    parts = name.split(".")
    for k in range(len(parts), 0, -1):
        p = ".".join(parts[:k])
        nd = nodes.get(p)
        if nd is not None and nd.range is not None:
            return p
    return None


def closure(
    nodes: Mapping[str, Node], roots: Iterable[str], stop: Iterable[str] = ()
) -> tuple[str, ...]:
    """Every name in `nodes` reachable from `roots` through `deps`, in dependency order (each
    after what it uses; ties in first-seen order). Names in `stop` are listed when reached but
    not walked through; roots are always walked. Unknown names are skipped."""
    stops = set(stop)
    roots = [r for r in roots if r in nodes]
    order: list[str] = []
    state: dict[str, int] = {}  # 1 = on the stack, 2 = done
    for root in roots:
        if root in state:
            continue
        stack: list[tuple[str, int]] = [(root, 0)]
        state[root] = 1
        while stack:
            n, i = stack[-1]
            deps = () if (n in stops and n not in roots) else nodes[n].deps
            if i < len(deps):
                stack[-1] = (n, i + 1)
                d = deps[i]
                if d in nodes and d not in state:
                    state[d] = 1
                    stack.append((d, 0))
                continue
            stack.pop()
            state[n] = 2
            order.append(n)
    return tuple(order)


def locate(
    nodes: Mapping[str, Node], sources: Mapping[str, str]
) -> tuple[dict[str, Command], tuple[str, ...]]:
    """The command each name is declared in (its own range, else its home's; see `_home`).
    Names Lean regenerates are absent. A range outside every command is an error."""
    errors: list[str] = []
    index = {m: commands(m, t) for m, t in sources.items()}
    out: dict[str, Command] = {}
    for name in nodes:
        home = _home(nodes, name)
        if home is None:
            continue
        hn = nodes[home]
        assert hn.range is not None
        c = _command_at(index.get(hn.module, ()), hn.range[1])
        if c is None:
            errors.append(f"{name}: no command at {hn.module} line {hn.range[1]}")
            continue
        out[name] = c
    return out, tuple(errors)


def commands_for(
    nodes: Mapping[str, Node], sources: Mapping[str, str], names: Iterable[str]
) -> tuple[Command, ...]:
    """The commands declaring `names` (for example a `closure`), deduplicated, in
    `sources` order then by line. Pass the result to `render` per module."""
    where, _ = locate(nodes, sources)
    rank = {m: i for i, m in enumerate(sources)}
    got = {where[n] for n in names if n in where}
    return tuple(sorted(got, key=lambda c: (rank[c.module], c.first)))


def graph(
    nodes: Mapping[str, Node],
    sources: Mapping[str, str],
    module_order: Sequence[str],
    statements: Sequence[str],
) -> Graph:
    """The support graph: every command a statement's proof reaches becomes one unit that
    imports the units it uses. A statement's own command is its attempt; units that use it
    import the statement (through its pointer), never its attempt. Commands nobody reaches are
    left out.

    A global `attribute [..] a b` command is its own unit importing what it tags; a later unit
    (in module order, then line) that uses a tagged name also imports it, so attributes reach
    exactly the code that saw them upstream."""
    rank = {m: i for i, m in enumerate(module_order)}

    def pos(c: Command) -> tuple[int, int]:
        return (rank.get(c.module, len(rank)), c.first)

    cmd_of, errs = locate(nodes, sources)
    errors = list(errs)
    roots: dict[str, Command] = {}
    for st in statements:
        c = cmd_of.get(st)
        if c is None:
            raise SliceError(f"statement {st} has no source range")
        if c in roots.values():
            raise SliceError(f"statement {st} shares a command with another statement")
        roots[st] = c
    names_in: dict[Command, list[str]] = {}
    for name, c in cmd_of.items():
        names_in.setdefault(c, []).append(name)
    uses: dict[Command, set[str]] = {}

    def direct(c: Command) -> list[Command]:
        out: list[Command] = []
        seen: set[str] = set()
        named: set[str] = set()
        todo = [d for n in names_in.get(c, ()) for d in nodes[n].deps]
        while todo:
            d = todo.pop()
            if d in seen or d not in nodes:
                continue
            seen.add(d)
            dc = cmd_of.get(d)
            if dc is None:
                todo.extend(nodes[d].deps)
            elif dc != c:
                named.add(d)
                if dc not in out:
                    out.append(dc)
        uses[c] = named
        return out

    deps: dict[Command, list[Command]] = {}
    todo = list(roots.values())
    while todo:
        c = todo.pop()
        if c in deps:
            continue
        deps[c] = direct(c)
        todo += [d for d in deps[c] if d not in deps]
    # Global attribute commands.
    for m, text in sources.items():
        for a in commands(m, text):
            if a.kind != "attribute":
                continue
            tagged = [t for t in _attribute_targets(nodes, cmd_of, text, a) if cmd_of[t] in deps]
            if not tagged:
                continue
            tagged_cmds = {cmd_of[t] for t in tagged}
            users = [
                c
                for c in deps
                if pos(c) > pos(a) and any(cmd_of.get(n) in tagged_cmds for n in uses[c])
            ]
            if not users:
                continue  # nothing after it needs what it tags
            deps[a] = sorted(tagged_cmds, key=pos)
            for u in users:
                deps[u].append(a)
    order = _topo_cmds(sorted(deps, key=pos), deps)
    publicize: set[str] = set()
    for c, used in uses.items():
        for n in used:
            if n.startswith("_private.") and cmd_of[n] != c:
                publicize.add(_home(nodes, n) or n)
    for n in sorted(publicize):
        if unmangle(n) in nodes:
            errors.append(
                f"{unmangle(n)}: a private declaration used from another module has the "
                "name of a public one; rename one"
            )
    stmt_of = {c: st for st, c in roots.items()}
    units = {
        c: Unit(c, tuple(sorted(set(deps[c]), key=order.index)), stmt_of.get(c)) for c in order
    }
    return Graph(tuple(order), units, roots, tuple(errors), tuple(sorted(publicize)))


def unmangle(name: str) -> str:
    """`_private.Mod.Path.0.Foo.bar` → `Foo.bar` (the name the declaration was written with)."""
    if not name.startswith("_private."):
        return name
    parts = name.split(".")
    for k in range(1, len(parts)):
        if parts[k].isdigit():
            return ".".join(parts[k + 1 :])
    return name


_ATTR_TARGETS_RE = re.compile(r"\]\s*(.*)", re.S)


def _attribute_targets(
    nodes: Mapping[str, Node], cmd_of: Mapping[str, Command], text: str, c: Command
) -> tuple[str, ...]:
    """The upstream names a global `attribute [..] a b` command tags: each identifier after the
    `]`, matched exactly or as the last components of a known name."""
    body = "\n".join(mask(text).split("\n")[c.first - 1 : c.last])
    m = _ATTR_TARGETS_RE.search(body)
    if m is None:
        return ()
    out: list[str] = []
    for ident in m.group(1).split():
        hits = [n for n in cmd_of if n == ident or n.endswith("." + ident)]
        out += [h for h in hits if nodes[h].range is not None]
    return tuple(dict.fromkeys(out))


def _topo_cmds(
    items: Sequence[Command], deps: Mapping[Command, Sequence[Command]]
) -> list[Command]:
    out: list[Command] = []
    state: dict[Command, int] = {}
    for root in items:
        if root in state:
            continue
        stack: list[tuple[Command, int]] = [(root, 0)]
        state[root] = 1
        while stack:
            c, i = stack[-1]
            ds = deps.get(c, ())
            if i < len(ds):
                stack[-1] = (c, i + 1)
                d = ds[i]
                if state.get(d) == 1:
                    raise SliceError(f"commands depend on each other ({d.module}:{d.first})")
                if d not in state:
                    state[d] = 1
                    stack.append((d, 0))
                continue
            stack.pop()
            state[c] = 2
            out.append(c)
    return out


# Rendering: the selected commands of one module, with the scope they were written in.


@dataclass
class _Frame:
    header: Command | None  # None for the file itself
    scopes: list[Command]


def _lines(text: list[str], c: Command) -> list[str]:
    return text[c.first - 1 : c.last]


def _closer(f: _Frame) -> str:
    assert f.header is not None
    return f"end {f.header.name}" if f.header.name else "end"


_PRIVATE_MOD_RE = re.compile(
    r"^((?:\s*@\[[^\]]*\])*\s*(?:protected\s+|noncomputable\s+)*)private\s+"
)


def _unprivate(lines: list[str]) -> list[str]:
    out = list(lines)
    for i, ln in enumerate(out):
        m = _PRIVATE_MOD_RE.match(ln)
        if m:
            out[i] = m.group(1) + ln[m.end() :]
            return out
    return out


def render(
    module: str,
    text: str,
    selected: Iterable[Command],
    publicize: Iterable[Command] = (),
    namespace: str | None = None,
) -> str:
    """The selected commands of `module`, in file order, each inside the namespaces and
    sections it was written in (commands in `publicize` lose their `private`), with the
    `open`, `variable`, `universe`, `include`, `omit`, `set_option`, `export` and local
    `attribute` commands in force at that point replayed. With `namespace` (an import's
    `Imported.«origin»`), everything sits inside it: upstream names resolve relative to it as
    they did at the root, and dot notation keeps working across support modules."""
    want = {(c.first, c.last) for c in selected if c.module == module}
    public = {(c.first, c.last) for c in publicize if c.module == module}
    lines = text.split("\n")
    stack: list[_Frame] = [_Frame(None, [])]
    emitted: list[tuple[_Frame, int]] = []  # frames opened in the output, scope lines written
    out: list[str] = []
    for c in commands(module, text):
        if c.kind in ("namespace", "section"):
            stack.append(_Frame(c, []))
            continue
        if c.kind == "end":
            if len(stack) > 1:
                stack.pop()
            continue
        if c.kind == "scope":
            stack[-1].scopes.append(c)
            continue
        if (c.first, c.last) not in want:
            continue
        common = 0
        while common < len(emitted) and common < len(stack) and emitted[common][0] is stack[common]:
            common += 1
        for f, _ in reversed(emitted[common:]):
            out += [_closer(f), ""]
        emitted = emitted[:common]
        for k, (f, done) in enumerate(emitted):
            for sc in f.scopes[done:]:
                out += _lines(lines, sc)
            emitted[k] = (f, len(f.scopes))
        for f in stack[common:]:
            if f.header is not None:
                out += _lines(lines, f.header)
            for sc in f.scopes:
                out += _lines(lines, sc)
            emitted.append((f, len(f.scopes)))
        if out and out[-1] != "":
            out.append("")
        body = _lines(lines, c)
        out += _unprivate(body) if (c.first, c.last) in public else body
        out.append("")
    for f, _ in reversed(emitted):
        if f.header is not None:
            out += [_closer(f), ""]
    if not out:
        return ""
    if namespace is not None:
        out = [f"namespace {namespace}", "", *out, f"end {namespace}"]
    return "\n".join(out).rstrip("\n") + "\n"
