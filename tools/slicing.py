"""Declaration-level slicing of upstream Lean modules (pure: no I/O, no Lean).

An import gives every chosen statement its own attempt: its theorem, plus the upstream commands
its proof needs that no earlier statement owns, with the namespaces, sections, `open`s and
`variable`s around them replayed. Proof-step promotion reuses `closure` (keyed by declaration
name) to copy a step's local dependencies.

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
class Slice:
    """What one statement's attempt holds: commands in module order, and the statements whose
    attempts it imports (always earlier in `Plan.order`)."""

    statement: str
    commands: tuple[Command, ...]
    imports: tuple[str, ...]


@dataclass(frozen=True)
class Plan:
    order: tuple[str, ...]  # statements, each after every statement it imports
    slices: Mapping[str, Slice]
    errors: tuple[str, ...] = field(default=())
    # `private` declarations used from another statement's attempt: the importer drops their
    # `private` (a private name is invisible outside its file). Mangled names, sorted.
    publicize: tuple[str, ...] = ()


class SliceError(ValueError):
    pass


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
        while last > first and not raw[last - 1].strip():
            last -= 1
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


def plan(
    nodes: Mapping[str, Node],
    sources: Mapping[str, str],
    module_order: Sequence[str],
    statements: Sequence[str],
) -> Plan:
    """Give each upstream command one owner: the first statement (in dependency order) whose
    proof reaches it without passing through another statement. Commands nobody reaches are
    left out. A statement whose proof reaches another statement imports that one's attempt."""
    rank = {m: i for i, m in enumerate(module_order)}
    cmd_of, errs = locate(nodes, sources)
    errors = list(errs)
    roots: dict[str, Command] = {}
    for s in statements:
        c = cmd_of.get(s)
        if c is None:
            raise SliceError(f"statement {s} has no source range")
        roots[s] = c
    by_cmd: dict[Command, list[str]] = {}
    for s, c in roots.items():
        by_cmd.setdefault(c, []).append(s)
    for c, ss in by_cmd.items():
        if len(ss) > 1:
            raise SliceError(f"statements {', '.join(ss)} share one command ({c.module}:{c.first})")
    # Command graph: names → commands, regenerated names followed through.
    names_in: dict[Command, list[str]] = {}
    for name, c in cmd_of.items():
        names_in.setdefault(c, []).append(name)

    uses_names: dict[Command, set[str]] = {}

    def cmd_deps(c: Command) -> list[Command]:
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
        uses_names[c] = named
        return out

    deps_of: dict[Command, list[Command]] = {}

    def deps(c: Command) -> list[Command]:
        if c not in deps_of:
            deps_of[c] = cmd_deps(c)
        return deps_of[c]

    root_of = {c: s for s, c in roots.items()}

    def reach(s: str) -> tuple[list[Command], list[str]]:
        """Commands s's attempt needs, and the statements it reaches."""
        seen: set[Command] = {roots[s]}
        got: list[Command] = []
        used: list[str] = []
        todo = [roots[s]]
        while todo:
            c = todo.pop()
            got.append(c)
            for d in deps(c):
                if d in seen:
                    continue
                seen.add(d)
                if d in root_of:
                    used.append(root_of[d])
                else:
                    todo.append(d)
        return got, used

    reached = {s: reach(s) for s in statements}
    order = _topo(statements, {s: reached[s][1] for s in statements})
    owner: dict[Command, str] = {}
    for s in order:
        for c in reached[s][0]:
            owner.setdefault(c, s)
    extra: dict[str, set[str]] = {s: set() for s in order}
    attached: dict[str, list[Command]] = {s: [] for s in order}
    for m, text in sources.items():
        for c in commands(m, text):
            if c.kind != "attribute":
                continue
            targets = _attribute_targets(nodes, cmd_of, text, c)
            owners = [owner[cmd_of[t]] for t in targets if cmd_of[t] in owner]
            if not owners:
                continue  # nobody needs what it tags
            last = max(owners, key=order.index)
            attached[last].append(c)
            owner[c] = last
            extra[last] |= set(owners) - {last}
    publicize: set[str] = set()
    for c, used in uses_names.items():
        if c not in owner:
            continue
        for n in used:
            if n.startswith("_private.") and owner.get(cmd_of[n]) not in (None, owner[c]):
                publicize.add(_home(nodes, n) or n)
    for n in sorted(publicize):
        plain = unmangle(n)
        if plain in nodes:
            errors.append(
                f"{plain}: a private declaration used from another attempt has the "
                "name of a public one; rename one"
            )
    slices: dict[str, Slice] = {}
    for s in order:
        mine = [c for c in reached[s][0] if owner[c] == s] + attached[s]
        others = {owner[c] for c in reached[s][0] if owner[c] != s} | set(reached[s][1]) | extra[s]
        mine.sort(key=lambda c: (rank.get(c.module, len(rank)), c.first))
        imports = tuple(x for x in order if x in others)
        slices[s] = Slice(s, tuple(mine), imports)
    return Plan(tuple(order), slices, tuple(errors), tuple(sorted(publicize)))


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


def _topo(items: Sequence[str], uses: Mapping[str, Sequence[str]]) -> list[str]:
    out: list[str] = []
    state: dict[str, int] = {}

    def visit(x: str, path: list[str]) -> None:
        if state.get(x) == 2:
            return
        if state.get(x) == 1:
            raise SliceError("statements use each other: " + " -> ".join([*path, x]))
        state[x] = 1
        for y in uses.get(x, ()):
            visit(y, [*path, x])
        state[x] = 2
        out.append(x)

    for x in items:
        visit(x, [])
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
    module: str, text: str, selected: Iterable[Command], publicize: Iterable[Command] = ()
) -> str:
    """The selected commands of `module`, in file order, each inside the namespaces and
    sections it was written in (commands in `publicize` lose their `private`), with the
    `open`, `variable`, `universe`, `include`, `omit`, `set_option`, `export` and local
    `attribute` commands in force at that point replayed."""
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
    return "\n".join(out).rstrip("\n") + "\n" if out else ""
