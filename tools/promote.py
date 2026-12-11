"""Promote a proof step to a statement (the project's "Promote proof steps to statements" design).

Anyone can open a "Promote a proof step" issue that links to lines of a merged attempt. The step
there (a `theorem`/`lemma` of the file, or a `have` inside one) becomes its own atomic statement
X, with the step's type closed over the locals it uses. Then (Adam, 2026-12-11, option a):

- proved step: X gets the step's proof as its attempt, and P (the attempt's statement) gets a new
  attempt, a continuation of the source, where the step's proof is X's `proof` applied to the
  same locals and X's attempt is imported;
- open step (its proof holds a `sorry`): the composed statement X → P is added. Its attempt is
  the source with the step taken as a hypothesis `hX`, threaded through every declaration that
  reaches the step, so `compose.settled` settles P once anyone proves X. X keeps any partial
  proof as a checkpoint attempt (a bare `sorry` is no progress, so then X has none).

This module is pure: no I/O, no Lean, no network. `tools/lean/Steps.lean` (run in a job with no
token) reports the file's declarations and steps as JSON lines; `parse_extract` reads them
strictly, `select` picks the step a permalink names, and `promote` writes every new file. Steps
are keyed by attempt, declaration and ordinal, never by line: lines are only how a person points.

Nothing a person typed reaches a comment: `refusal_comment` prints a fixed text per error code,
plus names that are checked identifiers.
"""

from __future__ import annotations

import itertools
import json
import os
import re
import subprocess
import tempfile
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Literal, TypeAlias

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import arginf, compose, importer, layout, safety
except ImportError:  # pragma: no cover
    import arginf  # type: ignore[no-redef, import-not-found]
    import compose  # type: ignore[no-redef, import-not-found]
    import importer  # type: ignore[no-redef, import-not-found]
    import layout  # type: ignore[no-redef, import-not-found]
    import safety  # type: ignore[no-redef, import-not-found]

REPO = "arginf/proofs"
MAX_LINES = 200  # lines one permalink may select
MAX_NAME = 100
MAX_SOURCE = 2_000
MAX_STATEMENT = 20_000
MAX_EXTRACT = 4_000_000  # bytes of extractor output
MAX_ROWS = 20_000
MARKER = "<!-- arginf-promote -->"
HYPOTHESIS = "hX"
REDUCTION = "reduction"

# The promote issue form's headings (.github/ISSUE_TEMPLATE/promote.yml) and the keys they fill.
FORM_FIELDS = {
    "Permalink": "permalink",
    "Step name": "step",
    "Why": "why",
    "Source": "source",
}

# Why the extractor or this module refuses a step: the only text a refusal comment shows.
REFUSALS: dict[str, str] = {
    # From the extractor.
    "local-def": "the step mentions a definition, structure or instance declared in an attempt; "
    "a statement can import only statements and libraries",
    "let": "the step depends on the value of a `let`, which a statement cannot carry",
    "universe": "the step is universe-polymorphic, and statements cannot be",
    "round-trip": "Lean could not print the step as text that elaborates back to the same term",
    "inaccessible": "the step uses a hypothesis with no accessible name (`h✝`); name it first",
    "no-term": "the step has no proof term of its own (a `have` without `:=`); not supported yet",
    "unsupported": "only `theorem`, `lemma` and `have` steps can be promoted for now",
    # From this module.
    "form": "the issue doesn't match the form; open a new one from the template",
    "permalink": "the permalink must be a commit link to lines of an Attempt.lean in "
    f"{REPO}, at most {MAX_LINES} lines",
    "source": "Source must be `own formalization` or an https link",
    "step-name": "Step name must be one Lean name",
    "extract": "the extractor's output was malformed",
    "no-step": "no theorem, lemma or `have` covers the first linked line",
    "ambiguous": "more than one step starts on the linked line; give the Step name",
    "not-there": "no step with that name covers the first linked line",
    "is-proof": "that is the attempt's own `proof`, the statement itself",
    "same-statement": "the step is the attempt's own statement",
    "unused": "the attempt's `proof` doesn't use that step",
    "instance": "an instance, structure or inductive type depends on that step",
    "statement": "the step's statement isn't a valid statement file",
    "layout": "the step's proof is laid out in a way that can't be moved",
    "edit": "the extractor's positions don't fit the file",
    "invalid": "the request could not be handled",
}


class PromoteError(ValueError):
    """A refusal: `code` picks the fixed text a comment shows; `names` are checked identifiers."""

    def __init__(self, code: str, detail: str = "", names: Sequence[str] = ()) -> None:
        self.code = code if code in REFUSALS else "invalid"
        self.names = tuple(n for n in names if _NAME_RE.fullmatch(n))
        super().__init__(f"{REFUSALS[self.code]}{': ' + detail if detail else ''}")


# --- the request ---------------------------------------------------------------------------

_PERMALINK_RE = re.compile(
    rf"https://github\.com/{re.escape(REPO)}/blob/(?P<commit>[0-9a-f]{{40}})/"
    r"(?P<path>[0-9A-Za-z_./]+)#L(?P<first>[1-9][0-9]{0,5})(?:-L(?P<last>[1-9][0-9]{0,5}))?"
)
_NAME_PART = r"(?:[^\W\d][\w'!?]*|«[^»\n`]+»)"
_NAME_RE = re.compile(rf"{_NAME_PART}(?:\.{_NAME_PART})*")
_SOURCE_RE = re.compile(r"https://[a-z0-9-]+(?:\.[a-z0-9-]+)+(?:/[^\s<>\"'`\\]*)?")
_MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.(?:[A-Za-z_][A-Za-z0-9_']*|«[0-9a-f]+»))*")


def _is_name(s: str) -> bool:
    return len(s) <= MAX_NAME and bool(_NAME_RE.fullmatch(s)) and s.isprintable()


@dataclass(frozen=True, slots=True)
class Permalink:
    commit: str
    statement: str
    attempt: str
    first: int
    last: int


def parse_permalink(url: str) -> Permalink:
    m = _PERMALINK_RE.fullmatch(url)
    if not m:
        raise PromoteError("permalink")
    parsed = layout.parse_path(m["path"])
    if isinstance(parsed, str) or parsed.kind != "attempt" or parsed.name != "Attempt.lean":
        raise PromoteError("permalink")
    assert parsed.attempt is not None
    first = int(m["first"])
    last = int(m["last"]) if m["last"] else first
    if last < first or last - first + 1 > MAX_LINES:
        raise PromoteError("permalink")
    return Permalink(m["commit"], parsed.statement, parsed.attempt, first, last)


@dataclass(frozen=True, slots=True)
class Request:
    link: Permalink
    step: str | None  # the step's name, when the line holds more than one
    source: str  # "own formalization" or an https link


def parse_request(body: str) -> Request:
    """The issue body, checked strictly. "Why" is for reviewers and is never read further."""
    try:
        raw = importer.parse_form(body, FORM_FIELDS)
    except ValueError as err:
        raise PromoteError("form") from err
    link, source, step = raw.get("permalink"), raw.get("source"), raw.get("step")
    if not isinstance(link, str) or not isinstance(source, str):
        raise PromoteError("form")
    if source != "own formalization" and not (
        len(source) <= MAX_SOURCE and _SOURCE_RE.fullmatch(source)
    ):
        raise PromoteError("source")
    if step is not None and not (isinstance(step, str) and _is_name(step)):
        raise PromoteError("step-name")
    return Request(parse_permalink(link), step, source)


# --- the extractor's output ----------------------------------------------------------------


@dataclass(frozen=True, slots=True, order=True)
class Pos:
    line: int  # 1-based, as Lean reports it
    col: int  # 0-based, in codepoints


@dataclass(frozen=True, slots=True)
class Span:
    start: Pos
    stop: Pos

    def contains_line(self, line: int) -> bool:
        return self.start.line <= line <= self.stop.line

    def within(self, other: Span) -> bool:
        return other.start <= self.start and self.stop <= other.stop


DeclKind: TypeAlias = Literal[
    "theorem", "lemma", "def", "abbrev", "instance", "structure", "inductive", "other"
]
DECL_KINDS: frozenset[str] = frozenset(
    {"theorem", "lemma", "def", "abbrev", "instance", "structure", "inductive", "other"}
)


@dataclass(frozen=True, slots=True)
class Ref:
    """A use of one of the file's own declarations inside another one."""

    target: str
    span: Span  # the identifier, without any `@`
    explicit: bool  # written `@name`


@dataclass(frozen=True, slots=True)
class OwnDecl:
    name: str  # as declared in the file (relative to the attempt's namespace)
    kind: DeclKind
    name_span: Span
    refs: tuple[Ref, ...]


@dataclass(frozen=True, slots=True)
class Step:
    decl: str  # the declaration it is in (itself, for ordinal 0)
    name: str  # the declaration's or the `have`'s name (`this` when anonymous)
    ordinal: int  # 0 = the declaration itself; k = its k-th `have`, in source order
    depth: int  # 0 = a declaration; nesting of `have`s below that
    span: Span  # the whole step: how a permalink finds it
    proof: Span  # its proof (`by …` or a term): what is moved or replaced
    sorry: bool  # the proof holds a `sorry` somewhere
    statement: str | None  # closed, round-tripped type text; None when refused
    binders: tuple[str, ...]  # locals it was closed over, in order (application order too)
    imports: tuple[str, ...]  # modules the statement needs
    local_refs: tuple[str, ...]  # the file's own declarations its proof uses
    refusal: str | None  # an extractor code from REFUSALS


@dataclass(frozen=True, slots=True)
class Extract:
    decls: tuple[OwnDecl, ...]
    steps: tuple[Step, ...]

    def decl(self, name: str) -> OwnDecl:
        return next(d for d in self.decls if d.name == name)


_EXTRACTOR_REFUSALS = frozenset(
    {"local-def", "let", "universe", "round-trip", "inaccessible", "no-term", "unsupported"}
)
_DECL_KEYS = frozenset({"kind", "name", "decl_kind", "name_span", "refs"})
_REF_KEYS = frozenset({"target", "span", "explicit"})
_STEP_KEYS = frozenset(
    {
        "kind", "decl", "name", "ordinal", "depth", "span", "proof", "sorry", "statement",
        "binders", "imports", "local_refs", "refusal",
    }
)  # fmt: skip
_BAD_TEXT_RE = re.compile("[\\x00-\\x1f\\x7f\\u200b-\\u200f\\u202a-\\u202e\\u2066-\\u2069\\ufeff]")


def _bad(what: str) -> PromoteError:
    return PromoteError("extract", what)


def _int(v: object, low: int, what: str) -> int:
    if isinstance(v, bool) or not isinstance(v, int) or v < low:
        raise _bad(what)
    return v


def _span(v: object, what: str) -> Span:
    if not isinstance(v, list) or len(v) != 4:
        raise _bad(what)
    a = Pos(_int(v[0], 1, what), _int(v[1], 0, what))
    b = Pos(_int(v[2], 1, what), _int(v[3], 0, what))
    if b < a:
        raise _bad(what)
    return Span(a, b)


def _name(v: object, what: str) -> str:
    if not isinstance(v, str) or not _is_name(v):
        raise _bad(what)
    return v


def _names(v: object, what: str) -> tuple[str, ...]:
    if not isinstance(v, list):
        raise _bad(what)
    return tuple(_name(x, what) for x in v)


def _bool(v: object, what: str) -> bool:
    if not isinstance(v, bool):
        raise _bad(what)
    return v


def _decl(row: Mapping[str, Any]) -> OwnDecl:
    if set(row) != _DECL_KEYS:
        raise _bad("decl keys")
    kind = row["decl_kind"]
    if kind not in DECL_KINDS:
        raise _bad("decl kind")
    refs_raw = row["refs"]
    if not isinstance(refs_raw, list):
        raise _bad("refs")
    refs: list[Ref] = []
    for r in refs_raw:
        if not isinstance(r, dict) or set(r) != _REF_KEYS:
            raise _bad("ref keys")
        refs.append(
            Ref(_name(r["target"], "ref"), _span(r["span"], "ref"), _bool(r["explicit"], "ref"))
        )
    return OwnDecl(_name(row["name"], "decl"), kind, _span(row["name_span"], "name"), tuple(refs))


def _step(row: Mapping[str, Any]) -> Step:
    if set(row) != _STEP_KEYS:
        raise _bad("step keys")
    ordinal, depth = _int(row["ordinal"], 0, "ordinal"), _int(row["depth"], 0, "depth")
    if (ordinal == 0) != (depth == 0):
        raise _bad("ordinal")
    refusal = row["refusal"]
    if refusal is not None and refusal not in _EXTRACTOR_REFUSALS:
        raise _bad("refusal")
    statement = row["statement"]
    if statement is None:
        if refusal is None:
            raise _bad("statement")
    elif (
        not isinstance(statement, str)
        or not statement.strip()
        or len(statement) > MAX_STATEMENT
        or _BAD_TEXT_RE.search(statement)
    ):
        raise _bad("statement")
    imports = row["imports"]
    if not isinstance(imports, list) or not all(
        isinstance(m, str) and _MODULE_RE.fullmatch(m) for m in imports
    ):
        raise _bad("imports")
    step = Step(
        decl=_name(row["decl"], "decl"),
        name=_name(row["name"], "name"),
        ordinal=ordinal,
        depth=depth,
        span=_span(row["span"], "span"),
        proof=_span(row["proof"], "proof"),
        sorry=_bool(row["sorry"], "sorry"),
        statement=statement,
        binders=_names(row["binders"], "binders"),
        imports=tuple(imports),
        local_refs=_names(row["local_refs"], "local refs"),
        refusal=refusal,
    )
    if ordinal == 0 and step.name != step.decl:
        raise _bad("a declaration step names its declaration")
    if not step.proof.within(step.span):
        raise _bad("proof outside its step")
    return step


def parse_extract(text: str) -> Extract:
    """The extractor's JSON lines: every row must be well formed, or nothing is trusted."""
    if len(text.encode("utf-8")) > MAX_EXTRACT:
        raise _bad("too long")
    decls: list[OwnDecl] = []
    steps: list[Step] = []
    lines = [ln for ln in text.split("\n") if ln.strip()]
    if len(lines) > MAX_ROWS:
        raise _bad("too many rows")
    for i, line in enumerate(lines, 1):
        try:
            row = json.loads(line)
        except json.JSONDecodeError as err:
            raise _bad(f"line {i} is not JSON") from err
        if not isinstance(row, dict):
            raise _bad(f"line {i} is not an object")
        if row.get("kind") == "decl":
            decls.append(_decl(row))
        elif row.get("kind") == "step":
            steps.append(_step(row))
        else:
            raise _bad(f"line {i} has an unknown kind")
    names = [d.name for d in decls]
    if len(set(names)) != len(names):
        raise _bad("a declaration is listed twice")
    known = set(names)
    for d in decls:
        if any(r.target not in known for r in d.refs):
            raise _bad("a reference to an unknown declaration")
    keys = [(s.decl, s.ordinal) for s in steps]
    if len(set(keys)) != len(keys) or any(s.decl not in known for s in steps):
        raise _bad("steps must be unique and in a listed declaration")
    for s in steps:
        if any(r not in known for r in s.local_refs):
            raise _bad("a local reference to an unknown declaration")
    return Extract(tuple(decls), tuple(steps))


# --- choosing the step ---------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class StepKey:
    """How a promotion names its step: stable across rebuilds that keep the text."""

    attempt: str
    decl: str
    ordinal: int
    name: str  # for display


def key(attempt: str, step: Step) -> StepKey:
    return StepKey(attempt, step.decl, step.ordinal, step.name)


def select(ex: Extract, link: Permalink, name: str | None) -> Step:
    """The innermost step covering the first linked line (a name picks among equals)."""
    covering = [s for s in ex.steps if s.span.contains_line(link.first)]
    if not covering:
        raise PromoteError("no-step")
    deepest = max(s.depth for s in covering)
    if name is not None:
        named = [s for s in covering if s.name == name]
        if not named:
            raise PromoteError("not-there", names=sorted({s.name for s in covering}))
        deepest = max(s.depth for s in named)
        candidates = [s for s in named if s.depth == deepest]
    else:
        candidates = [s for s in covering if s.depth == deepest]
    if len(candidates) > 1:
        names = sorted(s.name for s in candidates)
        raise PromoteError("ambiguous", ", ".join(map(repr, names)), names)
    step = candidates[0]
    if step.ordinal == 0 and step.decl == "proof":
        raise PromoteError("is-proof")
    if step.refusal is not None:
        raise PromoteError(step.refusal)
    return step


# --- editing the source --------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Edit:
    span: Span
    text: str


def _offset(lines: Sequence[str], p: Pos) -> int:
    """Codepoint offset of `p` in the text whose lines (with their newlines) are `lines`."""
    if p.line > len(lines):
        raise PromoteError("edit", "line past the end")
    body = lines[p.line - 1].rstrip("\n")
    if p.col > len(body):
        raise PromoteError("edit", "column past the end of the line")
    return sum(len(ln) for ln in lines[: p.line - 1]) + p.col


def apply_edits(text: str, edits: Sequence[Edit]) -> str:
    """Apply non-overlapping edits; zero-width edits insert. Positions refer to `text`."""
    lines = text.splitlines(keepends=True)
    placed = sorted(
        ((_offset(lines, e.span.start), _offset(lines, e.span.stop), e.text) for e in edits),
        key=lambda t: (t[0], t[1]),
    )
    for (a0, a1, _), (b0, _b1, _t) in itertools.pairwise(placed):
        if b0 < a1 or (a0 == b0):
            raise PromoteError("edit", "edits overlap")
    out = text
    for start, stop, new in reversed(placed):
        out = out[:start] + new + out[stop:]
    return out


def source_of(text: str, span: Span) -> str:
    lines = text.splitlines(keepends=True)
    return text[_offset(lines, span.start) : _offset(lines, span.stop)]


def _indent(line: str) -> int:
    return len(line) - len(line.lstrip(" "))


def _shift(lines: Sequence[str], delta: int, least: int) -> list[str]:
    out: list[str] = []
    for ln in lines:
        if not ln.strip():
            out.append("")
            continue
        new = _indent(ln) + delta
        if new < least:
            raise PromoteError("layout")
        out.append(" " * new + ln.lstrip(" "))
    return out


def _tactics(src: str, start_col: int) -> list[str]:
    """A proof as tactic lines at column 2: `by` blocks keep their own lines, terms get `exact`."""
    if "\t" in src:
        raise PromoteError("layout", "tabs")
    first, *rest = src.split("\n")
    m = re.match(r"by(?=\s|$)", first)
    if m:
        tail = first[m.end() :]
        if tail.strip():
            col = start_col + m.end() + _indent(tail)
            return _shift([" " * col + tail.strip(), *rest], 2 - col, 2)
        tactic_lines = [ln for ln in rest if ln.strip()]
        if not tactic_lines:
            raise PromoteError("layout", "an empty `by` block")
        base = _indent(tactic_lines[0])
        return _shift(rest, 2 - base, 2)
    cont = [ln for ln in rest if ln.strip()]
    delta = 6 - min(map(_indent, cont)) if cont else 0
    return ["  exact " + first.strip(), *_shift(rest, delta, 3)]


def _bare_sorry(src: str) -> bool:
    words = src.split()
    return words in (["sorry"], ["by", "sorry"])


def _apply(name: str, binders: Sequence[str]) -> str:
    return " ".join([name, *binders])


# --- sealing -------------------------------------------------------------------------------


def _extra_imports(text: str) -> list[str]:
    return [ln for ln in text.splitlines() if ln.startswith("import ") and "Statement" not in ln]


def _seal(h: str, code: str, parent: str | None) -> tuple[str, str]:
    """(attempt hash, Attempt.lean text) exactly as `arginf.py seal` writes them."""
    draft = arginf.attempt_text(h, "0" * layout.HASH_LEN, code)
    norm = "\n".join([*_extra_imports(draft), "", arginf._attempt_code(draft)]).strip()
    a = arginf.attempt_hash(norm, parent)
    return a, arginf.attempt_text(h, a, norm)


def _toml(parent: str | None) -> str:
    return f'parent = "{parent or ""}"\n'


# --- the promotion -------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Promotion:
    key: StepKey
    statement: str  # X
    open: bool  # the step's proof holds a `sorry`
    reduction: str | None  # X → P, for an open step
    x_attempt: str | None  # X's attempt (the moved proof), unless it was a bare `sorry`
    p_attempt: str | None  # P's continuation importing X, for a proved step
    c_attempt: str | None  # the reduction's attempt, for an open step
    files: tuple[tuple[str, str], ...]  # (repository path, text), sorted by path


def _statement_imports(step: Step) -> tuple[str, ...]:
    out: set[str] = set()
    for m in step.imports:
        if layout.THEOREM_MODULE_RE.match(m):
            if not m.endswith(".Statement"):
                raise PromoteError("local-def")
            out.add(m)
        elif m.split(".", 1)[0] in safety.ALLOWED_IMPORT_ROOTS:
            out.add(m)
        else:
            raise PromoteError("statement", "an import a statement may not have")
    return tuple(sorted(out))


def _opens(code_text: str, before: int) -> list[str]:
    """Top-level `open` lines above line `before`: the step's proof may rely on them."""
    lines = code_text.splitlines()[: before - 1]
    return [ln for ln in lines if re.fullmatch(r"open [^\n]+", ln) and not ln.endswith(" in")]


def _x_code(x: str, p: str, a: str, step: Step, text: str, ex: Extract, proof_src: str) -> str:
    head = list(_extra_imports(text))
    if step.local_refs:
        head.append(f"import {layout.attempt_module(p, a)}")
    opens = _opens(text, ex.decl(step.decl).name_span.start.line)
    if step.local_refs:
        opens.append(f"open {layout.attempt_namespace(p, a)}")
    body = [f"theorem proof : {layout.statement_namespace(x)}.statement := by"]
    if step.binders:
        body.append("  intro " + " ".join(step.binders))
    body += _tactics(proof_src, step.proof.start.col)
    return "\n".join([*head, "", *opens, "", *body])


def _users(ex: Extract, decl: str) -> set[str]:
    """`decl` and every declaration of the file that reaches it."""
    reach = {decl}
    changed = True
    while changed:
        changed = False
        for d in ex.decls:
            if d.name not in reach and any(r.target in reach for r in d.refs):
                reach.add(d.name)
                changed = True
    return reach


def _reduction_code(x: str, c: str, step: Step, text: str, ex: Extract) -> str:
    reach = _users(ex, step.decl)
    if "proof" not in reach:
        raise PromoteError("unused")
    if any(ex.decl(n).kind in ("instance", "structure", "inductive") for n in reach):
        raise PromoteError("instance")
    taken = {d.name for d in ex.decls}
    new_proof = REDUCTION
    i = 1
    while new_proof in taken:
        new_proof, i = f"{REDUCTION}_{i}", i + 1
    rename = {"proof": new_proof}
    binder = f"({HYPOTHESIS} : {layout.statement_namespace(x)}.statement)"
    edits = [Edit(step.proof, f"({_apply(HYPOTHESIS, step.binders)})")]
    for d in ex.decls:
        if d.name in reach:
            edits.append(Edit(d.name_span, f"{rename.get(d.name, d.name)} {binder}"))
        for r in d.refs:
            if r.target not in reach or r.span.within(step.proof):
                continue
            target = rename.get(r.target, r.target)
            if r.explicit:
                at = Span(Pos(r.span.start.line, r.span.start.col - 1), r.span.stop)
                if r.span.start.col == 0 or source_of(text, at)[:1] != "@":
                    raise PromoteError("edit", "an explicit reference without `@`")
                edits.append(Edit(at, f"(@{target} {HYPOTHESIS})"))
            else:
                edits.append(Edit(r.span, f"({target} {HYPOTHESIS})"))
    edited = apply_edits(text, edits)
    tail = f"theorem proof : {layout.statement_namespace(c)}.statement := {new_proof}"
    return "\n".join([*_extra_imports(edited), "", arginf._attempt_code(edited), "", tail])


def _statement(prop: str, imports: tuple[str, ...]) -> tuple[str, str]:
    try:
        return arginf.statement_file(prop, imports)
    except arginf.ToolError as err:
        raise PromoteError("statement") from err


def promote(p: str, a: str, text: str, ex: Extract, step: Step) -> Promotion:
    """Every new file for promoting `step` of attempt `a` (statement `p`, Attempt.lean `text`)."""
    if step.refusal is not None or step.statement is None:
        raise PromoteError(step.refusal or "invalid")
    if step.ordinal == 0 and step.decl == "proof":
        raise PromoteError("is-proof")
    x, x_text = _statement(step.statement, _statement_imports(step))
    if x == p:
        raise PromoteError("same-statement")
    files: dict[str, str] = {layout.statement_path(x): x_text}
    proof_src = source_of(text, step.proof)

    x_att: str | None = None
    if not (step.sorry and _bare_sorry(proof_src)):
        x_att, x_att_text = _seal(x, _x_code(x, p, a, step, text, ex, proof_src), None)
        files[layout.attempt_path(x, x_att)] = x_att_text
        files[layout.attempt_path(x, x_att, "attempt.toml")] = _toml(None)

    p_att: str | None = None
    c: str | None = None
    c_att: str | None = None
    if not step.sorry:
        assert x_att is not None
        use = _apply(f"{layout.attempt_namespace(x, x_att)}.proof", step.binders)
        edited = apply_edits(text, [Edit(step.proof, use)])
        code = "\n".join(
            [
                *_extra_imports(edited),
                f"import {layout.attempt_module(x, x_att)}",
                "",
                arginf._attempt_code(edited),
            ]
        )
        p_att, p_att_text = _seal(p, code, a)
        files[layout.attempt_path(p, p_att)] = p_att_text
        files[layout.attempt_path(p, p_att, "attempt.toml")] = _toml(a)
    else:
        formula = compose.Bin("implies", compose.Ref(x), compose.Ref(p))
        parts = tuple(sorted(layout.statement_module(h) for h in (x, p)))
        c, c_text = _statement(compose.render(formula), parts)
        files[layout.statement_path(c)] = c_text
        c_att, c_att_text = _seal(c, _reduction_code(x, c, step, text, ex), None)
        files[layout.attempt_path(c, c_att)] = c_att_text
        files[layout.attempt_path(c, c_att, "attempt.toml")] = _toml(None)

    return Promotion(
        key=key(a, step),
        statement=x,
        open=step.sorry,
        reduction=c,
        x_attempt=x_att,
        p_attempt=p_att,
        c_attempt=c_att,
        files=tuple(sorted(files.items())),
    )


# --- the Lean side ------------------------------------------------------------------------

LEAN_DIR = Path(__file__).resolve().parent / "lean"
STEPS_TIMEOUT = 1800
_Run: TypeAlias = Callable[..., "subprocess.CompletedProcess[bytes]"]


def steps_source(lean_dir: Path = LEAN_DIR) -> str:
    """Spine.lean's walker, Extract.lean without its `main` (the importer's round trip, owned by
    the import work), then Steps.lean: one program, as `faithful.checker_source` builds it."""
    spine = (lean_dir / "Spine.lean").read_text(encoding="utf-8")
    extract = (lean_dir / "Extract.lean").read_text(encoding="utf-8")
    head, sep, _ = spine.partition("\ndef main")
    body, sep2, _ = extract.partition("\nunsafe def main")
    if not (sep and sep2):
        raise PromoteError("extract", "Spine.lean or Extract.lean has no main to cut at")
    steps = (lean_dir / "Steps.lean").read_text(encoding="utf-8")
    return head.rstrip() + "\n\n" + body.rstrip() + "\n\n" + steps


def lean_steps(
    root: Path, h: str, a: str, lean_path: Path | None = None, run: _Run = subprocess.run
) -> str:
    """Run the step extractor on attempt `a` of `h` (its imports already built): JSON lines.

    Through `lake env`, or with `LEAN_PATH` set to the fast path's outputs."""
    file = layout.attempt_dir(root, h, a) / "Attempt.lean"
    with tempfile.TemporaryDirectory() as tmp:
        program = Path(tmp) / "Steps.lean"
        program.write_text(steps_source(), encoding="utf-8")
        cmd = [
            "lean", "--run", str(program), str(file),
            layout.attempt_module(h, a), layout.attempt_namespace(h, a),
        ]  # fmt: skip
        env = None
        if lean_path is None:
            cmd = ["lake", "env", *cmd]
        else:
            env = {**os.environ, "LEAN_PATH": str(lean_path)}
        try:
            done = run(
                cmd, cwd=root, env=env, capture_output=True, timeout=STEPS_TIMEOUT, check=False
            )
        except (OSError, subprocess.TimeoutExpired) as err:
            raise PromoteError("extract", f"could not run Lean: {err}") from err
    if done.returncode != 0:
        tail = done.stderr[-2000:].decode("utf-8", "replace").strip()
        raise PromoteError("extract", f"lean exited with {done.returncode}: {tail}")
    return done.stdout.decode("utf-8")


# --- what the bot says ---------------------------------------------------------------------


def refusal_comment(err: PromoteError) -> str:
    """The issue comment for a refusal: fixed text for the code, then any checked names."""
    lines = [MARKER, f"This step can't be promoted: {REFUSALS[err.code]}."]
    if err.names:
        lines.append("Steps on that line: " + ", ".join(f"`{n}`" for n in err.names) + ".")
    return "\n".join(lines) + "\n"
