"""Composed statements: logic over other statements (Python 3.11+, standard library only).

Every statement is atomic or composed (composition design §2). A composed statement's body is
a formula built with `¬ ∧ ∨ → ↔` whose leaves are other statements, written
`Theorems.«<hash>».statement`; it imports exactly those statements' Statement modules. This
module is the pure part of that rule:

- `render` is the only writer of a composed body and `parse` reads only what `render` writes,
  so the text, and with it the statement hash, is a content address of the formula.
- Leaves are opaque, so two composed statements are equivalent exactly when their truth tables
  over the same atoms agree (classical logic; the axiom allowlist has `Classical.choice`).
  `key` is that comparison after expanding composed leaves into their own formulas.
- `formula_errors` refuses what logic alone decides: tautologies, contradictions, a formula equal
  to one statement, and parts it doesn't depend on. `catalog_errors` refuses two composed
  statements with the same key.
- `parse_sexpr` reads the formula `tools/lean/Spine.lean` reports from the elaborated term, so
  CI can check that Lean built exactly the formula the text says.

Whether a statement *is* atomic, composed or mixed is decided on the elaborated term by
`tools/spine.py`; the lexical rules here only make composed text canonical and cheap to check.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from typing import Literal, TypeAlias

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import layout
except ImportError:  # pragma: no cover
    import layout  # type: ignore[no-redef, import-not-found]

Op: TypeAlias = Literal["and", "or", "implies", "iff"]
OPS: tuple[Op, ...] = ("and", "or", "implies", "iff")
SYMBOLS: dict[Op, str] = {"and": "∧", "or": "∨", "implies": "→", "iff": "↔"}
MAX_LEAVES = 8  # leaf occurrences written in one statement
MAX_ATOMS = 12  # distinct atoms after expanding composed leaves (4,096 truth-table rows)
STATEMENT_URL = "https://arginf.com/theorems/{}"


@dataclass(frozen=True, slots=True)
class Ref:
    hash: str


@dataclass(frozen=True, slots=True)
class Not:
    arg: Formula


@dataclass(frozen=True, slots=True)
class Bin:
    op: Op
    left: Formula
    right: Formula


Formula: TypeAlias = Ref | Not | Bin


class FormulaError(ValueError):
    """A formula that can't be handled (too many atoms, a cycle)."""


# Canonical Lean text -------------------------------------------------------------------------


def ref_text(h: str) -> str:
    return f"{layout.ROOT_DIR}.«{h}».statement"


def render(f: Formula) -> str:
    """The canonical body: nested binary formulas are parenthesized, `¬` takes no space."""
    if isinstance(f, Ref):
        return ref_text(f.hash)
    if isinstance(f, Not):
        return "¬" + _operand(f.arg)
    return f"{_operand(f.left)} {SYMBOLS[f.op]} {_operand(f.right)}"


def _operand(f: Formula) -> str:
    return f"({render(f)})" if isinstance(f, Bin) else render(f)


_REF = rf"{layout.ROOT_DIR}\.«([0-9a-f]{{{layout.HASH_LEN}}})»\.statement"
_TOKEN_RE = re.compile(rf"\s*(?:(?P<ref>{_REF})|(?P<sym>[¬∧∨→↔()]))")


def _tokens(text: str, pattern: re.Pattern[str]) -> list[str] | None:
    out: list[str] = []
    i = 0
    while i < len(text):
        m = pattern.match(text, i)
        if not m or m.end() == i:
            return None
        out.append(m.group(0).strip())
        i = m.end()
    return out


def parse(body: str) -> Formula | None:
    """The formula of a canonical composed body, or None for anything `render` wouldn't write."""
    toks = _tokens(body, _TOKEN_RE)
    if not toks:
        return None
    pos = 0

    def unary() -> Formula | None:
        nonlocal pos
        if pos >= len(toks):
            return None
        t = toks[pos]
        pos += 1
        if t == "¬":
            arg = unary()
            return None if arg is None else Not(arg)
        if t == "(":
            inner = binary()
            if inner is None or not isinstance(inner, Bin) or pos >= len(toks):
                return None
            if toks[pos] != ")":
                return None
            pos += 1
            return inner
        m = re.fullmatch(_REF, t)
        return Ref(m.group(1)) if m else None

    def binary() -> Formula | None:
        nonlocal pos
        left = unary()
        if left is None:
            return None
        if pos < len(toks) and toks[pos] in SYMBOLS.values():
            op = next(o for o, s in SYMBOLS.items() if s == toks[pos])
            pos += 1
            right = unary()
            return None if right is None else Bin(op, left, right)
        return left

    f = binary()
    if f is None or pos != len(toks) or render(f) != body:
        return None
    return f


# Formulas reported by tools/lean/Spine.lean --------------------------------------------------

# One alternative for words and hashes: with `[a-z]+` first, a hash starting with a letter
# (bdb47f…) split into a word and a number and the formula read as None.
_SEXPR_TOKEN_RE = re.compile(r"\s*(?:\(|\)|[0-9a-z]+)")
_SEXPR_ARITY = {"not": 1, "and": 2, "or": 2, "implies": 2, "iff": 2, "xor": 2}


def parse_sexpr(text: str) -> Formula | None:
    """`(implies (not (ref <h>)) (ref <h>))` → Formula; `xor` becomes `¬(A ↔ B)`.

    Anything else (an `ite`, a malformed hash, trailing text) is None."""
    toks = _tokens(text, _SEXPR_TOKEN_RE)
    if not toks:
        return None
    pos = 0

    def node(depth: int) -> Formula | None:
        nonlocal pos
        if depth > 64 or pos + 1 >= len(toks) or toks[pos] != "(":
            return None
        head = toks[pos + 1]
        pos += 2
        out: Formula | None
        if head == "ref":
            if pos >= len(toks) or not layout.HASH_RE.match(toks[pos]):
                return None
            out = Ref(toks[pos])
            pos += 1
        elif head in _SEXPR_ARITY:
            args: list[Formula] = []
            for _ in range(_SEXPR_ARITY[head]):
                a = node(depth + 1)
                if a is None:
                    return None
                args.append(a)
            if head == "not":
                out = Not(args[0])
            elif head == "xor":
                out = Not(Bin("iff", args[0], args[1]))
            else:
                op = next(o for o in OPS if o == head)
                out = Bin(op, args[0], args[1])
        else:
            return None
        if pos >= len(toks) or toks[pos] != ")":
            return None
        pos += 1
        return out

    f = node(0)
    return f if f is not None and pos == len(toks) else None


# Contributor input for `arginf.py compose` ---------------------------------------------------

_INPUT_TOKEN_RE = re.compile(rf"\s*(?:[0-9a-f]{{{layout.HASH_LEN}}}|<->|->|[¬~∧&∨|→↔()])")
_INPUT_OPS: dict[str, tuple[Op, int, bool]] = {  # symbol: (op, precedence, right-associative)
    "∧": ("and", 4, True), "&": ("and", 4, True),
    "∨": ("or", 3, True), "|": ("or", 3, True),
    "→": ("implies", 2, True), "->": ("implies", 2, True),
    "↔": ("iff", 1, False), "<->": ("iff", 1, False),
}  # fmt: skip


def parse_input(text: str) -> Formula:
    """A formula over hashes, as typed: `~a -> b`, `a & (b | c)`, or the Unicode symbols.

    Precedence as in Lean: ¬ binds tightest, then ∧, ∨, → (right-associative) and ↔."""
    toks = _tokens(text.strip(), _INPUT_TOKEN_RE) if text.strip() else None
    if not toks:
        raise FormulaError("write a formula over statement hashes, e.g. `~<hash> -> <hash>`")
    pos = 0

    def atom() -> Formula:
        nonlocal pos
        if pos >= len(toks):
            raise FormulaError("the formula ends early")
        t = toks[pos]
        pos += 1
        if t in ("¬", "~"):
            return Not(atom())
        if t == "(":
            inner = expr(0)
            if pos >= len(toks) or toks[pos] != ")":
                raise FormulaError("unbalanced parentheses")
            pos += 1
            return inner
        if layout.HASH_RE.match(t):
            return Ref(t)
        raise FormulaError(f"unexpected {t!r}")

    def expr(min_prec: int) -> Formula:
        nonlocal pos
        left = atom()
        while pos < len(toks) and toks[pos] in _INPUT_OPS:
            op, prec, right_assoc = _INPUT_OPS[toks[pos]]
            if prec < min_prec:
                break
            pos += 1
            right = expr(prec if right_assoc else prec + 1)
            left = Bin(op, left, right)
            if op == "iff" and pos < len(toks) and toks[pos] in ("↔", "<->"):
                raise FormulaError("chain ↔ with parentheses")
        return left

    f = expr(0)
    if pos != len(toks):
        raise FormulaError(f"unexpected {toks[pos]!r}")
    return f


# Truth tables ------------------------------------------------------------------------------


def leaves(f: Formula) -> list[str]:
    """Leaf hashes in writing order, with repeats."""
    if isinstance(f, Ref):
        return [f.hash]
    if isinstance(f, Not):
        return leaves(f.arg)
    return leaves(f.left) + leaves(f.right)


def expand(f: Formula, defs: Mapping[str, Formula], depth: int = 0) -> Formula:
    """Replace leaves that are composed statements (in `defs`) by their formulas, recursively."""
    if depth > 64:
        raise FormulaError("composed statements nest too deeply (or form a cycle)")
    if isinstance(f, Ref):
        sub = defs.get(f.hash)
        return f if sub is None else expand(sub, defs, depth + 1)
    if isinstance(f, Not):
        return Not(expand(f.arg, defs, depth))
    return Bin(f.op, expand(f.left, defs, depth), expand(f.right, defs, depth))


def evaluate(f: Formula, env: Mapping[str, bool]) -> bool:
    if isinstance(f, Ref):
        return env[f.hash]
    if isinstance(f, Not):
        return not evaluate(f.arg, env)
    a, b = evaluate(f.left, env), evaluate(f.right, env)
    if f.op == "and":
        return a and b
    if f.op == "or":
        return a or b
    if f.op == "implies":
        return (not a) or b
    return a == b


def _table(f: Formula, atoms: tuple[str, ...]) -> int:
    """Bit `row` is f's value when atom i is bit i of `row`; atoms not listed are false."""
    bits = 0
    for row in range(1 << len(atoms)):
        env = dict.fromkeys(leaves(f), False) | {a: bool(row >> i & 1) for i, a in enumerate(atoms)}
        if evaluate(f, env):
            bits |= 1 << row
    return bits


@dataclass(frozen=True, slots=True)
class Key:
    """A formula up to logic: the atoms it depends on (sorted) and its truth table over them."""

    atoms: tuple[str, ...]
    table: int


def key(f: Formula, defs: Mapping[str, Formula]) -> Key:
    flat = expand(f, defs)
    atoms = tuple(sorted(set(leaves(flat))))
    if len(atoms) > MAX_ATOMS:
        raise FormulaError(
            f"{len(atoms)} statements after expanding composed parts (at most {MAX_ATOMS})"
        )
    table = _table(flat, atoms)
    relevant = tuple(
        a
        for i, a in enumerate(atoms)
        if any(
            (table >> row & 1) != (table >> (row ^ (1 << i)) & 1) for row in range(1 << len(atoms))
        )
    )
    return Key(relevant, _table(flat, relevant))


def formula_errors(f: Formula, defs: Mapping[str, Formula]) -> list[str]:
    """What logic alone refuses about one composed statement (never what is proved)."""
    n = len(leaves(f))
    if n > MAX_LEAVES:
        return [f"{n} parts: a composed statement has at most {MAX_LEAVES}"]
    try:
        k = key(f, defs)
        flat_atoms = sorted(set(leaves(expand(f, defs))))
    except FormulaError as err:
        return [str(err)]
    if not k.atoms:
        truth = "true" if k.table else "false"
        return [f"{truth} by logic alone: it says nothing about its parts"]
    if len(k.atoms) == 1 and k.table == 0b10:
        a = k.atoms[0]
        return [f"same statement as {a} up to logic: work on {STATEMENT_URL.format(a)} instead"]
    unused = [a for a in flat_atoms if a not in k.atoms]
    if unused:
        them = "it" if len(unused) == 1 else "them"
        return [f"doesn't depend on {', '.join(unused)}: leave {them} out"]
    return []


def catalog_errors(formulas: Mapping[str, Formula], only: Iterable[str] | None = None) -> list[str]:
    """Per-statement refusals and same-key pairs among composed statements.

    `formulas` holds every composed statement in the tree; `only` limits the report to those
    (a PR's new statement), compared with all the others."""
    report = set(formulas) if only is None else set(only) & set(formulas)
    errors: list[str] = []
    keys: dict[str, Key] = {}
    for h in sorted(formulas):
        try:
            keys[h] = key(formulas[h], formulas)
        except FormulaError:
            continue
    for h in sorted(report):
        errors += [f"statement {h}: {e}" for e in formula_errors(formulas[h], formulas)]
        same = sorted(x for x, k in keys.items() if x != h and h in keys and k == keys[h])
        if same:
            errors.append(
                f"statement {h} is the same statement as {', '.join(same)} up to logic (only the "
                f"order or form of its parts differs). Work on {STATEMENT_URL.format(same[0])} "
                "instead."
            )
    return errors


# Settled on arrival (integrity plan §3.3) -----------------------------------------------------

Lookup: TypeAlias = Callable[[str], tuple["Formula | None", "str | None"]]
"""A statement's composed formula (None for an atom or an unknown hash) and when its earliest
proof landed (ISO time; "" for an undated external proof, which counts as earliest; None if
unproved)."""


def settled(h: str, at: str, lookup: Lookup) -> bool:
    """Is composed statement `h` already decided, at time `at`, by proofs of its own parts?

    Facts are the statements in `h`'s expansion (its parts, their parts, down to atoms) with a
    proof landed strictly before `at`, each as its expanded formula. `h` is settled when every
    truth assignment to its atoms that satisfies the facts satisfies `h`. Statements outside the
    expansion are ignored, so this can miss a settled case but never invents one."""
    goal, _ = lookup(h)
    if goal is None:
        return False
    defs: dict[str, Formula] = {}
    seen: set[str] = set()
    stack = list(leaves(goal))
    while stack:
        n = stack.pop()
        if n in seen:
            continue
        seen.add(n)
        f, _ = lookup(n)
        if f is not None:
            defs[n] = f
            stack += leaves(f)
    try:
        flat = expand(goal, defs | {h: goal})
        facts = []
        for n in sorted(seen - {h}):
            proved = lookup(n)[1]
            if proved is not None and proved < at:
                facts.append(expand(defs.get(n, Ref(n)), defs))
    except FormulaError:
        return False
    atoms = tuple(sorted(set(leaves(flat))))
    if len(atoms) > MAX_ATOMS:
        return False
    for row in range(1 << len(atoms)):
        env = {a: bool(row >> i & 1) for i, a in enumerate(atoms)}
        if all(evaluate(f, env) for f in facts) and not evaluate(flat, env):
            return False
    return True
