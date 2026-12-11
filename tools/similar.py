#!/usr/bin/env python3
"""Similar statements: what a statement uses, from its own text, and the closest ones to it.

Integrity plan §4 (discovery). Deterministic, local and model-free:

- `tokens(text)` is a statement's "uses" set: the last component of every constant it names
  (`Nat.Prime p` and `p.Prime` both give `Prime`) and the mathematical symbols it uses (`ℕ`,
  `∣`, `∑`, ...). Variables bound in the statement (∀, ∃, fun, binder groups, set-builder) are
  left out, as are keywords and numerals, so renaming a variable changes nothing. Composed
  statements use nothing of their own: they are found through their parts.
- `rank(query, catalog)` scores each catalog statement by IDF-weighted Jaccard overlap (tokens
  most statements use count little) and keeps those scoring at least `MIN_SCORE`.
- `statement_record` publishes `uses`, so the site ranks the same way (arginf/arginf
  `lib/similar.ts`). CI notes the closest statements on a PR that adds one (report only).

    python3 tools/arginf.py similar <hash | file.lean> ...
"""

from __future__ import annotations

import math
import re
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import compose, layout
except ImportError:  # pragma: no cover
    import compose  # type: ignore[no-redef, import-not-found]
    import layout  # type: ignore[no-redef, import-not-found]

LIMIT = 5  # matches shown
MIN_SCORE = 0.25  # weighted overlap below this is noise (a token everyone uses can't reach it)
STATEMENT_URL = "https://arginf.com/theorems/{}"

_IDENT = r"[A-Za-z_À-ɏͰ-Ͽἀ-῿][\w'!?₀-ₜ]*"
# A name; one right after `.` (`(…).Pairwise`, `{…}.Finite`) is a projection: its own token.
_IDENT_RE = re.compile(rf"(?<![\w']){_IDENT}(?:\.{_IDENT})*")
# Mathematical symbols that say what a statement is about (others, like = < ∧, say little).
SYMBOLS = frozenset("ℕℤℚℝℂ∣∑∏√∫π⌊⌈‖⊆⊂∩∪≡∘∞⁻!")
KEYWORDS = frozenset(
    {
        "Prop", "Type", "Sort", "fun", "let", "have", "show", "from", "then", "else", "if",
        "by", "at", "in", "with", "match", "True", "False", "statement", "Theorems",
    }
)  # fmt: skip
# Where a binder list starts: quantifiers and `fun`; it ends at `,` `:` `∈` `|` `=>` `↦`.
_QUANT_RE = re.compile(r"(?:∀|∃!|∃|fun|λ|Σ|∑|∏)\s*([^,:∈∉|⊆=↦]*)")
# Binder groups `(a b : T)`, `{a : T}`, `⦃a⦄`, `{x : T | ...}`.
_GROUP_RE = re.compile(r"[({⦃]\s*((?:" + _IDENT + r"\s*)+)(?::|⦄)")


@dataclass(frozen=True, slots=True)
class Match:
    statement: str
    score: float  # 0..1, IDF-weighted Jaccard
    shared: tuple[str, ...]  # rarest first


def _bound(text: str) -> set[str]:
    names: set[str] = set()
    for m in _QUANT_RE.finditer(text):
        names.update(re.findall(_IDENT, m.group(1)))
    for m in _GROUP_RE.finditer(text):
        names.update(re.findall(_IDENT, m.group(1)))
    return names


def tokens(statement: str) -> frozenset[str]:
    """What a statement (its Prop text, as `extract_statement` gives it) uses."""
    if compose.parse(statement) is not None:
        return frozenset()
    bound = _bound(statement)
    out: set[str] = set()
    for m in _IDENT_RE.finditer(statement):
        parts = m.group(0).split(".")
        if len(parts) == 1:
            name = parts[0]
            if name in bound or name in KEYWORDS or len(name) < 2:
                continue
            out.add(name)
        else:
            last = parts[-1]
            if last and last not in KEYWORDS:
                out.add(last)
    out.update(ch for ch in statement if ch in SYMBOLS)
    return frozenset(out)


def rank(
    query: frozenset[str],
    catalog: Mapping[str, frozenset[str]],
    exclude: str | None = None,
    limit: int = LIMIT,
) -> list[Match]:
    """The catalog statements closest to `query`, best first (ties by hash)."""
    if not query:
        return []
    df: dict[str, int] = {}
    for toks in catalog.values():
        for t in toks:
            df[t] = df.get(t, 0) + 1
    n = len(catalog)

    def idf(t: str) -> float:
        return math.log((n + 1) / (df.get(t, 0) + 1)) + 1

    out: list[Match] = []
    for h, toks in catalog.items():
        if h == exclude or not toks:
            continue
        shared = query & toks
        if not shared:
            continue
        score = sum(idf(t) for t in shared) / sum(idf(t) for t in query | toks)
        if score >= MIN_SCORE:
            order = tuple(sorted(shared, key=lambda t: (-idf(t), t)))
            out.append(Match(h, score, order))
    out.sort(key=lambda m: (-m.score, m.statement))
    return out[:limit]


def catalog(root: Path) -> dict[str, frozenset[str]]:
    """Every statement in the tree with what it uses."""
    from tools import arginf

    out: dict[str, frozenset[str]] = {}
    for d in layout.statement_dirs(root):
        path = d / layout.STATEMENT_FILE
        if path.is_file():
            try:
                out[d.name] = tokens(arginf.extract_statement(path.read_text(encoding="utf-8")))
            except arginf.ToolError:
                continue
    return out


def for_statement(root: Path, h: str) -> list[Match]:
    cat = catalog(root)
    return rank(cat.get(h, frozenset()), cat, exclude=h)


def for_file(root: Path, path: Path) -> list[Match]:
    """Matches for a draft Statement.lean that isn't in the catalog (yet)."""
    from tools import arginf

    text = arginf.extract_statement(path.read_text(encoding="utf-8"))
    return rank(tokens(text), catalog(root), exclude=arginf.statement_hash(path.read_text()))


def report(root: Path, hashes: Iterable[str]) -> list[str]:
    """One line per new statement that has close matches (CI's note and the CLI's output)."""
    cat = catalog(root)
    lines: list[str] = []
    new = sorted(set(hashes))
    for h in new:
        others = {k: v for k, v in cat.items() if k not in new or k == h}
        found = rank(cat.get(h, frozenset()), others, exclude=h)
        if found:
            near = "; ".join(
                f"{STATEMENT_URL.format(m.statement)} ({m.score:.2f}: {', '.join(m.shared)})"
                for m in found
            )
            lines.append(f"{h} is close to: {near}. Reuse one if it says the same thing.")
    return lines
