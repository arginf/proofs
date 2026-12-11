#!/usr/bin/env python3
"""Short titles of statements (Python 3.11+, standard library only).

A short title is either cited or generated, and the published record says which:

- cited: the `title` a maintainer or the importer wrote in sources.toml, when it is a real title
  ("Goldbach's conjecture") and not just the upstream declaration name. The importer takes it
  from a stylized docstring upstream gives the declaration (`/-- **Name**: ... -/`, Mathlib's
  convention for named theorems), see `stylized_title`.
- generated: written by the pinned reading model (models.toml) with the same deterministic
  decoding as readings, for every other atomic statement (a sources.toml title that is only a
  declaration name, or no entry at all). Composed statements are titled from their parts.
  Replies are checked by `valid_title`, so only a short plain title can reach the site, and it
  is shown as unverified.

    python3 -m tools.titles generate --model <name> [<hash> ...]   # writes titles.json
    python3 -m tools.titles embed index.json titles.json           # attaches them to the index
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Mapping
from pathlib import Path
from typing import Any, TypeAlias

from tools import arginf, layout, readings, sources

MAX_WORDS = 10
MAX_CHARS = 80
MAX_TOKENS = 32  # a title is a handful of tokens; anything longer is noise
PROMPT = (
    "Give the following Lean statement a short title, the way a named theorem or lemma is "
    "titled in a mathematics paper, for example: Infinitude of primes, or Column volumes are "
    f"minors. Use at most {MAX_WORDS} words in sentence case, in plain words: no LaTeX, no "
    "Lean names, no quotation marks and no final full stop. Reply with only the title."
    "{decl}\n```\n{lean}\n```"
)
DECL_HINT = "\n\nIts name in the library it comes from is {decl}."
# Qwen3's documented switch for one turn without thinking. The template's empty think block
# alone let the model think on 14 of 50 statements in the first run, cut off by MAX_TOKENS.
NO_THINK = "/no_think"
PUBLISHED = ("model", "modelSha256", "runtime", "cpu", "promptSha256")

# Letters and digits in any script, spaces and a little punctuation (`X^N`, `n = 3` read fine as
# text). No `_` (Lean names), `$` or `\` (TeX), backticks, braces, angle brackets, control,
# zero-width or bidi characters.
_TITLE_RE = re.compile(r"[^\W_](?:[^\W_]|[ \-–'’,:()/+^=])*")
_CAMEL_RE = re.compile(r"(?<![^\W\d_])[a-z]+[A-Z]")  # columnVolume: a Lean name, not a word
_NAME_TITLE_RE = re.compile(r"[\w.'«»!?]+")
_THINK_TAG_RE = re.compile(r"</?think>")
_LABEL_RE = re.compile(r"(?i)^(?:short )?title\s*:\s*")
_BOLD_RE = re.compile(r"\s*\*\*(.+?)\*\*", re.S)
# Lines Lean allows between a docstring and its declaration.
_BETWEEN_RE = re.compile(r"\s*(?:@\[.*\]|(?:omit|include|set_option)\b.*\bin)\s*")
_MAX_DOC_LINES = 60

# Names that keep their capital in sentence case. A word is lowercased only when it is a
# capital followed by lowercase letters, so acronyms (SAT), symbols (P, X^N), Lean-style words
# (encCNF) and digits (3x3) are kept without a list.
PROPER_NAMES = frozenset(
    """Abel Artin Artinian Banach Bertrand Bezout Bézout Boolean Borel Brauer Cartan Cauchy
    Cayley Chebyshev Chinese Cohen Collatz Dedekind Dirichlet Eisenstein Erdős Euclid
    Euclidean Euler Fermat Fibonacci Fourier Frobenius Galois Gauss Gaussian Gelfand
    Gerstenhaber Goldbach Gorenstein Gröbner Haar Hadamard Hamilton Hasse Hausdorff Hensel
    Hermite Hermitian Hilbert Hölder Hopf Jacobi Jacobian Jordan Kähler Krull Kronecker Kummer
    Lagrange Landau Laurent Lebesgue Lefschetz Legendre Leffler Lie Lin Macaulay Markov
    Minkowski Mittag Morita Nakayama Noether Noetherian Pascal Peano Puiseux Pythagoras
    Ramanujan Riemann Schur Smith Stirling Sturm Sylow Taussky Taylor Turing Vandermonde
    Wedderburn Weierstrass Wilson Witt Zariski Zorn""".split()
)
_WORD_SPLIT_RE = re.compile(r"([-–/])")
_CORE_RE = re.compile(r"^(\W*)(.*?)(\W*)$", re.S)
_POSSESSIVE_RE = re.compile(r"['’]s$")

Cited: TypeAlias = Mapping[str, tuple[str, str | None]]  # hash -> (sources title, decl)


def valid_title(text: str) -> str | None:
    """A short plain title, capitalized, or None."""
    text = " ".join(text.split())
    if not text or len(text) > MAX_CHARS or len(text.split(" ")) > MAX_WORDS:
        return None
    if not _TITLE_RE.fullmatch(text):
        return None
    return text[:1].upper() + text[1:]


def _lower_part(part: str) -> str:
    """`part` in lowercase when it is only a capitalized common word ("Equals"), else as is."""
    m = _CORE_RE.match(part)
    assert m is not None
    lead, core, trail = m.groups()
    base = _POSSESSIVE_RE.sub("", core)
    if len(base) < 2 or base in PROPER_NAMES:
        return part
    if base[0].isupper() and base[1:].isalpha() and base[1:].islower():
        return lead + core[:1].lower() + core[1:] + trail
    return part


def sentence_case(text: str) -> str:
    """`text` in sentence case: the first word capitalized, every other capitalized common
    word lowercased, and acronyms, symbols and PROPER_NAMES kept."""
    out: list[str] = []
    for i, word in enumerate(text.split(" ")):
        parts = _WORD_SPLIT_RE.split(word)
        start = 0
        if i == 0:
            parts[0] = parts[0][:1].upper() + parts[0][1:]
            start = 1
        out.append("".join(p if j < start else _lower_part(p) for j, p in enumerate(parts)))
    return " ".join(out)


def parse_title(reply: str) -> str | None:
    """The title in a model reply: its first line without markdown, quotes or a label."""
    # The second run (with /no_think) opened 20 of 50 replies with a bare <think>: llama.cpp
    # doesn't print the closing tag, a special token, so clean_output can't pair it.
    text = _THINK_TAG_RE.sub("", readings.clean_output(reply))
    line = next((ln for ln in text.splitlines() if ln.strip()), "")
    prev = None
    while prev != line:
        prev = line
        line = _LABEL_RE.sub("", line.strip(' \t*#"“”')).rstrip(".")
    title = valid_title(line)
    return None if title is None else sentence_case(title)


def is_name_title(title: str, decl: str | None) -> bool:
    """True when a sources.toml title is only a declaration name (what the importer writes
    when upstream gives no stylized title)."""
    t = title.strip()
    if decl is not None and t in (decl, decl.rsplit(".", 1)[-1]):
        return True
    return bool(_NAME_TITLE_RE.fullmatch(t)) and ("." in t or "_" in t or bool(_CAMEL_RE.search(t)))


def cited_title(source: object) -> str | None:
    """A statement's cited title from its published `source` record, or None."""
    if not isinstance(source, Mapping):
        return None
    title = source.get("title")
    if not isinstance(title, str) or not title.strip():
        return None
    origin = source.get("origin")
    decl = origin.get("decl") if isinstance(origin, Mapping) else None
    return None if is_name_title(title, decl if isinstance(decl, str) else None) else title


def stylized_title(text: str, line: int) -> str | None:
    """The stylized title upstream gives the declaration on 1-based `line`: the leading bold
    phrase of the docstring right above it (`/-- **Cayley–Hamilton theorem**: ... -/`)."""
    lines = text.splitlines()
    if not 1 < line <= len(lines):
        return None
    i = line - 2
    while i >= 0 and _BETWEEN_RE.fullmatch(lines[i]):
        i -= 1
    if i < 0 or not lines[i].rstrip().endswith("-/"):
        return None
    start = i
    while start >= 0 and "/--" not in lines[start] and i - start < _MAX_DOC_LINES:
        start -= 1
    if start < 0 or "/--" not in lines[start]:
        return None
    body = "\n".join(lines[start : i + 1])
    body = body[body.index("/--") + 3 : body.rindex("-/")]
    m = _BOLD_RE.match(body)
    if m is None:
        return None
    return valid_title(m.group(1).strip().rstrip(".:"))


def user_message(root: Path, h: str, decl: str | None) -> str:
    hint = DECL_HINT.replace("{decl}", decl) if decl else ""
    # Not str.format: Lean may contain braces.
    lean = readings.statement_lean(root, h)
    return PROMPT.replace("{decl}", hint).replace("{lean}", lean) + "\n" + NO_THINK


def cited_from_sources(root: Path) -> dict[str, tuple[str, str | None]]:
    srcs, _ = sources.load(root)
    return {h: (c.title, c.decl) for h, c in srcs.citations.items()}


def targets(root: Path, cited: Cited) -> dict[str, str | None]:
    """Statements that need a generated title, with their upstream name as a hint (or None):
    every atomic statement in the tree whose sources.toml entry has no real title, or that has
    no entry at all (contributor statements; Adam, 2026-12-11). Composed statements are titled
    from their parts' titles on the site. Each main run backfills whatever is missing."""
    out: dict[str, str | None] = {}
    for d in layout.statement_dirs(root):
        h = d.name
        if not arginf.HASH_RE.match(h):
            continue
        title, decl = cited.get(h, (None, None))
        if title is not None and not is_name_title(title, decl):
            continue
        path = d / "Statement.lean"
        if path.is_file() and arginf.composed_formula(path.read_text(encoding="utf-8")) is None:
            out[h] = decl
    return dict(sorted(out.items()))


def missing(
    hashes: list[str], existing: list[dict[str, Any]], model_sha: str, prompts: dict[str, str]
) -> list[str]:
    """Statements needing a title: new, or titled with another model or prompt. A refused reply
    counts as done: the same model and prompt would refuse again."""
    done = {
        t["hash"]
        for t in existing
        if t.get("modelSha256") == model_sha and t.get("promptSha256") == prompts.get(t["hash"])
    }
    return [h for h in hashes if h not in done]


def merge(existing: list[dict[str, Any]], new: list[dict[str, Any]]) -> list[dict[str, Any]]:
    key = {(t["hash"], t["modelSha256"]): t for t in existing}
    for t in new:
        key[(t["hash"], t["modelSha256"])] = t
    return sorted(key.values(), key=lambda t: (t["hash"], t["modelSha256"]))


def embed(index: dict[str, Any], tags: list[dict[str, Any]], allowed: set[str]) -> dict[str, Any]:
    """Set `shortTitle` on every statement: cited, else generated (first allowlisted model with
    a valid title), else null. The title is parsed again from the cached raw reply, so a parser
    fix reaches old replies without the model, and a hand-edited `title` can't publish anything
    else. Raw replies and timings stay in titles.json."""
    by_hash: dict[str, dict[str, Any]] = {}
    for t in tags:
        if t.get("modelSha256") not in allowed or t.get("hash") in by_hash:
            continue
        raw, title = t.get("raw"), t.get("title")
        if isinstance(raw, str):
            text = parse_title(raw)
        else:
            text = valid_title(title) if isinstance(title, str) else None
        if text is not None:
            pub = {k: t[k] for k in PUBLISHED if k in t}
            by_hash[t["hash"]] = {"text": text, "kind": "generated"} | pub
    for th in index["theorems"]:
        cited = cited_title(th.get("source"))
        if cited is not None:
            th["shortTitle"] = {"text": cited, "kind": "cited"}
        elif readings.is_composed(str(th.get("statement", ""))):
            th["shortTitle"] = None
        else:
            th["shortTitle"] = by_hash.get(th["hash"])
    return index


def generate(
    root: Path,
    allow: readings.Allowlist,
    model: readings.Model,
    todo: Mapping[str, str | None],
    cache: Path,
) -> list[dict[str, Any]]:
    engine = readings.prepare(allow, model, cache)
    out: list[dict[str, Any]] = []
    for h, decl in todo.items():
        message = user_message(root, h, decl)
        run = readings.complete(engine, f"title-{h}", message, MAX_TOKENS)
        raw = readings.clean_output(run.stdout)
        out.append(
            {
                "hash": h,
                "title": parse_title(raw),
                "raw": raw,
                "model": model.name,
                "modelSha256": model.sha256,
                "runtime": f"{allow.runtime.name} {allow.runtime.version}",
                "cpu": readings._cpu(),
                "promptSha256": readings.digest(message),
                "seconds": run.seconds,
            }
        )
    return out


def _load_json_list(path: Path | None) -> list[dict[str, Any]]:
    if path is None or not path.is_file():
        return []
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, list):
        raise ValueError(f"{path}: expected a JSON list")
    return data


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="titles")
    sub = parser.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("generate")
    g.add_argument("--model", required=True)
    g.add_argument("--cache", type=Path, default=Path(".cache/readings"))
    g.add_argument("--out", type=Path, default=Path("titles.json"))
    g.add_argument("--existing", type=Path, default=None, help="titles.json to extend")
    g.add_argument("--limit", type=int, default=None, help="at most this many statements per run")
    g.add_argument("hashes", nargs="*")
    e = sub.add_parser("embed", help="attach titles.json to index.json in place")
    e.add_argument("index", type=Path)
    e.add_argument("titles", type=Path)
    args = parser.parse_args(argv)
    root = Path.cwd()
    try:
        allow = readings.load_models(root / "models.toml")
        allowed = {m.sha256 for m in allow.models}
        if args.cmd == "embed":
            tags = readings.prune(_load_json_list(args.titles), allowed)
            args.titles.write_text(json.dumps(tags, ensure_ascii=False, indent=1) + "\n")
            idx = json.loads(args.index.read_text(encoding="utf-8"))
            args.index.write_text(
                json.dumps(embed(idx, tags, allowed), ensure_ascii=False, indent=1) + "\n"
            )
            return 0
        model = allow.model(args.model)
        wanted = targets(root, cited_from_sources(root))
        if args.hashes:
            wanted = {h: d for h, d in wanted.items() if h in set(args.hashes)}
        existing = _load_json_list(args.existing)
        prompts = {h: readings.digest(user_message(root, h, d)) for h, d in wanted.items()}
        todo = missing(list(wanted), existing, model.sha256, prompts)[: args.limit]
        existing = readings.prune(existing, allowed)
        new = generate(root, allow, model, {h: wanted[h] for h in todo}, args.cache) if todo else []
        result = merge(existing, new)
    except (readings.ReadingError, OSError, ValueError) as err:
        print(f"error: {err}", file=sys.stderr)
        return 1
    args.out.write_text(json.dumps(result, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    print(f"{len(todo)} new title(s), {len(result)} total")
    return 0


if __name__ == "__main__":
    sys.exit(main())
