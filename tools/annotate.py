#!/usr/bin/env python3
"""Generated proof annotations (Python 3.11+, standard library only).

Theorem files hold no comments (contributors can't spam through them, and the checker stays
simple). Annotations are written by the pinned reading model (models.toml) instead, with the
same deterministic decoding as readings and titles, one short note per proof step of a merged,
complete attempt. They live only in published data, never in `Theorems/`: each attempt record
in index.json gets `annotations = {notes: [{line, text}], model, modelSha256, runtime, cpu,
promptSha256, leanSha256} | null`, where `line` is a 1-based line of that exact Attempt.lean
(`leanSha256`). arginf.com shows them as an optional, unverified view and can splice them into
the source as `--` comments (`splice`).

    python3 -m tools.annotate generate --model <name> [<hash>[/<attempt>] ...]
    python3 -m tools.annotate merge --out annotations.json older.json newer.json
    python3 -m tools.annotate embed index.json annotations.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import time
import unicodedata
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Any, TypeAlias

from tools import arginf, layout, readings

MAX_TOKENS = 512  # 8 notes need about 200; the cap only stops a runaway reply
MAX_INPUT_CHARS = 12_000  # Attempt.lean that fits the 8192-token context with prompt and reply
MIN_STEPS = 2  # a one-line proof (`:= rfl`) needs no notes
ASK_NOTES = 8  # what the prompt asks for
MAX_NOTES = 12  # what the filter keeps: a little slack over the ask
MAX_NOTE_CHARS = 140
MAX_NOTE_WORDS = 20  # the prompt asks for 12; a little slack, then the note is dropped
# Succinct and for people (Adam, 2026-12-11): the idea behind the steps that carry the proof,
# not a narration of every tactic. The first real run (10 proofs) still narrated scaffolding
# ("Variables are declared", "Set up computational limits") and wrote up to 25 notes, so the
# prompt now names what to leave out and asks for fewer.
PROMPT = (
    "Below is a Lean 4 statement and a complete, machine-checked proof of it, with each line "
    "numbered. Annotate the proof for a human mathematician: comment only on the few steps that "
    "carry the argument, and say the mathematical idea (what is being shown and why), not how "
    "the Lean tactic works. Skip routine steps, and never comment on imports, namespaces, "
    "sections, options or variable declarations. Each comment is one short sentence of at most "
    f"12 words, in plain English. Write at most {ASK_NOTES} comments, one per line, formatted "
    "as L<number>: <comment>, using the line numbers shown. No LaTeX, no markdown, no links, "
    "and no other text.\n\nStatement:\n```\n{statement}\n```\n\nProof:\n```\n{proof}\n```"
)
# Qwen3's documented switch for one turn without thinking (see tools/titles.py).
NO_THINK = "/no_think"
PUBLISHED = ("model", "modelSha256", "runtime", "cpu", "promptSha256", "leanSha256")

Pair: TypeAlias = tuple[str, str]  # (statement hash, attempt hash)

# Scaffolding, not proof steps: imports, scopes, options, opens and variables.
_NOT_STEP_RE = re.compile(
    r"\s*(?:import|namespace|end|section|noncomputable\s+section|open|variable|universe|"
    r"set_option)\b"
)
_NOTE_LINE_RE = re.compile(
    r"\s*(?:[-*•]\s*)?(?:\*\*)?(?:L|Line\s*)(\d{1,6})(?:\*\*)?\s*[:.)\-–—]\s*(.*)", re.I
)
_THINK_TAG_RE = re.compile(r"</?think>")
_URL_RE = re.compile(r"(?i)[a-z][a-z0-9+.-]*:/|\b(?:javascript|data|vbscript):|\bwww\.")
# Letters, digits, punctuation and symbols in any script, and plain spaces. Not: control,
# format (zero-width, bidi), private-use, combining marks, line or paragraph separators.
_ALLOWED_CATEGORIES = ("L", "N", "P", "S")
_REFUSED_CHARS = frozenset("$\\")  # TeX
_COMMENT_MARKERS = ("/-", "-/")


@dataclass(frozen=True, slots=True)
class Note:
    line: int
    text: str

    def record(self) -> dict[str, Any]:
        return {"line": self.line, "text": self.text}


def digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _lines(text: str) -> list[str]:
    """Lines as arginf.com numbers them: split on \\n, no phantom line after a final newline."""
    out = text.split("\n")
    return out[:-1] if out and out[-1] == "" else out


def step_lines(lean: str) -> list[int]:
    """1-based lines that are proof steps (declarations and tactics), not scaffolding."""
    return [i for i, ln in enumerate(_lines(lean), 1) if ln.strip() and not _NOT_STEP_RE.match(ln)]


def numbered(lean: str) -> str:
    return "\n".join(f"{i}| {ln}" for i, ln in enumerate(_lines(lean), 1))


def valid_note(text: str) -> str | None:
    """A short plain note on one line, or None. The only gate for model text."""
    if any(c in "\n\r\x0b\x0c\x1c\x1d\x1e\x85\u2028\u2029" for c in text):
        return None
    text = " ".join(text.replace("`", "").split())
    if not text or len(text) > MAX_NOTE_CHARS or len(text.split(" ")) > MAX_NOTE_WORDS:
        return None
    if _URL_RE.search(text) or any(m in text for m in _COMMENT_MARKERS):
        return None
    for c in text:
        if c == " ":
            continue
        if c in _REFUSED_CHARS or not unicodedata.category(c).startswith(_ALLOWED_CATEGORIES):
            return None
    if not any(c.isalnum() for c in text):
        return None
    return text


def parse_notes(reply: str, lean: str) -> list[Note]:
    """Valid notes on step lines of `lean`, one per line (the first), in line order, capped."""
    steps = set(step_lines(lean))
    text = _THINK_TAG_RE.sub("", readings.clean_output(reply))
    seen: dict[int, str] = {}
    for raw in text.split("\n"):
        m = _NOTE_LINE_RE.fullmatch(raw)
        if m is None:
            continue
        line = int(m.group(1))
        if line not in steps or line in seen:
            continue
        note = valid_note(m.group(2).strip().lstrip("-*# ").strip())
        if note is not None:
            seen[line] = note
    return [Note(n, seen[n]) for n in sorted(seen)][:MAX_NOTES]


def splice(lean: str, notes: Iterable[Note]) -> str:
    """The source with each valid note as a `--` line above its step, at the step's indent.
    Notes that fail `valid_note` or don't name a step are skipped, so one note is at most one
    comment line."""
    lines = _lines(lean)
    steps = set(step_lines(lean))
    by_line: dict[int, str] = {}
    for n in notes:
        text = valid_note(n.text)
        if text is not None and n.line in steps and n.line not in by_line:
            by_line[n.line] = text
    for line in sorted(by_line, reverse=True):
        target = lines[line - 1]
        indent = target[: len(target) - len(target.lstrip())]
        lines.insert(line - 1, f"{indent}-- {by_line[line]}")
    out = "\n".join(lines)
    return out + "\n" if lean.endswith("\n") else out


def _attempt_lean(root: Path, h: str, a: str) -> str:
    return (layout.attempt_dir(root, h, a) / "Attempt.lean").read_text(encoding="utf-8")


def targets(root: Path) -> list[Pair]:
    """Complete attempts in the tree whose proof has at least MIN_STEPS steps and fits the
    model's context (MAX_INPUT_CHARS). Checkpoints are never annotated."""
    out: list[Pair] = []
    for d in layout.statement_dirs(root):
        h = d.name
        if not arginf.HASH_RE.match(h):
            continue
        for a in arginf.complete_attempts(root, h):
            lean = _attempt_lean(root, h, a)
            if len(lean) <= MAX_INPUT_CHARS and len(step_lines(lean)) >= MIN_STEPS:
                out.append((h, a))
    return sorted(out)


def user_message(root: Path, h: str, a: str) -> str:
    # Not str.format: Lean may contain braces.
    statement = readings.statement_lean(root, h)
    proof = numbered(_attempt_lean(root, h, a))
    return PROMPT.replace("{statement}", statement).replace("{proof}", proof) + "\n" + NO_THINK


def missing(
    pairs: list[Pair], existing: list[dict[str, Any]], model_sha: str, prompts: Mapping[Pair, str]
) -> list[Pair]:
    """Attempts needing annotations: new, or annotated with another model, cap or prompt. A
    reply with no valid note counts as done: the same model and prompt would give it again."""
    done = {
        (str(e.get("hash")), str(e.get("attempt")))
        for e in existing
        if e.get("modelSha256") == model_sha
        and e.get("maxTokens") == MAX_TOKENS
        and e.get("promptSha256") == prompts.get((str(e.get("hash")), str(e.get("attempt"))))
    }
    return [p for p in pairs if p not in done]


def _key(e: Mapping[str, Any]) -> tuple[str, str, str]:
    return (str(e.get("hash")), str(e.get("attempt")), str(e.get("modelSha256")))


def merge(existing: list[dict[str, Any]], new: list[dict[str, Any]]) -> list[dict[str, Any]]:
    key = {_key(e): e for e in existing}
    for e in new:
        key[_key(e)] = e
    return [key[k] for k in sorted(key)]


def embed(
    index: dict[str, Any], entries: list[dict[str, Any]], allowed: set[str]
) -> dict[str, Any]:
    """Set `annotations` on every attempt: notes parsed again from the cached raw reply (never
    the cached `notes`), only for complete attempts whose text still has the annotated hash,
    from an allowlisted model; else null. Raw replies and timings stay in annotations.json."""
    by_pair: dict[Pair, dict[str, Any]] = {}
    for e in entries:
        pair = (str(e.get("hash")), str(e.get("attempt")))
        if e.get("modelSha256") in allowed and pair not in by_pair:
            by_pair[pair] = e
    for th in index["theorems"]:
        for att in th.get("attempts", []):
            att["annotations"] = None
            found = by_pair.get((str(th.get("hash")), str(att.get("hash"))))
            if found is None:
                continue
            lean, raw = att.get("lean"), found.get("raw")
            if att.get("complete") is not True or not isinstance(lean, str):
                continue
            if not isinstance(raw, str) or found.get("leanSha256") != digest(lean):
                continue
            notes = parse_notes(raw, lean)
            if notes:
                pub = {k: found[k] for k in PUBLISHED if k in found}
                att["annotations"] = {"notes": [n.record() for n in notes]} | pub
    return index


def within_budget(
    todo: Iterable[Pair],
    run: Callable[[Pair], dict[str, Any]],
    deadline: float,
    now: Callable[[], float] = time.monotonic,
) -> list[dict[str, Any]]:
    """Run `todo` in order, starting none at or after `deadline` (a `now()` value), so the job
    ends inside its time limit; what's left waits for the next run."""
    out: list[dict[str, Any]] = []
    for pair in todo:
        if now() >= deadline:
            break
        out.append(run(pair))
    return out


def generate(
    root: Path,
    allow: readings.Allowlist,
    model: readings.Model,
    todo: list[Pair],
    cache: Path,
    deadline: float,
) -> list[dict[str, Any]]:
    engine = readings.prepare(allow, model, cache)

    def run(pair: Pair) -> dict[str, Any]:
        h, a = pair
        lean = _attempt_lean(root, h, a)
        message = user_message(root, h, a)
        done = readings.complete(engine, f"annotate-{h}-{a}", message, MAX_TOKENS)
        raw = readings.clean_output(done.stdout)
        tokens = readings.generated_tokens(done.stderr)
        notes = parse_notes(raw, lean)
        return {
            "hash": h,
            "attempt": a,
            "notes": [n.record() for n in notes] or None,
            "raw": raw,
            "model": model.name,
            "modelSha256": model.sha256,
            "runtime": f"{allow.runtime.name} {allow.runtime.version}",
            "cpu": readings._cpu(),
            "promptSha256": readings.digest(message),
            "leanSha256": digest(lean),
            "maxTokens": MAX_TOKENS,
            "truncated": tokens is not None and tokens >= MAX_TOKENS - 1,
            "seconds": done.seconds,
        }

    return within_budget(todo, run, deadline)


def _load_json_list(path: Path | None) -> list[dict[str, Any]]:
    if path is None or not path.is_file():
        return []
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, list):
        raise ValueError(f"{path}: expected a JSON list")
    return [e for e in data if isinstance(e, dict)]


def _wanted(pairs: list[Pair], filters: list[str]) -> list[Pair]:
    if not filters:
        return pairs
    keep = set(filters)
    return [(h, a) for h, a in pairs if h in keep or f"{h}/{a}" in keep]


def main(argv: list[str] | None = None, root: Path | None = None) -> int:
    parser = argparse.ArgumentParser(prog="annotate")
    sub = parser.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("generate")
    g.add_argument("--model", required=True)
    g.add_argument("--cache", type=Path, default=Path(".cache/readings"))
    g.add_argument("--out", type=Path, default=Path("annotations.json"))
    g.add_argument("--existing", type=Path, default=None, help="annotations.json to extend")
    g.add_argument("--limit", type=int, default=None, help="at most this many proofs per run")
    g.add_argument(
        "--budget-minutes", type=float, default=None, help="start no proof after this long"
    )
    g.add_argument("targets", nargs="*", help="<hash> or <hash>/<attempt>")
    m = sub.add_parser("merge", help="union of annotation files; later files win per entry")
    m.add_argument("--out", type=Path, required=True)
    m.add_argument("files", type=Path, nargs="+", help="missing files count as empty")
    e = sub.add_parser("embed", help="attach annotations.json to index.json in place")
    e.add_argument("index", type=Path)
    e.add_argument("annotations", type=Path)
    args = parser.parse_args(argv)
    root = root if root is not None else Path.cwd()
    start = time.monotonic()
    try:
        if args.cmd == "merge":
            merged: list[dict[str, Any]] = []
            for f in args.files:
                merged = merge(merged, _load_json_list(f))
            args.out.write_text(
                json.dumps(merged, ensure_ascii=False, indent=1) + "\n", encoding="utf-8"
            )
            return 0
        allow = readings.load_models(root / "models.toml")
        allowed = {m.sha256 for m in allow.models}
        if args.cmd == "embed":
            entries = readings.prune(_load_json_list(args.annotations), allowed)
            args.annotations.write_text(
                json.dumps(entries, ensure_ascii=False, indent=1) + "\n", encoding="utf-8"
            )
            idx = json.loads(args.index.read_text(encoding="utf-8"))
            args.index.write_text(
                json.dumps(embed(idx, entries, allowed), ensure_ascii=False, indent=1) + "\n",
                encoding="utf-8",
            )
            return 0
        model = allow.model(args.model)
        pairs = _wanted(targets(root), args.targets)
        existing = _load_json_list(args.existing)
        prompts = {(h, a): readings.digest(user_message(root, h, a)) for h, a in pairs}
        todo = missing(pairs, existing, model.sha256, prompts)[: args.limit]
        existing = readings.prune(existing, allowed)
        budget = args.budget_minutes
        deadline = start + budget * 60 if budget is not None else float("inf")
        new = generate(root, allow, model, todo, args.cache, deadline) if todo else []
        result = merge(existing, new)
    except (readings.ReadingError, OSError, ValueError) as err:
        print(f"error: {err}", file=sys.stderr)
        return 1
    args.out.write_text(json.dumps(result, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    left = len(todo) - len(new)
    print(f"{len(new)} proof(s) annotated, {left} left for the next run, {len(result)} total")
    return 0


if __name__ == "__main__":
    sys.exit(main())
