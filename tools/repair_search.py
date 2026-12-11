"""The repair search: try the reviewed tactics from repairs.toml on imported code that fails.

Runs in import.yml's `repair` job, after `importer build` wrote a batch and before anything is
pushed, inside a container with no token and no secrets (ported upstream code is compiled here).
Each round:

1. `importer build` writes the batch with the reviewed patches plus what the search found so far,
   and records its carriers (`--layout`);
2. `lake build` builds the carriers (it keeps building what does not depend on a failure);
3. for each carrier that fails, unless it imports another failing carrier (a knock-on), the first
   error Lean reports names a line and column. Each tactic in `repairs.toml` replaces the rest of
   that line in turn, and the file up to the end of that declaration is compiled
   (`trial_source`). The first tactic that compiles becomes a patch on the upstream module that
   holds the line exactly once (`owner`).

It stops when nothing fails, nothing new was found, or after `rounds` rounds, and always leaves the
tree built with every patch it found. Found patches carry the reason "found by the repair search:
<tactic>", so the import PR lists them under 🔧 like reviewed ones and its maintainer reviews them
there; `render` prints them as repairs.toml entries to keep. A candidate can't weaken anything:
tactics pass the allowlist (repairs.py), and the kernel checks the result against the unchanged
statement. What the search can't fix is listed for a person.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import importer, repairs, safety
except ImportError:  # pragma: no cover
    import importer  # type: ignore[no-redef, import-not-found]
    import repairs  # type: ignore[no-redef, import-not-found]
    import safety  # type: ignore[no-redef, import-not-found]

ROUNDS = 4
MAX_TRIALS = 60  # Lean compiles per run, over every round
TRIAL_TIMEOUT = 900  # seconds per trial compile
_FIRST_RE = re.compile(r"^error: (?P<path>\S+?\.lean):(?P<line>\d+):(?P<col>\d+): (?P<msg>.*)$")
_LEAN_RE = re.compile(r"^(?P<path>\S+?\.lean):(?P<line>\d+):(?P<col>\d+): error: (?P<msg>.*)$")
_IMPORT_RE = re.compile(r"^import\s+(\S+)\s*$")


@dataclass(frozen=True, slots=True)
class LeanError:
    path: str
    line: int  # 1-based
    col: int  # 0-based, as Lean prints it
    message: str


@dataclass(frozen=True, slots=True)
class CarrierFile:
    path: str  # repository-relative Attempt.lean
    module: str  # its Lean module name
    modules: tuple[str, ...]  # upstream modules ported into it


@dataclass(frozen=True, slots=True)
class Edit:
    """Lines `start`..`end` (0-based, inclusive) of a carrier replaced by `new`."""

    tactic: str
    start: int
    end: int
    new: tuple[str, ...]

    def find(self, lines: Sequence[str]) -> str:
        return "\n".join(lines[self.start : self.end + 1]).strip()

    def replace(self) -> str:
        return "\n".join(self.new).strip()


@dataclass(frozen=True, slots=True)
class Result:
    found: tuple[repairs.Patch, ...]
    stuck: tuple[str, ...]  # one line per failure left for a person


def _relative(path: str, root: Path | None) -> str:
    if root is not None and path.startswith(str(root).rstrip("/") + "/"):
        path = path[len(str(root).rstrip("/")) + 1 :]
    while path.startswith("./"):
        path = path[2:]
    return path


def lean_errors(log: str, root: Path | None = None) -> list[LeanError]:
    """Error messages in the order Lean and lake printed them (warnings are not errors)."""
    out: list[LeanError] = []
    for raw in log.splitlines():
        m = _FIRST_RE.match(raw) or _LEAN_RE.match(raw)
        if m:
            path = _relative(m.group("path"), root)
            out.append(LeanError(path, int(m.group("line")), int(m.group("col")), m.group("msg")))
    return out


def first_errors(log: str, root: Path | None = None) -> dict[str, LeanError]:
    out: dict[str, LeanError] = {}
    for e in lean_errors(log, root):
        out.setdefault(e.path, e)
    return out


def candidates(line: str, col: int, tactics: Sequence[str]) -> list[tuple[str, str]]:
    """(tactic, new line) for each tactic: first replacing the line from `col` to its end, then
    keeping it and running the tactic on whatever goals it leaves (`<;>`, which does nothing when
    none are left). An error at `by` keeps the `by`; nothing after it (a tactic block on later
    lines) gives nothing."""
    if not 0 <= col < len(line):
        return []
    prefix, rest = line[:col], line[col:]
    if rest.startswith("by ") or rest.rstrip() == "by":
        prefix, rest = prefix + "by ", rest[2:]
    if not rest.strip():
        return []
    out: list[tuple[str, str]] = []
    for t in tactics:  # replace what failed, then keep it and finish what it left with `<;>`
        for tactic, new in (
            (t, prefix + t),
            (f"{rest.strip()} <;> {t}", f"{line.rstrip()} <;> {t}"),
        ):
            if new != line and (tactic, new) not in out:
                out.append((tactic, new))
    return out


def _indent(line: str) -> int:
    return len(line) - len(line.lstrip())


def edits(lines: Sequence[str], i: int, col: int, tactics: Sequence[str]) -> list[Edit]:
    """Candidate edits for an error at line `i` (0-based), column `col`: on the line itself
    (`candidates`), or, for an error at a `by` that ends its line (Lean reports a block's
    unsolved goals there), each tactic as one more line at the end of that block."""
    line = lines[i]
    if not (0 <= col < len(line) and line[col:].strip() == "by"):
        return [Edit(t, i, i, (new,)) for t, new in candidates(line, col, tactics)]
    base, last = _indent(line), i
    for j in range(i + 1, len(lines)):
        if lines[j].strip() and _indent(lines[j]) <= base:
            break
        if lines[j].strip():
            last = j
    if last == i:
        return []
    ind = " " * _indent(lines[i + 1] if lines[i + 1].strip() else lines[last])
    return [Edit(t, i, last, (*lines[i : last + 1], ind + t)) for t in tactics]


def trial_source(text: str, line_no: int, new_line: str) -> str:
    """`trial_text` for a one-line edit at line `line_no` (1-based)."""
    return trial_text(text, Edit("", line_no - 1, line_no - 1, (new_line,)))


def trial_text(text: str, edit: Edit) -> str:
    """The file with the edit made, cut after that declaration (the next line that starts in
    column 0), with every scope still open closed."""
    lines = text.split("\n")
    lines[edit.start : edit.end + 1] = list(edit.new)
    i = edit.start + len(edit.new) - 1
    end = len(lines)
    for j in range(i + 1, len(lines)):
        if lines[j].strip() and not lines[j][0].isspace():
            end = j
            break
    kept = lines[:end]
    stack: list[str | None] = []
    for ln in kept:
        if m := importer._NAMESPACE_RE.match(ln):
            stack.append(m.group(1))
        elif m := importer._SECTION_RE.match(ln):
            stack.append(m.group(1))
        elif importer._END_RE.match(ln) and stack:
            stack.pop()
    closers = [f"end {name}" if name else "end" for name in reversed(stack)]
    return "\n".join([*kept, "", *closers]) + "\n"


def imports_any(text: str, modules: set[str]) -> bool:
    return any((m := _IMPORT_RE.match(ln)) and m.group(1) in modules for ln in text.splitlines())


def owner(find: str, texts: Mapping[str, str]) -> str | None:
    """The one upstream module whose text holds `find` exactly once, with no other holding it."""
    hits = {m: t.count(find) for m, t in texts.items()}
    holders = [m for m, n in hits.items() if n]
    if len(holders) != 1 or hits[holders[0]] != 1:
        return None
    return holders[0]


def render(patches: Sequence[repairs.Patch]) -> str:
    out: list[str] = []
    for p in patches:
        out.append("[[patch]]")
        for k in ("origin", "commit", "module", "find", "replace", "reason"):
            out.append(f"{k} = {repairs._toml(getattr(p, k))}")
        out.append("")
    return "\n".join(out)


def _refused(root: Path, c: CarrierFile) -> bool:
    return bool(safety.attempt_errors(c.path, (root / c.path).read_text(encoding="utf-8")))


Rebuild = Callable[[tuple[repairs.Patch, ...]], list[CarrierFile]]
Build = Callable[[list[str]], tuple[int, str]]  # exit code and log
Trial = Callable[[str], bool]


def search(
    root: Path,
    origin: str,
    commit: str,
    tactics: Sequence[str],
    texts: Mapping[str, str],
    rebuild: Rebuild,
    build: Build,
    trial: Trial,
    rounds: int = ROUNDS,
    max_trials: int = MAX_TRIALS,
) -> Result:
    """Rounds of build, find the first error per failing carrier, try tactics. `texts` are the
    upstream modules with the reviewed patches applied; `rebuild` writes the batch with extra
    patches, `build` compiles carriers and returns the log, `trial` compiles one source."""
    found: list[repairs.Patch] = []
    stuck: dict[str, str] = {}
    trials = 0
    carriers = rebuild(())
    # Only allowlisted code is ever compiled here: Lean code outside it (a macro, an initializer)
    # could run while it compiles. What the allowlist refuses is listed in the PR for a person.
    refused = [c for c in carriers if _refused(root, c)]
    if refused:
        why = (
            f"not searched: {len(refused)} file(s) fail the allowlist; fix those first (see above)"
        )
        return Result((), (why,))
    for _ in range(rounds):
        code, log = build([c.module for c in carriers])
        errors = first_errors(log, root)
        failing = [c for c in carriers if c.path in errors]
        if not failing:
            if code == 0:
                return Result(tuple(found), ())
            tail = " / ".join(ln.strip() for ln in log.strip().splitlines()[-5:])
            return Result(tuple(found), (f"lake build failed outside the carriers: {tail[:400]}",))
        failing_modules = {c.module for c in failing}
        current = repairs.apply(found, origin, commit, texts).texts
        new: list[repairs.Patch] = []
        for c in failing:
            e = errors[c.path]
            text = (root / c.path).read_text(encoding="utf-8")
            if imports_any(text, failing_modules - {c.module}):
                continue  # a knock-on: fix what it imports first
            lines = text.split("\n")
            line = lines[e.line - 1] if 0 < e.line <= len(lines) else ""
            key = f"{c.path}:{line.strip()}"
            where = f"{', '.join(c.modules)}: line {e.line}: {e.message[:160]}"
            if key in stuck or not line:
                stuck.setdefault(key, where)
                continue
            mine = {m: current[m] for m in c.modules if m in current}
            for edit in edits(lines, e.line - 1, e.col, tactics):
                module = owner(edit.find(lines), mine)
                if module is None or trials >= max_trials:
                    continue
                trials += 1
                if trial(trial_text(text, edit)):
                    reason = f"found by the repair search: {edit.tactic}"
                    patch = repairs.Patch(
                        origin, commit, module, edit.find(lines), edit.replace(), reason[:200]
                    )
                    new.append(patch)
                    break
            else:
                stuck[key] = where
        if not new:
            break
        found += new
        carriers = rebuild(tuple(found))
    else:
        return Result(tuple(found), tuple(stuck.values()) or ("the search ran out of rounds",))
    return Result(tuple(found), tuple(stuck.values()))


# Running it for real ----------------------------------------------------------------------------


def _run(cmd: list[str], cwd: Path, timeout: int | None = None) -> tuple[int, str]:
    try:
        p = subprocess.run(
            cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, check=False
        )
    except subprocess.TimeoutExpired:
        return 124, "error: timeout.lean:1:0: the trial ran out of time\n"
    return p.returncode, p.stdout + p.stderr


def _main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="repair_search")
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    for flag in ("--root", "--request", "--upstream", "--extract", "--modules", "--summary",
                 "--out"):  # fmt: skip
        r.add_argument(flag, required=True)
    r.add_argument("--batch", type=int, default=0)
    r.add_argument("--rounds", type=int, default=ROUNDS)
    r.add_argument("--trial-timeout", type=int, default=TRIAL_TIMEOUT)
    args = ap.parse_args(argv)
    root = Path(args.root).resolve()
    req = importer._request_from_json(Path(args.request))
    fixes, errors = repairs.load(root)
    if fixes is None:
        print("; ".join(errors), file=sys.stderr)
        return 1
    if not fixes.tactics:
        print("repairs.toml lists no tactics: nothing to search", file=sys.stderr)
        return 0
    modules = [m.strip() for m in Path(args.modules).read_text(encoding="utf-8").splitlines()]
    files, errors = importer.module_files(Path(args.upstream), [m for m in modules if m])
    if errors:
        print("; ".join(errors[:5]), file=sys.stderr)
        return 1
    raw = {m: f.read_text(encoding="utf-8") for m, f in files.items()}
    decls, _ = importer.parse_extract(Path(args.extract).read_text(encoding="utf-8"))
    raw, _ = importer.rename_forbidden(raw, decls)  # as `importer build` ports it
    texts = repairs.apply(fixes.patches, req.origin, req.commit, raw).texts
    out = Path(args.out)
    layout_file = out.with_suffix(".layout.json")

    def rebuild(found: tuple[repairs.Patch, ...]) -> list[CarrierFile]:
        out.write_text(render(found), encoding="utf-8")
        _run(["git", "checkout", "-q", "--", "sources.toml", "NOTICE"], root)
        _run(["git", "clean", "-fdq", "--", "Theorems"], root)
        code, log = _run(
            [sys.executable, "-m", "tools.importer", "build", "--request", args.request,
             "--upstream", args.upstream, "--extract", args.extract, "--modules", args.modules,
             "--root", str(root), "--batch", str(args.batch), "--summary", args.summary,
             "--extra-repairs", str(out), "--layout", str(layout_file)],
            root,
        )  # fmt: skip
        if code != 0:
            raise SystemExit(f"importer build failed:\n{log[-2000:]}")
        records = json.loads(layout_file.read_text(encoding="utf-8"))
        return [CarrierFile(x["path"], x["module"], tuple(x["modules"])) for x in records]

    def build(targets: list[str]) -> tuple[int, str]:
        if not targets:
            return 0, ""
        code, log = _run(["lake", "build", *targets], root)
        lines = log.strip().splitlines()
        shown: list[str] = []
        for i, ln in enumerate(lines):  # each of the first errors, with the goal Lean printed
            if len(shown) < 120 and (_FIRST_RE.match(ln) or _LEAN_RE.match(ln)):
                shown += [*lines[i : i + 30], "..."]
        print(f"lake build exited {code}; errors, then the last lines:", file=sys.stderr)
        for ln in [*shown, *lines[-15:]]:
            print("| " + ln[:300], file=sys.stderr)  # the prefix: never a workflow command
        return code, log

    def trial(src: str) -> bool:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
            f.write(src)
        code, log = _run(["lake", "env", "lean", f.name], root, args.trial_timeout)
        Path(f.name).unlink(missing_ok=True)
        return code == 0 and not lean_errors(log)

    result = search(root, req.origin, req.commit, fixes.tactics, texts, rebuild, build, trial,
                    rounds=args.rounds)  # fmt: skip
    lines = [""]
    if result.found:
        head = (
            "🔧 Found by the repair search (listed above too; add these to repairs.toml to keep "
            "them reviewed):"
        )
        lines += [head, "```toml", render(result.found).rstrip(), "```", ""]
    if result.stuck:
        lines += ["Still failing after the repair search (needs a person, or a new tactic or "
                  "patch in repairs.toml):", "```"]  # fmt: skip
        lines += [importer._markdown_safe(s) for s in result.stuck]
        lines += ["```", ""]
    with Path(args.summary).open("a", encoding="utf-8") as f:
        f.write("\n".join(lines))
    print(json.dumps({"found": len(result.found), "stuck": len(result.stuck)}))
    return 0


if __name__ == "__main__":
    sys.exit(_main())
