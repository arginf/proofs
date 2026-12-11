#!/usr/bin/env python3
"""arginf contributor tool (Python 3.11+, standard library only).

    python3 tools/arginf.py hash Theorems/<ab>/<hash>/Statement.lean
    python3 tools/arginf.py new [--import Mathlib] "<Lean Prop>"
    python3 tools/arginf.py check [--base upstream/main] # same checks as CI
    python3 tools/arginf.py check-all                    # every folder (main runs this)
    python3 tools/arginf.py path <hash> [<attempt>]      # Theorems/<ab>/<hash>[/attempts/<cd>/<a>]
    python3 tools/arginf.py kernel [<hash> ...]          # kernel re-check after lake build
    python3 tools/arginf.py lint <hash> [--attempt <a>]  # no warnings but sorry (after a build)
    python3 tools/arginf.py index > index.json

Each theorem lives in Theorems/<ab>/<hash>/ (see tools/layout.py). The hash is the first 20
hex digits of SHA-256 over the normalized `def statement : Prop := ...` body, with comments
and whitespace normalized and names excluded.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import secrets
import subprocess
import sys
import tomllib
from collections.abc import Callable
from pathlib import Path
from typing import Any

if __name__ == "__main__" and not __package__:
    # `python3 tools/arginf.py` puts tools/ on the path, not the repo root, so modules loaded
    # later (similar, probe, equivalence, reuse, ...) couldn't import `tools.x`. Add the root.
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

try:  # `python3 tools/arginf.py` puts tools/ on the path; `python3 -m tools.x` the repo root.
    from tools import (
        budgets,
        compose,
        layout,
        limits,
        proof_lint,
        repairs,
        safety,
        similar,
        sources,
    )
except ImportError:  # pragma: no cover
    import budgets  # type: ignore[no-redef, import-not-found]
    import compose  # type: ignore[no-redef, import-not-found]
    import layout  # type: ignore[no-redef, import-not-found]
    import limits  # type: ignore[no-redef, import-not-found]
    import proof_lint  # type: ignore[no-redef, import-not-found]
    import repairs  # type: ignore[no-redef, import-not-found]
    import safety  # type: ignore[no-redef, import-not-found]
    import similar  # type: ignore[no-redef, import-not-found]
    import sources  # type: ignore[no-redef, import-not-found]

ROOT_DIR = layout.ROOT_DIR
HASH_LEN = layout.HASH_LEN
HASH_RE = layout.HASH_RE
# Theorem folders hold Lean only: no prose, no comments, no string literals. The statement is
# the statement. Curation (featured, examples) lives in CURATION_FILE, owned by maintainers.
ALLOWED_FILES = frozenset({"Statement.lean"})
ATTEMPT_DIR = layout.ATTEMPT_DIR
ATTEMPT_FILES = layout.ATTEMPT_FILES
CURATION_FILE = "curation.toml"
CURATION_KEYS = ("featured", "examples", "trivial_ok", "equivalent_ok")
# Hashes a maintainer accepts despite the triviality probe (tools/probe.py). They may name a
# statement still in review, so unlike the other lists they needn't be in the tree yet.
_CURATION_FUTURE_OK = ("trivial_ok", "equivalent_ok")
_STATEMENT_RE = re.compile(r"(?m)^def\s+statement\s*:\s*Prop\s*:=")
_COMMAND_RE = re.compile(
    r"(?m)^(?:end|theorem|lemma|def|abbrev|namespace|section|open|variable|instance|"
    r"example|structure|class|inductive|noncomputable|private|protected|@\[|#|import|set_option)\b"
)
# Building on another statement: import its Statement, or one of its proofs (an attempt).
_IMPORT_LINE_RE = re.compile(r"(?m)^import\s+(\S+)\s*$")


def theorem_imports(text: str) -> list[str]:
    """Statement hashes that this Lean file imports (a Statement or one of its attempts)."""
    out = [layout.module_statement(m) for m in _IMPORT_LINE_RE.findall(text)]
    return [h for h in out if h is not None]


class ToolError(Exception):
    """A problem the contributor needs to fix."""


def strip_comments(text: str) -> str:
    """Remove Lean `--` and nested `/- -/` comments, leaving string literals intact."""
    try:
        return safety.strip_comments(text)
    except safety.UnterminatedCommentError as err:
        raise ToolError(str(err)) from err


def extract_statement(text: str) -> str:
    """Return the normalized Prop from `def statement : Prop := ...`."""
    code = strip_comments(text)
    matches = list(_STATEMENT_RE.finditer(code))
    if len(matches) != 1:
        raise ToolError("Statement.lean must contain exactly one `def statement : Prop :=`")
    rest = code[matches[0].end() :]
    nxt = _COMMAND_RE.search(rest)
    body = " ".join((rest[: nxt.start()] if nxt else rest).split())
    if not body:
        raise ToolError("the statement is empty")
    return body


def statement_hash(text: str) -> str:
    return hashlib.sha256(extract_statement(text).encode("utf-8")).hexdigest()[:HASH_LEN]


# Scope checks (used by CI on every PR) -------------------------------------


MAX_BUNDLE = 50  # statements in one bundle PR (integrity plan §2.1)


def check_scope(changed: list[str], branch: str) -> list[str]:
    """A PR touches one theorem folder and at most one attempt inside it, or is a bundle:
    Statement.lean files only, at most MAX_BUNDLE, the branch named after one of them (the
    root). That every one is reachable from the root is `bundle_errors`' job.

    Paths must have the exact sharded shape (layout.parse_path): right shard, fixed depth,
    20-digit hashes."""
    errors: list[str] = []
    folders: set[str] = set()
    attempts: set[str] = set()
    for raw in changed:
        parsed = layout.parse_path(raw)
        if isinstance(parsed, str):
            errors.append(parsed)
            continue
        folders.add(parsed.statement)
        if parsed.attempt is not None:
            attempts.add(parsed.attempt)
    bundle = len(folders) > 1 and not attempts
    if len(folders) > 1 and not bundle:
        errors.append(f"a PR may change one folder only, found {sorted(folders)}")
    if bundle and len(folders) > MAX_BUNDLE:
        errors.append(f"a bundle may add at most {MAX_BUNDLE} statements, found {len(folders)}")
    if len(attempts) > 1:
        errors.append(f"a PR may add one attempt only, found {sorted(attempts)}")
    if len(folders) == 1:
        (h,) = folders
        if not branch.startswith(f"{h}/"):
            errors.append(f"branch must start with '{h}/' (got '{branch}')")
    elif bundle and ("/" not in branch or branch.split("/", 1)[0] not in folders):
        errors.append(f"a bundle's branch must start with '<root hash>/' (got '{branch}')")
    elif not changed:
        errors.append("no changes")
    if not folders and changed and not any("branch" in e for e in errors):
        errors.append("branch must start with '<hash>/' of the folder it changes")
    return errors


def bundle_errors(root_hash: str, members: set[str], read: Callable[[str], str]) -> list[str]:
    """Every statement in a bundle is imported by its root, directly or through other members.

    `read(h)` is a member's Statement.lean text. Imports of statements outside the bundle are
    not followed: catalog statements are reused, never part of the bundle."""
    if root_hash not in members:
        return [f"the bundle's root {root_hash} is not one of its statements"]
    seen: set[str] = set()
    stack = [root_hash]
    while stack:
        h = stack.pop()
        if h in seen:
            continue
        seen.add(h)
        for module in _imports(read(h)):
            dep = layout.module_statement(module)
            if dep in members and dep not in seen:
                stack.append(dep)
    loose = sorted(members - seen)
    if loose:
        return [
            f"not imported by the root {root_hash}, directly or through other new statements: "
            f"{', '.join(loose)} (a bundle is one statement and the new statements it uses)"
        ]
    return []


# Folders ---------------------------------------------------------------------


def prose_errors(path: Path | str, text: str) -> list[str]:
    """Lean files in theorem folders may not carry natural language."""
    errors: list[str] = []
    try:
        if strip_comments(text) != text:
            errors.append(f"{path}: comments are not allowed (statements are the statements)")
    except ToolError as err:
        errors.append(f"{path}: {err}")
    if '"' in text:
        errors.append(f"{path}: string literals are not allowed")
    return errors


def statement_file(prop: str, imports: tuple[str, ...] = ("Mathlib",)) -> tuple[str, str]:
    """The hash and Statement.lean text for `prop`, without writing anything."""
    body = f"def statement : Prop :=\n  {prop.strip()}\n"
    h = statement_hash(body)
    for imp in imports:
        if not re.fullmatch(r"[A-Za-z_][\w.«»]*", imp):
            raise ToolError(f"bad import {imp!r}")
    text = (
        "".join(f"import {imp}\n" for imp in imports)
        + f"\nnamespace {ROOT_DIR}.«{h}»\n\n{body}\nend {ROOT_DIR}.«{h}»\n"
    )
    errors = prose_errors("Statement.lean", text)
    if errors:
        raise ToolError("; ".join(errors))
    return h, text


def new_theorem(root: Path, prop: str, imports: tuple[str, ...] = ("Mathlib",)) -> str:
    h, text = statement_file(prop, imports)
    folder = layout.statement_dir(root, h)
    if folder.exists():
        raise ToolError(f"{folder} already exists: this statement is already in the repo")
    folder.mkdir(parents=True)
    (folder / "Statement.lean").write_text(text, encoding="utf-8")
    return h


def check_folder(folder: Path) -> list[str]:
    errors: list[str] = []
    stmt = folder / "Statement.lean"
    if not stmt.is_file():
        return [f"{folder}: missing Statement.lean"]
    try:
        h = statement_hash(stmt.read_text(encoding="utf-8"))
        if h != folder.name:
            errors.append(f"{folder}: folder name does not match statement hash {h}")
    except ToolError as err:
        errors.append(f"{stmt}: {err}")
    errors += safety.statement_errors(stmt, stmt.read_text(encoding="utf-8"), folder.name)
    errors += composed_errors(folder.parent.parent.parent, stmt, stmt.read_text(encoding="utf-8"))
    for f in folder.iterdir():
        if f.name == ATTEMPT_DIR and f.is_dir():
            continue
        if f.name not in ALLOWED_FILES:
            errors.append(f"{f}: only {', '.join(sorted(ALLOWED_FILES))} are allowed")
        elif f.suffix == ".lean":
            errors += prose_errors(f, f.read_text(encoding="utf-8"))
    return errors


# Atomic or composed (tools/compose.py; the elaborated check is tools/spine.py) -----------

COMPOSED_HELP = (
    "a statement that imports another statement must be composed: only ¬ ∧ ∨ → ↔ over "
    "`Theorems.«<hash>».statement`, written by `python3 tools/arginf.py compose` "
    '(CONTRIBUTING, "Atomic or composed")'
)


def _imports(text: str) -> list[str]:
    return _IMPORT_LINE_RE.findall(strip_comments(text))


def imports_of(text: str) -> list[str]:
    """The modules a Lean file imports (comments ignored)."""
    return _imports(text)


def composed_formula(text: str) -> compose.Formula | None:
    """The formula of a statement that imports other statements and is canonical composed
    text; None for every other statement."""
    try:
        if not any(m.startswith(f"{ROOT_DIR}.") for m in _imports(text)):
            return None
        return compose.parse(extract_statement(text))
    except ToolError:
        return None


def composed_errors(root: Path, stmt: Path, text: str) -> list[str]:
    """Lexical rules for statements that import other statements (scope job, no Lean)."""
    try:
        imports = _imports(text)
        body = extract_statement(text)
    except ToolError:
        return []  # reported by check_folder already
    theorem = [m for m in imports if m.startswith(f"{ROOT_DIR}.")]
    if not theorem:
        return []
    errors: list[str] = []
    if any(not m.endswith(".Statement") for m in theorem):
        errors.append(f"{stmt}: a statement may import only other statements' Statement modules")
    f = compose.parse(body)
    if f is None:
        return [*errors, f"{stmt}: {COMPOSED_HELP}"]
    parts = sorted(set(compose.leaves(f)))
    want = [layout.statement_module(x) for x in parts]
    want.sort()
    if imports != want:
        errors.append(
            f"{stmt}: imports must be exactly the Statement modules of its parts, sorted: "
            + ", ".join(want)
        )
    errors += [
        f"{stmt}: part {x} is not in the catalog"
        for x in parts
        if not layout.statement_dir(root, x).is_dir()
    ]
    return errors


def composed_formulas(root: Path) -> dict[str, compose.Formula]:
    """Every composed statement in the tree, by hash."""
    out: dict[str, compose.Formula] = {}
    for folder in layout.statement_dirs(root):
        path = folder / "Statement.lean"
        if path.is_file():
            f = composed_formula(path.read_text(encoding="utf-8"))
            if f is not None:
                out[folder.name] = f
    return out


def compose_statement(root: Path, formula: str) -> str:
    """`arginf.py compose`: write the canonical composed statement for a typed formula."""
    try:
        f = compose.parse_input(formula)
    except compose.FormulaError as err:
        raise ToolError(str(err)) from err
    parts = sorted(set(compose.leaves(f)))
    missing = [x for x in parts if not layout.statement_dir(root, x).is_dir()]
    if missing:
        raise ToolError(f"not in the catalog: {', '.join(missing)}")
    catalog = composed_formulas(root)
    errors = compose.formula_errors(f, catalog)
    if not errors:
        k = compose.key(f, catalog)
        same = sorted(x for x, g in catalog.items() if compose.key(g, catalog) == k)
        if same:
            errors.append(
                f"same statement as {', '.join(same)} up to logic: work on "
                f"{compose.STATEMENT_URL.format(same[0])} instead"
            )
    if errors:
        raise ToolError("; ".join(errors))
    return new_theorem(
        root, compose.render(f), imports=tuple(sorted(layout.statement_module(x) for x in parts))
    )


def load_curation(root: Path) -> tuple[dict[str, list[str]], list[str]]:
    """Maintainer-owned lists of hashes: which statements are featured or worked examples, and
    which the triviality probe lets through."""
    path = root / CURATION_FILE
    empty: dict[str, list[str]] = {k: [] for k in CURATION_KEYS}
    if not path.is_file():
        return empty, []
    try:
        raw: dict[str, Any] = tomllib.loads(path.read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError as err:
        return empty, [f"{CURATION_FILE}: {err}"]
    errors: list[str] = []
    out = dict(empty)
    for key, value in raw.items():
        if key not in CURATION_KEYS:
            errors.append(f"{CURATION_FILE}: unknown key {key!r}")
        elif not isinstance(value, list) or not all(
            isinstance(v, str) and HASH_RE.match(v) for v in value
        ):
            errors.append(f"{CURATION_FILE}: {key} must be a list of statement hashes")
        else:
            missing = [v for v in value if not layout.statement_dir(root, v).is_dir()]
            if missing and key not in _CURATION_FUTURE_OK:
                errors.append(f"{CURATION_FILE}: {key} lists unknown statements {missing}")
            out[key] = list(value)
    return out, errors


# Attempts ("lines"): content-addressed, possibly partial, forming a tree -------

_NS_LINE_RE = re.compile(r"(?m)^\s*(?:namespace|end)\b.*$")
_SORRY_RE = re.compile(r"\bsorry\b")


def _attempt_body(text: str) -> str:
    """Attempt.lean without comments and namespace/end boilerplate, whitespace-normalized."""
    return " ".join(_NS_LINE_RE.sub("", strip_comments(text)).split())


def attempt_hash(text: str, parent: str | None) -> str:
    material = f"parent:{parent or ''}\n{_attempt_body(text)}"
    return hashlib.sha256(material.encode("utf-8")).hexdigest()[:HASH_LEN]


def _attempt_ns(h: str, a: str) -> str:
    return layout.attempt_namespace(h, a)


def _read_attempt_meta(folder: Path) -> tuple[str | None, list[str]]:
    try:
        raw: dict[str, Any] = tomllib.loads((folder / "attempt.toml").read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as err:
        return None, [f"{folder}/attempt.toml: {err}"]
    errors: list[str] = []
    parent = raw.get("parent", "")
    if not isinstance(parent, str) or (parent and not HASH_RE.match(parent)):
        errors.append(f"{folder}/attempt.toml: parent must be empty or a hash")
        parent = ""
    if set(raw) - {"parent"}:
        errors.append(f"{folder}/attempt.toml: only `parent` is allowed")
    return (parent or None), errors


def attempt_text(h: str, a: str, code: str) -> str:
    """Attempt.lean for `code` (extra imports first, then the proof), with every import on top.

    Lean requires imports before anything else, so lemma imports carried in `code` go above the
    namespace, after the statement's own import."""
    lines = code.strip().splitlines()
    imports = [ln for ln in lines if ln.startswith("import ")]
    ns = _attempt_ns(h, a)
    # Code may step out of the attempt's namespace and back in (an imported library keeps its
    # own names): those lines always name this attempt, so sealing renames them too.
    body = "\n".join(
        _OWN_NS_LINE_RE.sub(lambda m: f"{m.group(1)} {ns}", ln)
        for ln in lines
        if not ln.startswith("import ")
    ).strip()
    head = "\n".join([f"import {layout.statement_module(h)}", *imports])
    return f"{head}\n\nnamespace {ns}\n\n{body}\n\nend {ns}\n"


def _write_attempt(folder: Path, h: str, a: str, code: str, parent: str | None) -> None:
    folder.mkdir(parents=True)
    (folder / "Attempt.lean").write_text(attempt_text(h, a, code), encoding="utf-8")
    (folder / "attempt.toml").write_text(f'parent = "{parent or ""}"\n', encoding="utf-8")


# Only the attempt's own namespace lines; the code's own `namespace`/`end` lines are kept (the hash
# ignores every namespace/end line, so this changes no existing attempt hash).
_OWN_NS_LINE_RE = re.compile(rf"^(namespace|end) {ROOT_DIR}\.«[0-9a-f]+»\.Attempt_\w+\s*$")


def _attempt_code(text: str) -> str:
    """The code between the attempt's outer namespace lines (what a continuation copies).

    Only the first `namespace` and the last `end` of the attempt's own namespace are the
    wrapper; any pair in between belongs to the code."""
    lines = [ln for ln in text.splitlines() if not ln.startswith("import ")]
    own = [i for i, ln in enumerate(lines) if _OWN_NS_LINE_RE.match(ln)]
    if len(own) >= 2:
        lines = lines[: own[0]] + lines[own[0] + 1 : own[-1]] + lines[own[-1] + 1 :]
    return "\n".join(lines).strip()


def start_attempt(root: Path, h: str, parent: str | None) -> str:
    base = layout.statement_dir(root, h)
    if not (base / "Statement.lean").is_file():
        raise ToolError(f"no statement {h}")
    if parent:
        pfile = layout.attempt_dir(root, h, parent) / "Attempt.lean"
        if not pfile.is_file():
            raise ToolError(f"no attempt {parent} on statement {h}")
        ptext = pfile.read_text(encoding="utf-8")
        imports = [ln for ln in ptext.splitlines() if ln.startswith("import ")]
        code = "\n".join(imports[1:] + ["", _attempt_code(ptext)]).strip()
    else:
        code = f"theorem proof : {ROOT_DIR}.«{h}».statement := by\n  sorry"
    a = attempt_hash(code, parent)
    if layout.attempt_dir(root, h, a).exists():
        # Identical starting point already exists: work in a draft until it is sealed.
        a = f"draft_{secrets.token_hex(4)}"
    _write_attempt(layout.attempt_dir(root, h, a), h, a, code, parent)
    return a


def seal_attempt(folder: Path) -> str:
    """Re-hash an attempt after editing it, renaming its folder and namespace."""
    h = layout.statement_of_attempt_dir(folder)
    parent, errors = _read_attempt_meta(folder)
    if errors:
        raise ToolError("; ".join(errors))
    text = (folder / "Attempt.lean").read_text(encoding="utf-8")
    extra_imports = [
        ln for ln in text.splitlines() if ln.startswith("import ") and "Statement" not in ln
    ]
    code = "\n".join(extra_imports + ["", _attempt_code(text)]).strip()
    a = attempt_hash(code, parent)
    if a == folder.name:
        return a
    target = folder.parent.parent / layout.shard(a) / a
    if target.exists():
        raise ToolError(f"attempt {a} already exists")
    _write_attempt(target, h, a, code, parent)
    for f in folder.iterdir():
        f.unlink()
    folder.rmdir()
    if not any(folder.parent.iterdir()):
        folder.parent.rmdir()  # an emptied shard
    return a


def check_attempt(folder: Path) -> list[str]:
    errors: list[str] = []
    parent, meta_errors = _read_attempt_meta(folder)
    errors += meta_errors
    f = folder / "Attempt.lean"
    if not f.is_file():
        return errors + [f"{folder}: missing Attempt.lean"]
    text = f.read_text(encoding="utf-8")
    errors += prose_errors(f, text)
    h = layout.statement_of_attempt_dir(folder)
    # root/Theorems/<ab>/<hash>/attempts/<cd>/<attempt>
    root = folder.parents[5] if len(folder.parents) > 5 else Path(".")
    errors += safety.attempt_errors(f, text, budgets.cap(budgets.load(root)[0], h))
    extra = [ln for ln in text.splitlines() if ln.startswith("import ") and "Statement" not in ln]
    code = "\n".join(extra + ["", _attempt_code(text)]).strip()
    if attempt_hash(code, parent) != folder.name:
        errors.append(f"{folder}: folder name does not match attempt hash (run `arginf.py seal`)")
    if parent and not (folder.parent.parent / layout.shard(parent) / parent).is_dir():
        errors.append(f"{folder}: parent attempt {parent} not found")
    for g in folder.iterdir():
        if g.name not in ATTEMPT_FILES:
            errors.append(f"{g}: only {', '.join(sorted(ATTEMPT_FILES))} are allowed")
    errors += _progress_errors(folder, code, parent)
    return errors


def _progress_errors(folder: Path, code: str, parent: str | None) -> list[str]:
    """A checkpoint must make progress: not the bare template, not an unchanged copy."""
    h = layout.statement_of_attempt_dir(folder)
    body = _attempt_body(code)
    template = _attempt_body(f"theorem proof : {ROOT_DIR}.«{h}».statement := by\n  sorry")
    if body == template:
        return [f"{folder}: no progress: this is the empty template (`by sorry`)"]
    if parent:
        pfile = folder.parent.parent / layout.shard(parent) / parent / "Attempt.lean"
        if pfile.is_file():
            ptext = pfile.read_text(encoding="utf-8")
            extra = [
                ln
                for ln in ptext.splitlines()
                if ln.startswith("import ") and "Statement" not in ln
            ]
            pcode = "\n".join(extra + ["", _attempt_code(ptext)]).strip()
            if _attempt_body(pcode) == body:
                return [f"{folder}: no progress: identical to its parent {parent}"]
    return []


def attempt_info(folder: Path) -> dict[str, Any]:
    parent, _ = _read_attempt_meta(folder)
    code = strip_comments((folder / "Attempt.lean").read_text(encoding="utf-8"))
    goals = len(_SORRY_RE.findall(code))
    return {
        "hash": folder.name,
        "parent": parent,
        "openGoals": goals,
        "complete": goals == 0,
        # Proof length: non-whitespace characters of the code, so formatting doesn't count.
        "size": len("".join(_attempt_body(code).split())),
        "children": [],
        "lean": (folder / "Attempt.lean").read_text(encoding="utf-8"),
    }


# Axiom audit (CI runs this after `lake build`) ---------------------------------

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_AXIOMS_RE = re.compile(r"depends on axioms: \[(.*?)\]", re.DOTALL)


def audit_source(h: str, attempt: str) -> str:
    """A Lean file that fails unless the attempt proves exactly `statement`, then lists axioms."""
    ns = layout.statement_namespace(h)
    module, proof = layout.attempt_module(h, attempt), f"{_attempt_ns(h, attempt)}.proof"
    # `no_implicit_lambda% @proof`: compare the proof's declared type with `statement` as is.
    # Without it Lean introduces implicit lambdas through the unfolded statement (into
    # `Function.Injective`'s {a₁ a₂}, say) and instantiates a different number of them on `proof`.
    check = f"example : {ns}.statement := no_implicit_lambda% @{proof}"
    return (
        f"import {module}\nimport Lean\n{check}\n"
        f"{_declared_check(module, _attempt_ns(h, attempt))}#print axioms {proof}\n"
    )


def _declared_check(module: str, namespace: str) -> str:
    """Fails unless every constant `module` declares is under `namespace` (private names by
    their written name; Lean's own module-level auxiliaries, such as `_auxLemma`s, are named
    after the module). The elaborated side of `safety.namespace_errors` (reserved names)."""
    return (
        "open Lean Elab Command in\n"
        "run_cmd do\n"
        "  let env ← getEnv\n"
        f'  let mod := "{module}".toName\n'
        f'  let ns := "{namespace}".toName\n'
        '  let some idx := env.getModuleIdx? mod | throwError "arginf: module not loaded"\n'
        "  let mut bad : Array Name := #[]\n"
        "  for (n, _) in env.constants.map₁.toList do\n"
        "    if env.getModuleIdxFor? n == some idx then\n"
        "      let user := (privateToUserName? n).getD n\n"
        "      unless ns.isPrefixOf user || mod.isPrefixOf n do\n"
        "        bad := bad.push n\n"
        "  unless bad.isEmpty do\n"
        '    throwError "arginf: declared outside the attempt namespace: '
        '{(bad.qsort Name.lt).toList.take 5}"\n'
    )


def complete_attempts(root: Path, h: str) -> list[str]:
    return [
        a.name
        for a in layout.attempt_dirs(layout.statement_dir(root, h))
        if HASH_RE.match(a.name) and (a / "Attempt.lean").is_file() and attempt_info(a)["complete"]
    ]


def parse_axioms(output: str) -> list[str]:
    if "does not depend on any axioms" in output:
        return []
    m = _AXIOMS_RE.search(output)
    if not m:
        raise ToolError(f"could not read axioms from Lean output: {output.strip()[:300]}")
    return [a.strip() for a in m.group(1).split(",") if a.strip()]


def forbidden_axioms(axioms: list[str]) -> list[str]:
    return [a for a in axioms if a not in ALLOWED_AXIOMS]


def theorem_modules(root: Path, hashes: list[str] | None = None) -> list[str]:
    """Statement and attempt modules, statements first, for these folders (default: all)."""
    folders = [f for f in layout.statement_dirs(root) if HASH_RE.match(f.name)]
    if hashes is not None:
        folders = [f for f in folders if f.name in set(hashes)]
    mods: list[str] = []
    for f in folders:
        if (f / "Statement.lean").is_file():
            mods.append(layout.statement_module(f.name))
        mods += [
            layout.attempt_module(f.name, a.name)
            for a in layout.attempt_dirs(f)
            if HASH_RE.match(a.name) and (a / "Attempt.lean").is_file()
        ]
    return mods


def kernel_check(root: Path, modules: list[str], env: dict[str, str] | None = None) -> list[str]:
    """Replay every declaration of each module in the Lean kernel, one process per module.

    `leanchecker` ships with the toolchain. It loads .olean files without running their
    initializers, so it catches declarations that reached the environment without passing the
    kernel. Run it after building and before trusting `#print axioms`. Each run imports the
    module's dependencies (Mathlib) afresh, so modules are checked one at a time to bound
    memory."""
    if not modules:
        return ["kernel re-check: no modules to check"]
    errors: list[str] = []
    for module in modules:
        cmd = ["leanchecker", module]
        if env is None:
            cmd = ["lake", "env", *cmd]
        run = subprocess.run(
            cmd, cwd=root, env=env, capture_output=True, text=True, timeout=3600, check=False
        )
        if run.returncode != 0:
            out = (run.stdout + run.stderr).strip()[:2000] or "(no output)"
            errors.append(f"kernel re-check failed for {module} (exit {run.returncode}):\n{out}")
    return errors


def audit(root: Path, h: str, attempt: str) -> list[str]:
    if not HASH_RE.match(h) or not HASH_RE.match(attempt):
        return [f"bad hash {h!r}/{attempt!r}"]
    src = root / ".lake" / f"Audit_{h}_{attempt}.lean"
    src.parent.mkdir(exist_ok=True)
    src.write_text(audit_source(h, attempt), encoding="utf-8")
    run = subprocess.run(
        ["lake", "env", "lean", str(src)],
        cwd=root,
        check=False,
        capture_output=True,
        text=True,
        timeout=1800,
    )
    output = run.stdout + run.stderr
    if run.returncode != 0:
        return [f"{h}: Lean rejected the proof:\n{output.strip()[:2000]}"]
    bad = forbidden_axioms(parse_axioms(output))
    return [f"{h}: forbidden axioms {bad}"] if bad else []


# Fast path: folders that only need Lean core compile in seconds with plain `lean` --

CORE_ROOTS = frozenset({"Init", "Std", "Lean"})
_ANY_IMPORT_RE = re.compile(r"(?m)^import\s+(\S+)\s*$")


def _module_file(root: Path, module: str) -> Path:
    """Theorems.«ab».«hash».Statement -> root/Theorems/ab/hash/Statement.lean."""
    parts = [p.strip("«»") for p in re.findall(r"«[^»]*»|[^.]+", module)]
    return root.joinpath(*parts).with_suffix(".lean")


def fast_plan(root: Path, h: str) -> list[tuple[str, Path]] | None:
    """Modules to compile, dependencies first, or None if anything needs Mathlib/CSLib."""
    targets = [layout.statement_module(h)]
    targets += [
        layout.attempt_module(h, a.name)
        for a in layout.attempt_dirs(layout.statement_dir(root, h))
        if (a / "Attempt.lean").is_file()
    ]
    order: list[tuple[str, Path]] = []
    state: dict[str, int] = {}

    def visit(module: str) -> bool:
        if state.get(module) == 2:
            return True
        if state.get(module) == 1:
            raise ToolError(f"import cycle at {module}")
        root_name = module.split(".", 1)[0]
        if root_name in CORE_ROOTS:
            return True
        if root_name != ROOT_DIR:
            return False
        path = _module_file(root, module)
        if not path.is_file():
            raise ToolError(f"missing module {module}")
        state[module] = 1
        for dep in _ANY_IMPORT_RE.findall(strip_comments(path.read_text(encoding="utf-8"))):
            if not visit(dep):
                return False
        state[module] = 2
        order.append((module, path))
        return True

    for t in targets:
        if not visit(t):
            return None
    return order


def fast_check(root: Path, h: str, attempt: str | None = None) -> list[str] | None:
    """Compile and audit with core Lean only. None means the fast path does not apply."""
    plan = fast_plan(root, h)
    if plan is None:
        return None
    out = root / ".lake" / "fast"
    out.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, "LEAN_PATH": str(out)}
    for module, path in plan:
        olean = _module_file(out, module).with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        run = subprocess.run(
            ["lean", "-R", str(root), "-o", str(olean), str(path)],
            cwd=root,
            env=env,
            check=False,
            capture_output=True,
            text=True,
            timeout=600,
        )
        if run.returncode != 0:
            return [f"{module}: {(run.stdout + run.stderr).strip()[:2000]}"]
    kernel = kernel_check(root, [m for m, _ in plan if layout.module_statement(m) == h], env)
    if kernel:
        return kernel
    # Every complete attempt in the folder is a proof, so all of them are audited.
    targets = sorted(set(complete_attempts(root, h)) | ({attempt} if attempt else set()))
    errors: list[str] = []
    for a in targets:
        src = out / f"Audit_{h}_{a}.lean"
        src.write_text(audit_source(h, a), encoding="utf-8")
        run = subprocess.run(
            ["lean", str(src)],
            cwd=root,
            env=env,
            check=False,
            capture_output=True,
            text=True,
            timeout=600,
        )
        output = run.stdout + run.stderr
        if run.returncode != 0:
            errors.append(f"{h}: Lean rejected the proof:\n{output.strip()[:2000]}")
            continue
        bad = forbidden_axioms(parse_axioms(output))
        if bad:
            errors.append(f"{h}: forbidden axioms {bad}")
    return errors


# Index (rendered by arginf.com) ------------------------------------------------


def _attempt_tree(folder: Path) -> list[dict[str, Any]]:
    nodes = {p.name: attempt_info(p) for p in layout.attempt_dirs(folder) if HASH_RE.match(p.name)}
    for n in nodes.values():
        if n["parent"] in nodes:
            nodes[n["parent"]]["children"].append(n["hash"])
    return list(nodes.values())


def statement_record(
    root: Path,
    h: str,
    curation: dict[str, list[str]] | None = None,
    srcs: sources.Sources | None = None,
) -> dict[str, Any]:
    """One statement as the index and the published data show it (dependents left empty)."""
    folder = layout.statement_dir(root, h)
    if curation is None:
        curation, _ = load_curation(root)
    if srcs is None:
        srcs, _ = sources.load(root)
    errors = check_folder(folder)
    stmt_text = (folder / "Statement.lean").read_text(encoding="utf-8")
    tree = _attempt_tree(folder)
    for a in tree:
        a["external"] = sources.external_record(srcs, a["hash"])
        a["revoked"] = sources.revoked_record(srcs, a["hash"])
    proofs = [a["hash"] for a in tree if a["complete"]]
    dep_text = stmt_text + "".join("\n" + a["lean"] for a in tree if a["complete"])
    deps = sorted({d for d in theorem_imports(dep_text) if d != h})
    return {
        "hash": h,
        "statement": extract_statement(stmt_text),
        "statementLean": stmt_text,
        "status": "proved" if proofs else "open",
        "proofs": proofs,
        "dependencies": deps,
        "dependents": [],
        "valid": not errors,
        "featured": h in curation["featured"],
        "example": h in curation["examples"],
        "source": sources.record(srcs, h),
        "uses": sorted(similar.tokens(extract_statement(stmt_text))),
        "attempts": tree,
    }


def build_index(root: Path) -> dict[str, Any]:
    curation, _ = load_curation(root)
    srcs, _ = sources.load(root)
    entries = {
        p.name: statement_record(root, p.name, curation, srcs)
        for p in layout.statement_dirs(root)
        if HASH_RE.match(p.name)
    }
    for h, e in entries.items():
        for d in e["dependencies"]:
            if d in entries:
                entries[d]["dependents"].append(h)
    for e in entries.values():
        e["dependents"].sort()
    return {"version": 2, "theorems": list(entries.values())}


def _limits_errors(root: Path) -> list[str]:
    path = root / limits.LIMITS_FILE
    return limits.parse(path.read_text(encoding="utf-8"))[1] if path.is_file() else []


def external_errors(root: Path, srcs: sources.Sources) -> list[str]:
    """An external proof (sources.toml `externals`) must be complete: it is shown as a proof."""
    errors: list[str] = []
    for a, x in srcs.externals.items():
        if not attempt_info(layout.attempt_dir(root, x.statement, a))["complete"]:
            errors.append(
                f"{sources.SOURCES_FILE}: externals.{a}: must be a complete proof (no sorry)"
            )
    return errors


def _sources_errors(root: Path) -> list[str]:
    srcs, errors = sources.load(root)
    return errors + external_errors(root, srcs) + repairs.load(root)[1] + budgets.errors(root)


def check_all(root: Path) -> list[str]:
    """Every folder and attempt, as CI checks a PR. main runs this before building."""
    errors: list[str] = _limits_errors(root) + _sources_errors(root)
    shape = layout.shape_errors(root)
    if shape:
        return errors + shape  # contents are only checked once every folder is in its shard
    for folder in layout.statement_dirs(root):
        errors += check_folder(folder)
        for att in layout.attempt_dirs(folder):
            for e in check_attempt(att):
                if "no progress" not in e:  # judged when the attempt was merged
                    errors.append(e)
    # Composed statements: refusals and same-formula pairs (two queued PRs can add both).
    return errors + compose.catalog_errors(composed_formulas(root))


# Local pre-submit (a preview of CI; CI's result is the only one that counts) -----

LINT_HELP = (
    "Lean printed something besides `declaration uses sorry`. Fix each line above "
    "(CONTRIBUTING.md, rule 8): rename unused variables to `_x`, drop tactics that do nothing, "
    "focus each goal with `·`, use `simp` where `simpa` isn't needed, and paste in the "
    "suggestion `exact?` or `simp?` printed."
)
PRESUBMIT_NOTE = (
    "This is a local preview of CI: nothing is uploaded, and CI re-runs every check from "
    "scratch on its own machine. Only CI's result decides whether your pull request merges."
)
_LEAN_VERSION_RE = re.compile(r"Lean \(version ([^,\s)]+)")


def pinned_version(toolchain: str) -> str:
    """`leanprover/lean4:v4.36.0-rc2` -> `4.36.0-rc2`."""
    return toolchain.strip().rsplit(":", 1)[-1].removeprefix("v")


def toolchain_errors(toolchain: str, lean_version_output: str | None) -> list[str]:
    """The active `lean` must be the toolchain pinned in `lean-toolchain`."""
    want = pinned_version(toolchain)
    if lean_version_output is None:
        return [f"`lean` not found: install elan, which picks the pinned toolchain ({want})"]
    m = _LEAN_VERSION_RE.search(lean_version_output)
    if not m:
        return [f"couldn't read `lean --version` output: {lean_version_output.strip()[:200]!r}"]
    if m.group(1) != want:
        return [
            f"active Lean is {m.group(1)}, but lean-toolchain pins {want}; run `elan show` here"
        ]
    return []


def _lean_version() -> str | None:
    try:
        return subprocess.run(
            ["lean", "--version"], check=True, capture_output=True, text=True, timeout=60
        ).stdout
    except (OSError, subprocess.SubprocessError):
        return None


def branch_errors(root: Path, changed: list[str], branch: str) -> list[str]:
    """CI's scope job: one folder (or one bundle), matching hash and branch, folder and safety
    checks."""
    errors = check_scope(changed, branch)
    parsed_all = [p for p in map(layout.parse_path, changed) if not isinstance(p, str)]
    members = {p.statement for p in parsed_all}
    if len(members) > 1 and all(p.kind == "statement" for p in parsed_all):
        texts: dict[str, str] = {}
        for h in members:
            path = root / layout.statement_path(h)
            texts[h] = path.read_text(encoding="utf-8") if path.is_file() else ""
        errors += bundle_errors(branch.split("/", 1)[0], members, texts.__getitem__)
    for c in changed:
        parsed = layout.parse_path(c)
        if isinstance(parsed, str):
            continue
        if layout.statement_dir(root, parsed.statement).is_dir():
            errors += check_folder(layout.statement_dir(root, parsed.statement))
            if c == layout.statement_path(parsed.statement):
                errors += compose.catalog_errors(composed_formulas(root), only={parsed.statement})
        if parsed.attempt is not None:
            att = layout.attempt_dir(root, parsed.statement, parsed.attempt)
            if att.is_dir():
                errors += check_attempt(att)
    if any(c == CURATION_FILE for c in changed):
        errors += load_curation(root)[1]
    if any(c == limits.LIMITS_FILE for c in changed):
        errors += _limits_errors(root)
    if any(c == sources.SOURCES_FILE for c in changed):
        errors += _sources_errors(root)
    return list(dict.fromkeys(errors))


def full_check(root: Path, h: str) -> list[str]:
    """CI's full path: `lake build`, kernel re-check, then the proof audit."""
    run = subprocess.run(["lake", "build"], cwd=root, check=False, capture_output=True, text=True)
    if run.returncode != 0:
        return [f"lake build failed:\n{(run.stdout + run.stderr).strip()[-2000:]}"]
    errors = kernel_check(root, theorem_modules(root, [h]))
    if errors:
        return errors
    return [e for a in complete_attempts(root, h) for e in audit(root, h, a)]


def lint_submission(root: Path, h: str, attempt: str | None) -> list[str]:
    """CI's proof lint (tools/proof_lint.py) on the one file a PR adds, after it compiled.

    Core-only folders reuse the fast path's outputs; anything else runs after `lake build`."""
    path = proof_lint.target(root, h, attempt)
    if not path.is_file():
        return [f"nothing to lint: {path.relative_to(root).as_posix()} does not exist"]
    return proof_lint.lint_file(root, path, core=fast_plan(root, h) is not None)


def lint_canary(root: Path, hashes: list[str]) -> list[str]:
    """The lint canary alone, for builds with no new file (toolchain, Mathlib or linter changes).

    Uses the imports of the first statement that needs Mathlib, so Mathlib's linters are
    checked too; core only if none does. Call it after those statements were built."""
    if not hashes:
        return ["lint canary: no statements were built"]
    paths = {h: layout.statement_dir(root, h) / "Statement.lean" for h in hashes}
    for h in hashes:
        if fast_plan(root, h) is None:
            return proof_lint.canary(root, paths[h], core=False)
    return proof_lint.canary(root, paths[hashes[0]], core=True)


FastCheck = Callable[[Path, str, str | None], list[str] | None]
# (root, statement, compiled by the fast path?) -> errors; tools/fingerprint.py.
DupeCheck = Callable[[Path, str, bool], list[str]]
ReuseCheck = Callable[[Path, str, str, bool], list[str]]
FullCheck = Callable[[Path, str], list[str]]
LintCheck = Callable[[Path, str, str | None], list[str]]


def presubmit(
    root: Path,
    changed: list[str],
    branch: str,
    lean_version_output: str | None,
    fast: FastCheck,
    full: FullCheck,
    lint: LintCheck,
    dupes: DupeCheck | None = None,
    reuse: ReuseCheck | None = None,
) -> list[str]:
    """Run CI's checks in CI's order, stopping before any Lean compiles if a cheap check fails.

    After the compile, kernel re-check and audit pass, a new statement is compared with the
    others for the same elaborated term (`dupes`), a proof is checked for proving a proved
    catalog statement again (`reuse`, complete attempts only), then the PR's own files (its attempt,
    checkpoint or not, else its statement, or each statement of a bundle) are linted, as in
    pr.yml."""
    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8")
    errors = toolchain_errors(toolchain, lean_version_output) + branch_errors(root, changed, branch)
    if errors:
        return errors
    h = branch.split("/", 1)[0]
    if not HASH_RE.match(h):
        return [f"branch {branch!r} isn't a theorem branch (<hash>/...)"]
    parsed = [layout.parse_path(c) for c in changed]
    attempts = sorted({p.attempt for p in parsed if not isinstance(p, str) and p.attempt})
    attempt = attempts[0] if attempts else None
    lint_attempt = attempt
    # Like CI: a checkpoint (with sorry) compiles but isn't audited as a proof.
    if attempt and _SORRY_RE.search(
        (layout.attempt_dir(root, h, attempt) / "Attempt.lean").read_text(encoding="utf-8")
    ):
        attempt = None
    result = fast(root, h, attempt)
    errors = full(root, h) if result is None else result
    # The new statements: the branch's, or every one in a bundle (the root's build covers them).
    added = sorted(
        {p.statement for p in parsed if not isinstance(p, str) and p.kind == "statement"},
        key=lambda x: (x != h, x),
    )
    if not errors and dupes is not None:
        for s in added:
            errors += dupes(root, s, result is not None)
    if not errors and reuse is not None and attempt is not None:
        errors += reuse(root, h, attempt, result is not None)
    if errors:
        return errors
    if lint_attempt is not None or not added:
        return lint(root, h, lint_attempt)
    return [e for s in added for e in lint(root, s, None)]


# CLI ---------------------------------------------------------------------------


def _similar(root: Path, targets: list[str], notice: bool) -> int:
    """`arginf.py similar`: the closest catalog statements, for reuse instead of a near copy."""
    if notice:  # CI: report only, never fails; hashes were validated by the scope check
        for line in similar.report(root, [t for t in targets if HASH_RE.match(t)]):
            print(f"::notice title=Similar statements::{line}")
        return 0
    for t in targets:
        if HASH_RE.match(t):
            if not layout.statement_dir(root, t).is_dir():
                print(f"error: no statement {t} in this checkout", file=sys.stderr)
                return 1
            found = similar.for_statement(root, t)
        elif Path(t).is_file():
            found = similar.for_file(root, Path(t))
        else:
            print(f"error: {t!r} is neither a statement hash nor a file", file=sys.stderr)
            return 1
        print(f"{t}: {'nothing close' if not found else ''}".rstrip())
        for m in found:
            print(
                f"  {m.score:.2f}  {similar.STATEMENT_URL.format(m.statement)}  "
                f"({', '.join(m.shared)})"
            )
    return 0


def _presubmit_duplicates(root: Path, h: str, fast: bool) -> list[str]:
    try:
        from tools import fingerprint
    except ImportError:  # pragma: no cover
        import fingerprint  # type: ignore[no-redef, import-not-found]
    try:
        from tools import spine
    except ImportError:  # pragma: no cover
        import spine  # type: ignore[no-redef, import-not-found]
    errors, note = fingerprint.local_duplicates(root, h, fast)
    if note:
        print(f"note: {note}", file=sys.stderr)
    # Atomic or composed, on the elaborated term (tools/spine.py), as pr.yml runs it.
    lean_path = root / ".lake" / "fast" if fast else None
    errors += spine.check(root, [h], spine.lean_classifier(root, lean_path=lean_path))
    # Not proved by one cheap tactic (tools/probe.py), as pr.yml runs it for contributor PRs.
    try:
        from tools import probe
    except ImportError:  # pragma: no cover
        import probe  # type: ignore[no-redef, import-not-found]
    mathlib = not fast and probe.uses_mathlib(root, [h])
    found, notes = probe.check(
        root, [h], mathlib, lean_path, probe.lean_runner(root), probe.allowed(root, None)
    )
    for n in notes:
        print(f"note: {n}", file=sys.stderr)
    # Not one cheap tactic away from a similar catalog statement (tools/equivalence.py).
    try:
        from tools import equivalence
    except ImportError:  # pragma: no cover
        import equivalence  # type: ignore[no-redef, import-not-found]
    ok = equivalence.allowed(root, None)
    same = equivalence.compare(root, [h], fast, probe.lean_runner(root), ok)
    if same.needs_full_path:
        print("note: a similar statement needs Mathlib: CI compares them", file=sys.stderr)
    for n in same.notes:
        print(f"note: {n}", file=sys.stderr)
    return errors + found + same.found


def _presubmit_reuse(root: Path, h: str, attempt: str, fast: bool) -> list[str]:
    """`presubmit`'s preview of the reuse check: against the statements in your checkout, with
    their fingerprints computed here (CI reads recorded ones)."""
    from tools import fingerprint, reuse  # the script puts the repo root on the path

    lean_path = root / ".lake" / "fast" if fast else None
    catalog = [d.name for d in layout.statement_dirs(root) if HASH_RE.match(d.name)]
    out = reuse.check(
        [(h, attempt)],
        catalog,
        {},
        fingerprint.lean_fingerprinter(root, lean_path=lean_path),
        None if fast else fingerprint.lake_builder(root),
        reuse.lean_claims(root, lean_path=lean_path),
        reuse.proofs(root),
    )
    if out.unavailable:
        print(
            "note: reuse check skipped: comparing needs the full build (CI runs it)",
            file=sys.stderr,
        )
        return []
    for n in out.notes:
        print(f"note: {n}", file=sys.stderr)
    return out.errors


def refactor(
    root: Path, h: str, attempt: str, fast: FastCheck, full: FullCheck, reuse: ReuseCheck
) -> int:
    """`arginf.py refactor`: build the attempt (fast path, else `lake build`), then list each
    claim in it that the catalog has already proved, with the import and proof to use instead.
    The reuse check in CI fails on exactly these; here they are only suggestions (exit 0)."""
    if not (layout.attempt_dir(root, h, attempt) / "Attempt.lean").is_file():
        print(f"error: no attempt {attempt[:40]!r} on statement {h}", file=sys.stderr)
        return 1
    result = fast(root, h, attempt)
    errors = full(root, h) if result is None else result
    if errors:
        for e in errors:
            print(f"error: {e}", file=sys.stderr)
        print("fix the build first: refactor reads the compiled attempt", file=sys.stderr)
        return 1
    found = reuse(root, h, attempt, result is not None)
    for f in found:
        print(f"reuse: {f}")
    if not found:
        print(f"nothing to reuse: attempt {attempt} proves no proved catalog statement again")
    return 0


def default_base(remotes: list[str]) -> str:
    """After `gh repo fork --clone`, origin is your fork and upstream is arginf/proofs."""
    return "upstream/main" if "upstream" in remotes else "origin/main"


def _git(*args: str) -> str:
    return subprocess.run(["git", *args], check=True, capture_output=True, text=True).stdout


def _port(root: Path, file: Path, h: str, decl: str, parent: str | None) -> int:
    try:  # lazily: port imports the importer, which imports this module
        from tools import port
    except ImportError:  # pragma: no cover
        import port  # type: ignore[no-redef, import-not-found]
    r = port.port_file(root, h, file.read_text(encoding="utf-8"), decl, parent)
    print(r.attempt)
    for n in r.notes:
        print(f"note: {n}", file=sys.stderr)
    for e in r.errors:
        print(f"error: {e}", file=sys.stderr)
    path = layout.attempt_path(h, r.attempt)
    if r.errors:
        print(f"next: fix {path}, `arginf.py seal` it, then `arginf.py presubmit`", file=sys.stderr)
        return 1
    print(f"next: git switch -c {h}/{r.attempt}, then `arginf.py presubmit`", file=sys.stderr)
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="arginf")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p_hash = sub.add_parser("hash", help="print the hash of a Statement.lean")
    p_hash.add_argument("file", type=Path)
    p_new = sub.add_parser("new", help="create Theorems/<hash>/ for a new statement")
    p_new.add_argument("prop", help="the Lean Prop, e.g. '∀ n : Nat, n + 0 = n'")
    p_new.add_argument("--import", dest="imports", action="append", default=None)
    p_compose = sub.add_parser(
        "compose", help="create a composed statement: logic over statements in the catalog"
    )
    p_compose.add_argument(
        "formula", help="e.g. '~<hash> -> <hash>' or '<hash> & (<hash> | <hash>)'"
    )
    p_similar = sub.add_parser(
        "similar", help="catalog statements close to a statement hash or a draft .lean file"
    )
    p_similar.add_argument("targets", nargs="+", help="statement hashes or Statement.lean files")
    p_similar.add_argument(
        "--notice", action="store_true", help="CI: one ::notice:: line per new statement"
    )
    p_refactor = sub.add_parser(
        "refactor", help="build an attempt and show proved catalog statements it can import"
    )
    p_refactor.add_argument("hash")
    p_refactor.add_argument("attempt")
    p_check = sub.add_parser("check", help="run the PR scope and folder checks locally")
    p_check.add_argument("--base", default=None, help="default: upstream/main if present")
    p_check.add_argument("--branch", default=None)
    p_pre = sub.add_parser(
        "presubmit",
        help="run CI's checks locally before you push (a preview: " + PRESUBMIT_NOTE + ")",
        description=PRESUBMIT_NOTE,
    )
    p_pre.add_argument("--base", default=None, help="default: upstream/main if present")
    sub.add_parser("index", help="print index.json for the site")
    p_att = sub.add_parser("attempt", help="start a new attempt, optionally continuing another")
    p_att.add_argument("theorem")
    p_att.add_argument("--from", dest="parent", default=None, help="attempt hash to continue")
    p_port = sub.add_parser(
        "port", help="turn a Lean file that compiles for you into an attempt on a statement"
    )
    p_port.add_argument("file", type=Path, help="your .lean file")
    p_port.add_argument("theorem", help="the statement hash it proves")
    p_port.add_argument("--decl", required=True, help="the declaration that proves it")
    p_port.add_argument("--from", dest="parent", default=None, help="attempt hash to continue")
    p_seal = sub.add_parser("seal", help="re-hash an edited attempt folder")
    p_seal.add_argument("folder", type=Path)
    p_fast = sub.add_parser("fast", help="compile + audit a core-only folder without Mathlib")
    p_fast.add_argument("theorem")
    p_fast.add_argument("--attempt", default=None)
    p_lint = sub.add_parser(
        "lint", help="lint the file a PR adds (after it compiled): no warnings but sorry"
    )
    p_lint.add_argument("theorem")
    p_lint.add_argument("--attempt", default=None, help="lint this attempt, not the statement")
    p_canary = sub.add_parser("lint-canary", help="check the linters fire (after a build)")
    p_canary.add_argument("hashes", nargs="+", help="statements that were built")
    p_kernel = sub.add_parser("kernel", help="replay modules in the kernel (after `lake build`)")
    p_kernel.add_argument("hashes", nargs="*", help="statements to check (default: all)")
    sub.add_parser("check-all", help="folder, attempt and safety checks for every folder")
    p_path = sub.add_parser("path", help="print the folder of a statement or attempt")
    p_path.add_argument("theorem")
    p_path.add_argument("attempt", nargs="?", default=None)
    p_audit = sub.add_parser("audit", help="check proofs and axioms (needs `lake build` first)")
    p_audit.add_argument("hashes", nargs="*", help="statements to audit (default: all)")
    args = parser.parse_args(argv)
    root = Path.cwd()
    try:
        if args.cmd == "hash":
            print(statement_hash(args.file.read_text(encoding="utf-8")))
        elif args.cmd == "new":
            h = new_theorem(root, args.prop, tuple(args.imports or ["Mathlib"]))
            print(h)
            folder = layout.statement_dir(Path("."), h).as_posix()
            print(f"next: git switch -c {h}/statement && git add {folder}", file=sys.stderr)
        elif args.cmd == "compose":
            h = compose_statement(root, args.formula)
            print(h)
            folder = layout.statement_dir(Path("."), h).as_posix()
            print(f"next: git switch -c {h}/statement && git add {folder}", file=sys.stderr)
        elif args.cmd == "similar":
            return _similar(root, args.targets, args.notice)
        elif args.cmd == "refactor":
            if not HASH_RE.match(args.hash):
                print(f"error: {args.hash[:40]!r} is not a statement hash", file=sys.stderr)
                return 1
            return refactor(root, args.hash, args.attempt, fast_check, full_check, _presubmit_reuse)
        elif args.cmd == "check":
            branch = args.branch or _git("rev-parse", "--abbrev-ref", "HEAD").strip()
            base = args.base or default_base(_git("remote").split())
            print(f"checking against {base}", file=sys.stderr)
            changed = _git("diff", "--name-only", f"{base}...HEAD").split()
            errors = branch_errors(root, changed, branch)
            for e in errors:
                print(f"error: {e}", file=sys.stderr)
            if errors:
                return 1
            print("ok")
        elif args.cmd == "presubmit":
            branch = _git("rev-parse", "--abbrev-ref", "HEAD").strip()
            base = args.base or default_base(_git("remote").split())
            print(f"checking against {base}", file=sys.stderr)
            changed = _git("diff", "--name-only", f"{base}...HEAD").split()
            errors = presubmit(
                root,
                changed,
                branch,
                _lean_version(),
                fast_check,
                full_check,
                lint_submission,
                _presubmit_duplicates,
                _presubmit_reuse,
            )
            for e in errors:
                print(f"error: {e}", file=sys.stderr)
            print(PRESUBMIT_NOTE, file=sys.stderr)
            if errors:
                return 1
            print("ok: the same checks CI runs passed locally")
        elif args.cmd == "attempt":
            a = start_attempt(root, args.theorem, args.parent)
            print(a)
            print(
                f"next: edit {layout.attempt_path(args.theorem, a)}, then `arginf.py seal` it",
                file=sys.stderr,
            )
        elif args.cmd == "port":
            return _port(root, args.file, args.theorem, args.decl, args.parent)
        elif args.cmd == "seal":
            print(seal_attempt(args.folder))
        elif args.cmd == "fast":
            result = fast_check(root, args.theorem, args.attempt)
            if result is None:
                print("needs-full-build")
                return 3
            for e in result:
                print(f"error: {e}", file=sys.stderr)
            if result:
                return 1
            print("ok: compiled and audited with Lean core only")
        elif args.cmd == "lint":
            for x in (args.theorem, args.attempt):
                if x is not None and not HASH_RE.match(x):
                    raise ToolError(f"{x!r} is not a {HASH_LEN}-digit hash")
            errors = lint_submission(root, args.theorem, args.attempt)
            for e in errors:
                print(f"error: {e}", file=sys.stderr)
            if errors:
                print(LINT_HELP, file=sys.stderr)
                return 1
            print("ok: no warnings (sorry aside)")
        elif args.cmd == "lint-canary":
            bad = [x for x in args.hashes if not HASH_RE.match(x)]
            if bad:
                raise ToolError(f"{bad[0]!r} is not a {HASH_LEN}-digit hash")
            errors = lint_canary(root, args.hashes)
            for e in errors:
                print(f"error: {e}", file=sys.stderr)
            if errors:
                return 1
            print("ok: every linter fired on the canary")
        elif args.cmd == "audit":
            hashes = args.hashes or [
                p.name for p in layout.statement_dirs(root) if HASH_RE.match(p.name)
            ]
            pairs = [(h, a) for h in hashes for a in complete_attempts(root, h)]
            errors = [e for h, a in pairs for e in audit(root, h, a)]
            for e in errors:
                print(f"error: {e}", file=sys.stderr)
            if errors:
                return 1
            print(f"ok: {len(pairs)} proof(s) use only {sorted(ALLOWED_AXIOMS)}")
        elif args.cmd == "kernel":
            errors = kernel_check(root, theorem_modules(root, args.hashes or None))
            for e in errors:
                print(f"error: {e}", file=sys.stderr)
            if errors:
                return 1
            print("ok: kernel re-check passed")
        elif args.cmd == "path":
            for x in (args.theorem, args.attempt):
                if x is not None and not HASH_RE.match(x):
                    raise ToolError(f"{x!r} is not a {HASH_LEN}-digit hash")
            d = (
                layout.attempt_dir(Path("."), args.theorem, args.attempt)
                if args.attempt
                else layout.statement_dir(Path("."), args.theorem)
            )
            print(d.as_posix())
        elif args.cmd == "check-all":
            errors = check_all(root)
            for e in errors:
                print(f"error: {e}", file=sys.stderr)
            if errors:
                return 1
            print("ok")
        elif args.cmd == "index":
            json.dump(build_index(root), sys.stdout, ensure_ascii=False, indent=1)
            print()
    except ToolError as err:
        print(f"error: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
