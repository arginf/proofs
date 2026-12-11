"""The merge ledger: which automatic merges happened, by whom (Python 3.11+, stdlib only).

With the merge queue, commit titles and commit authors no longer say who contributed what, and
commit authors are set by contributors anyway. The ledger is rebuilt from GitHub's own records:
each automatically merged PR carries exactly one `arginf:<kind>` label, which only automerge
(or a maintainer) can add, and its author and merge time come from the API. Merges from before
the queue are read once from automerge's old commit titles.

Main's publish job writes ledger.json as an artifact (and a public copy for transparency).
Automerge reads the artifact of the latest successful run, never the public copy.

    python3 -m tools.ledger build --previous old.json --out ledger.json
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
from collections.abc import Callable, Iterable, Mapping
from dataclasses import asdict, dataclass
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

from tools import compose, https, layout

VERSION = 2  # 2 added `parts` (bundles); version 1 files still load
KINDS = ("statement", "checkpoint", "proof")
LABEL_PREFIX = "arginf:"
RENAME_FILE = "migrations/2026-11-hash20.json"
_LOGIN_RE = re.compile(r"^[a-z0-9](?:[a-z0-9-]{0,38})$")
_TIME_RE = re.compile(r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$")
_HEX_RE = re.compile(rf"^[0-9a-f]{{{layout.HASH_LEN}}}$")
_OLD_TITLE_RE = re.compile(
    rf"^Merge #(\d+): (statement|proof|checkpoint) "
    rf"([0-9a-f]{{{layout.HASH_LEN}}}|[0-9a-f]{{{layout.LEGACY_HASH_LEN}}}) by @([A-Za-z0-9-]+)$"
)


LEDGER_WORKFLOW = "main.yml"  # its successful runs on main upload the `ledger` artifact
LEDGER_ARTIFACT = "ledger"


class LedgerError(Exception):
    """ledger.json is missing or malformed: callers fail closed."""


@dataclass(frozen=True, slots=True)
class Entry:
    pr: int
    author: str  # GitHub login, lowercase
    kind: str  # one of KINDS
    statement: str
    attempt: str | None  # None for statements
    merged_at: str  # UTC, YYYY-MM-DDTHH:MM:SSZ
    parts: tuple[str, ...] = ()  # a bundle's other new statements (sorted); statements only

    def statements(self) -> tuple[str, ...]:
        """Every statement this entry adds (a bundle's root and parts) or works on."""
        return (self.statement, *self.parts)


def label_for(kind: str) -> str:
    if kind not in KINDS:
        raise ValueError(f"unknown kind {kind!r}")
    return LABEL_PREFIX + kind


def kind_from_labels(labels: Iterable[str]) -> str | None:
    """The kind if exactly one `arginf:<kind>` label is present, else None."""
    kinds = [lab[len(LABEL_PREFIX) :] for lab in labels if lab.startswith(LABEL_PREFIX)]
    return kinds[0] if len(kinds) == 1 and kinds[0] in KINDS else None


def entry_from_pr(
    number: int,
    login: str,
    labels: Iterable[str],
    merged_at: str | None,
    filenames: list[str],
    root: str | None = None,
) -> Entry | None:
    """An entry for a merged PR whose label and files agree, else None (never guessed).

    A statement PR may add a bundle (several Statement.lean files): one entry, its `statement`
    the root named by the branch (`root`), or the smallest hash when the branch names none."""
    kind = kind_from_labels(labels)
    if kind is None or merged_at is None or not filenames:
        return None
    parsed = [layout.parse_path(f) for f in filenames]
    if any(isinstance(p, str) for p in parsed):
        return None
    ps = [p for p in parsed if not isinstance(p, str)]
    targets = {(p.kind, p.statement, p.attempt) for p in ps}
    if kind == "statement" and len(targets) > 1 and all(p.kind == "statement" for p in ps):
        hashes = sorted({p.statement for p in ps})
        top = root if root in hashes else hashes[0]
        rest = tuple(x for x in hashes if x != top)
        return Entry(number, login.lower(), kind, top, None, merged_at, rest)
    if len(targets) != 1:
        return None
    ((pkind, h, a),) = targets
    if (kind == "statement") != (pkind == "statement"):
        return None
    return Entry(number, login.lower(), kind, h, a, merged_at)


def from_titles(rows: list[tuple[str, str]], renames: dict[str, Any]) -> list[Entry]:
    """Entries from automerge's commit titles before the merge queue (title, commit date)."""
    statements: dict[str, str] = renames.get("statements", {})
    attempts: dict[str, str] = renames.get("attempts", {})
    attempt_statement: dict[str, str] = renames.get("attemptStatement", {})
    out: list[Entry] = []
    for title, when in rows:
        m = _OLD_TITLE_RE.match(title)
        if not m:
            continue
        pr, kind, ref, who = int(m.group(1)), m.group(2), m.group(3), m.group(4).lower()
        if kind == "statement":
            h = statements.get(ref, ref)
            if _HEX_RE.match(h):
                out.append(Entry(pr, who, kind, h, None, when))
        else:
            a = attempts.get(ref, ref)
            h2 = attempt_statement.get(a)
            if h2 and _HEX_RE.match(a):
                out.append(Entry(pr, who, kind, h2, a, when))
    return out


def merge(*lists: Iterable[Entry]) -> list[Entry]:
    """All entries, one per PR (the first seen wins), oldest first."""
    seen: dict[int, Entry] = {}
    for entries in lists:
        for en in entries:
            seen.setdefault(en.pr, en)
    return sorted(seen.values(), key=lambda en: (en.merged_at, en.pr))


def dumps(entries: list[Entry]) -> str:
    return json.dumps({"version": VERSION, "entries": [asdict(en) for en in entries]}, indent=1)


def _entry(raw: Any, version: int) -> Entry:
    keys = set(Entry.__slots__) - ({"parts"} if version == 1 else set())
    if not isinstance(raw, dict) or set(raw) != keys:
        raise LedgerError(f"bad entry {raw!r}")
    pr, author, kind, h, a, t = (raw[k] for k in Entry.__slots__ if k != "parts")
    parts = raw.get("parts", [])
    ok = (
        type(pr) is int
        and pr > 0
        and isinstance(author, str)
        and _LOGIN_RE.match(author)
        and kind in KINDS
        and isinstance(h, str)
        and _HEX_RE.match(h)
        and (a is None if kind == "statement" else isinstance(a, str) and bool(_HEX_RE.match(a)))
        and isinstance(t, str)
        and _TIME_RE.match(t)
        and isinstance(parts, list)
        and all(isinstance(x, str) and _HEX_RE.match(x) for x in parts)
        and parts == sorted(set(parts))
        and h not in parts
        and (kind == "statement" or not parts)
    )
    if not ok:
        raise LedgerError(f"bad entry {raw!r}")
    return Entry(pr, author, kind, h, a, t, tuple(parts))


def loads(text: str) -> list[Entry]:
    try:
        data = json.loads(text)
    except json.JSONDecodeError as err:
        raise LedgerError(f"ledger is not JSON: {err}") from err
    version = data.get("version") if isinstance(data, dict) else None
    if version not in (1, VERSION) or type(version) is not int:
        raise LedgerError("unknown ledger version")
    entries = data.get("entries")
    if not isinstance(entries, list):
        raise LedgerError("ledger has no entries list")
    return merge([_entry(r, version) for r in entries])


@dataclass(frozen=True, slots=True)
class ExternalProof:
    """A maintainer-added proof from elsewhere (sources.toml `externals`): on arginf, uncredited."""

    statement: str
    attempt: str
    added: str  # when it reached main, UTC YYYY-MM-DDTHH:MM:SSZ; "" if unknown (counts as first)
    size: int


def utc(iso: str) -> str:
    """A git or GitHub timestamp in the ledger's format, or "" if it isn't one."""
    try:
        t = datetime.fromisoformat(iso)
    except ValueError:
        return ""
    if t.tzinfo is None or "T" not in iso:
        return ""
    return t.astimezone(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def external_landed(externals: Iterable[ExternalProof]) -> dict[str, str]:
    """Statement -> when its first external proof reached main."""
    out: dict[str, str] = {}
    for x in externals:
        out[x.statement] = min(out.get(x.statement, x.added), x.added)
    return out


def settled_statements(
    entries: Iterable[Entry],
    externals: Iterable[ExternalProof],
    formulas: Mapping[str, compose.Formula],
) -> frozenset[str]:
    """Composed statements already decided by their parts' proofs when their first proof merged.

    `formulas` holds every composed statement on main. A part counts as proved from its first
    proof (an external one without a date counts as earliest)."""
    proved: dict[str, str] = dict(external_landed(externals))
    first: dict[str, str] = {}
    for en in entries:
        if en.kind == "proof":
            first[en.statement] = min(first.get(en.statement, en.merged_at), en.merged_at)
            proved[en.statement] = min(proved.get(en.statement, en.merged_at), en.merged_at)

    def lookup(h: str) -> tuple[compose.Formula | None, str | None]:
        return formulas.get(h), proved.get(h)

    return frozenset(h for h, at in first.items() if compose.settled(h, at, lookup))


def earned(
    entries: list[Entry],
    login: str,
    externals: Iterable[ExternalProof] = (),
    settled: frozenset[str] = frozenset(),
    revoked: frozenset[str] = frozenset(),
) -> int:
    """Statements added by someone else where `login`'s proof merged first.

    Proving your own statement, or one that is already proved, earns nothing. A statement with an
    external proof is already proved from when that proof landed; credit earned before stays.
    `settled` (from `settled_statements`) earn nothing either. A `revoked` proof (attempt hashes
    from sources.toml) is skipped, so the next earliest proof of that statement is first."""
    creator: dict[str, str] = {}
    first: dict[str, Entry] = {}
    for en in sorted(entries, key=lambda x: (x.merged_at, x.pr)):
        if en.kind == "statement":
            for h in en.statements():
                creator.setdefault(h, en.author)
        elif en.kind == "proof" and en.attempt not in revoked:
            first.setdefault(en.statement, en)
    landed = external_landed(externals)
    me = login.lower()
    return sum(
        1
        for h, en in first.items()
        if en.author == me
        and creator.get(h) != me
        and h not in settled
        and not (h in landed and landed[h] <= en.merged_at)
    )


COLLUSION_MIN = 5  # first proofs of one other account's statements before a pair is flagged
COLLUSION_SHARE = 0.75  # ...and at least this share of the prover's first proofs of others'


@dataclass(frozen=True, slots=True)
class CollusionFlag:
    """`prover`'s first proofs are mostly of statements `author` added: a maintainer looks."""

    prover: str
    author: str
    count: int  # first proofs by `prover` of `author`'s statements
    total: int  # first proofs by `prover` of anyone else's statements

    def describe(self) -> str:
        return (
            f"@{self.prover} proved first {self.count} of their {self.total} proofs of others' "
            f"statements on statements @{self.author} added: check for sock-puppet accounts "
            "(CODE_OF_CONDUCT.md; revoke in sources.toml, ban in moderation)"
        )


def collusion(
    entries: list[Entry], min_count: int = COLLUSION_MIN, share: float = COLLUSION_SHARE
) -> list[CollusionFlag]:
    """Pairs of accounts where one mostly proves the other's statements. Only a signal: honest
    collaborators look the same, so a maintainer decides (never automatic)."""
    creator: dict[str, str] = {}
    first: dict[str, Entry] = {}
    for en in sorted(entries, key=lambda x: (x.merged_at, x.pr)):
        if en.kind == "statement":
            for h in en.statements():
                creator.setdefault(h, en.author)
        elif en.kind == "proof":
            first.setdefault(en.statement, en)
    pairs: dict[tuple[str, str], int] = {}
    totals: dict[str, int] = {}
    for h, en in first.items():
        who = creator.get(h)
        if who is None or who == en.author:
            continue
        pairs[(en.author, who)] = pairs.get((en.author, who), 0) + 1
        totals[en.author] = totals.get(en.author, 0) + 1
    return [
        CollusionFlag(prover, author, n, totals[prover])
        for (prover, author), n in sorted(pairs.items())
        if n >= min_count and n >= share * totals[prover]
    ]


def external_proofs(root: Path, added: Callable[[str, str], str | None]) -> list[ExternalProof]:
    """The valid external proofs in `root`'s sources.toml, with when each landed and its size.

    `added(statement, attempt)` gives the first commit time of the attempt (git or the API)."""
    from tools import arginf, sources

    srcs, _ = sources.load(root)
    out: list[ExternalProof] = []
    for a, x in sorted(srcs.externals.items()):
        info = arginf.attempt_info(layout.attempt_dir(root, x.statement, a))
        out.append(
            ExternalProof(x.statement, a, utc(added(x.statement, a) or ""), int(info["size"]))
        )
    return out


def revoked_attempts(root: Path) -> frozenset[str]:
    """Attempts whose 💡 and credit a maintainer revoked (sources.toml `revoked`, valid only)."""
    from tools import sources

    return frozenset(sources.load(root)[0].revoked)


def git_added(root: Path) -> Callable[[str, str], str | None]:
    """When an attempt file was first committed, from git (needs full history)."""

    def run(h: str, a: str) -> str | None:
        out = subprocess.run(
            ["git", "log", "--diff-filter=A", "--format=%cI", "--", layout.attempt_path(h, a)],
            cwd=root, capture_output=True, text=True, check=False,
        ).stdout.split()  # fmt: skip
        return out[-1] if out else None

    return run


def api_added(get: Callable[[str], Any], base: str) -> Callable[[str, str], str | None]:
    """When an attempt file was first committed on main, from the commits API.

    Attempt folders are named by their content's hash, so a file has one or two commits. A failed
    request gives None, so a lookup error never blocks a merge; it only withholds credit."""

    def run(h: str, a: str) -> str | None:
        path = urllib.parse.quote(layout.attempt_path(h, a), safe="")
        oldest: str | None = None
        for page in range(1, 11):
            try:
                batch = get(f"{base}/commits?sha=main&path={path}&per_page=100&page={page}")
            except (OSError, ValueError):
                return None  # unknown: the external proof counts as first (no credit)
            if not isinstance(batch, list):
                return None
            for c in batch:
                date = c.get("commit", {}).get("committer", {}).get("date")
                if isinstance(date, str):
                    oldest = date
            if len(batch) < 100:
                break
        return oldest

    return run


def recent(entries: list[Entry], login: str, kind: str, since: str) -> int:
    """Merges of `kind` by `login` at or after `since` (same timestamp format)."""
    me = login.lower()
    return sum(1 for en in entries if en.author == me and en.kind == kind and en.merged_at >= since)


# Reading and building through the API ----------------------------------------------------------


def read_ledger(
    get_json: Callable[[str], Any], get_bytes: Callable[[str], bytes], base: str, workflow: str
) -> tuple[list[Entry], str | None]:
    """The ledger from the latest successful run of `workflow` on main, and when that run started.

    Read through the Actions API, never from the public copy (a CDN may serve it stale)."""
    import io
    import zipfile

    runs = get_json(
        f"{base}/actions/workflows/{workflow}/runs?branch=main&status=success&per_page=1"
    ).get("workflow_runs", [])
    if not runs:
        raise LedgerError(f"no successful {workflow} run on main")
    run = runs[0]
    arts = get_json(f"{base}/actions/runs/{run['id']}/artifacts?per_page=100").get("artifacts", [])
    art = [a for a in arts if a.get("name") == LEDGER_ARTIFACT and not a.get("expired")]
    if len(art) != 1:
        raise LedgerError(f"run {run['id']} has no {LEDGER_ARTIFACT} artifact")
    with zipfile.ZipFile(io.BytesIO(get_bytes(str(art[0]["archive_download_url"])))) as z:
        text = z.read("ledger.json").decode("utf-8")
    started = run.get("run_started_at") or run.get("created_at")
    return loads(text), (str(started) if started else None)


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args: Any, **kwargs: Any) -> None:
        return None


def download(url: str, token: str) -> bytes:
    """An artifact zip: GitHub answers with a redirect to storage, which must not get our token."""
    req = https.request(url, {"Authorization": f"Bearer {token}", "User-Agent": "arginf-automerge"})
    opener = urllib.request.build_opener(_NoRedirect)
    try:
        with https.urlopen(req, timeout=30, opener=opener) as r:
            return bytes(r.read())
    except urllib.error.HTTPError as err:
        location = err.headers.get("Location") if err.code in (301, 302, 303, 307, 308) else None
        if not location or not location.startswith("https://"):
            raise
    with https.urlopen(location, timeout=60) as r:
        return bytes(r.read())


def _api(url: str, token: str) -> Any:
    req = https.request(
        url,
        {
            "Accept": "application/vnd.github+json",
            "Authorization": f"Bearer {token}",
            "User-Agent": "arginf-ledger",
        },
    )
    with https.urlopen(req, timeout=30) as r:
        return json.loads(r.read())


def merged_since(repo: str, token: str, since: str) -> list[Entry]:
    """Labelled PRs merged at or after `since`, with their files (paginated, capped)."""
    out: list[Entry] = []
    for kind in KINDS:
        q = f"repo:{repo} is:pr is:merged label:{label_for(kind)} merged:>={since}"
        for page in range(1, 11):  # search returns at most 1,000 results
            url = "https://api.github.com/search/issues?" + urllib.parse.urlencode(
                {"q": q, "per_page": 100, "page": page, "sort": "updated", "order": "asc"}
            )
            items = _api(url, token)["items"]
            for it in items:
                number = int(it["number"])
                pr = _api(f"https://api.github.com/repos/{repo}/pulls/{number}", token)
                files = _api(
                    f"https://api.github.com/repos/{repo}/pulls/{number}/files?per_page=100", token
                )
                if int(pr.get("changed_files", -1)) != len(files):
                    continue  # never attribute from a truncated file list
                en = entry_from_pr(
                    number,
                    str(pr["user"]["login"]),
                    [str(lab["name"]) for lab in pr.get("labels", [])],
                    pr.get("merged_at"),
                    [str(f["filename"]) for f in files],
                    root=str(pr.get("head", {}).get("ref", "")).split("/", 1)[0],
                )
                if en is not None:
                    out.append(en)
            if len(items) < 100:
                break
    return out


def legacy_entries(root: Path) -> list[Entry]:
    log = subprocess.run(
        ["git", "log", "--first-parent", "--reverse", "--format=%s%x09%cI", "HEAD"],
        cwd=root,
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    rows: list[tuple[str, str]] = []
    for line in log.splitlines():
        title, _, when = line.rpartition("\t")
        rows.append((title, _utc(when)))
    path = root / RENAME_FILE
    renames = json.loads(path.read_text(encoding="utf-8")) if path.is_file() else {}
    return from_titles(rows, renames)


def _utc(iso: str) -> str:
    return datetime.fromisoformat(iso).astimezone(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="ledger")
    sub = parser.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build", help="previous ledger + legacy titles + PRs merged since")
    b.add_argument("--previous", type=Path, default=None, help="default: the latest artifact")
    b.add_argument("--out", type=Path, required=True)
    b.add_argument("--announce", action="store_true", help="update newly merged PRs' comments")
    args = parser.parse_args(argv)
    repo, token = os.environ["GITHUB_REPOSITORY"], os.environ["GH_TOKEN"]
    previous: list[Entry] = []
    if args.previous is not None:
        previous = loads(args.previous.read_text(encoding="utf-8"))
    else:
        try:
            previous, _ = read_ledger(
                lambda url: _api(url, token),
                lambda url: download(url, token),
                f"https://api.github.com/repos/{repo}",
                LEDGER_WORKFLOW,
            )
        except (LedgerError, OSError) as err:
            print(f"no previous ledger ({err}): rebuilding from the API")
    legacy = legacy_entries(Path.cwd())
    since = previous[-1].merged_at if previous else "2026-11-01T00:00:00Z"
    fresh = merged_since(repo, token, since)
    entries = merge(previous, legacy, fresh)
    args.out.write_text(dumps(entries) + "\n", encoding="utf-8")
    print(f"ledger: {len(entries)} entries ({len(fresh)} fetched since {since})")
    for flag in collusion(entries):
        print(f"::warning::{flag.describe()}")
    if args.announce:
        _announce(Path.cwd(), repo, token, previous, entries)
    return 0


def _announce(
    root: Path, repo: str, token: str, previous: list[Entry], entries: list[Entry]
) -> None:
    """Update each newly merged PR's status comment with its outcome and badges."""
    from tools import announce, arginf

    info: dict[str, tuple[int, int]] = {}
    for s in layout.statement_dirs(root):
        for a in layout.attempt_dirs(s):
            i = arginf.attempt_info(a)
            info[a.name] = (int(i["size"]), int(i["openGoals"]))
    externals = external_proofs(root, git_added(root))
    settled = settled_statements(entries, externals, arginf.composed_formulas(root))
    now = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
    base = f"https://api.github.com/repos/{repo}"
    for en in announce.to_announce(previous, entries, now):
        announce.upsert(
            lambda method, url, body=None: _call(method, url, token, body),
            base,
            en.pr,
            announce.merged_body(en, entries, info, externals, settled),
        )
        print(f"announced #{en.pr}")


def _call(method: str, url: str, token: str, body: Any = None) -> Any:
    req = https.request(
        url,
        {
            "Accept": "application/vnd.github+json",
            "Authorization": f"Bearer {token}",
            "User-Agent": "arginf-ledger",
        },
        data=json.dumps(body).encode() if body is not None else None,
        method=method,
    )
    with https.urlopen(req, timeout=30) as r:
        raw = r.read()
    return json.loads(raw) if raw else None


if __name__ == "__main__":
    sys.exit(main())
