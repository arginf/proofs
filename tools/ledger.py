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

from tools import compose, guard, https, layout

VERSION = 3  # 2 added `parts` (bundles), 3 `promotions`; older files still load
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


# Promotions (tools/promote.py, .github/workflows/promote.yml): the bot's draft PR carries this
# label and fixed body lines. A promotion is not an Entry: it uses up nobody's daily caps, and
# its credit is derived (`promotion_entries`) from who wrote the source attempt.
PROMOTION_LABEL = "arginf:promotion"


@dataclass(frozen=True, slots=True)
class Promotion:
    pr: int
    by: str  # who opened the request issue, lowercase login ("promoted by")
    source: str  # the attempt the step was in
    statement: str  # X
    attempt: str | None  # X's attempt (the step's proof, or a checkpoint), if any
    reduction: str | None  # X -> P, for a step that was still open
    reduction_attempt: str | None
    added: tuple[str, ...]  # statements this PR added (sorted): X and the reduction, if new
    merged_at: str


_BODY_LINE_RE = re.compile(
    r"^(Step-key|Promoted-by|Promoted-statement|Promoted-attempt|Reduction): (.*)$", re.M
)


def promotion_from_pr(
    number: int,
    login: str,
    user_type: str,
    head_ref: str,
    same_repo: bool,
    labels: Iterable[str],
    merged_at: str | None,
    body: str,
    filenames: list[str],
) -> Promotion | None:
    """The promotion a merged PR records, if it is the bot's own and agrees with its files."""
    labels = list(labels)
    if not (
        login == guard.IMPORT_BOT
        and user_type == "Bot"
        and same_repo
        and head_ref.startswith(guard.PROMOTE_BRANCH)
        and labels.count(PROMOTION_LABEL) == 1
        and kind_from_labels(labels) is None
        and not any(lab.startswith(LABEL_PREFIX) and lab != PROMOTION_LABEL for lab in labels)
        and merged_at is not None
        and _TIME_RE.match(merged_at)
        and filenames
    ):
        return None
    found: dict[str, list[str]] = {}
    for line in _BODY_LINE_RE.finditer(body):
        found.setdefault(line.group(1), []).append(line.group(2))
    if any(len(found.get(k, [])) != 1 for k in ("Step-key", "Promoted-by", "Promoted-statement",
                                                  "Promoted-attempt", "Reduction")):  # fmt: skip
        return None
    key, by = found["Step-key"][0], found["Promoted-by"][0]
    x, xa, red = found["Promoted-statement"][0], found["Promoted-attempt"][0], found["Reduction"][0]
    m = re.fullmatch(rf"([0-9a-f]{{{layout.HASH_LEN}}})-[0-9a-f]{{12}}", key)
    if m is None or head_ref != guard.PROMOTE_BRANCH + key or not _LOGIN_RE.match(by):
        return None
    source = m.group(1)
    c: str | None = None
    ca: str | None = None
    if red != "none":
        parts = red.split(" ")
        if len(parts) != 2:
            return None
        c, ca = parts
        if c == x:
            return None
    attempt = None if xa == "none" else xa
    hexes = [x, source, *(h for h in (attempt, c, ca) if h is not None)]
    if not all(_HEX_RE.match(h) for h in hexes):
        return None
    parsed = [layout.parse_path(f) for f in filenames]
    if any(isinstance(q, str) for q in parsed):
        return None
    ps = [q for q in parsed if not isinstance(q, str)]
    statements = {q.statement for q in ps if q.kind == "statement"}
    attempts = {(q.statement, q.attempt) for q in ps if q.kind == "attempt"}
    if not statements <= {x, c} - {None}:
        return None
    if attempt is not None and (x, attempt) not in attempts:
        return None
    if c is not None and ((c, ca) not in attempts or c not in statements):
        return None
    return Promotion(number, by, source, x, attempt, c, ca, tuple(sorted(statements)), merged_at)


def promotion_entries(entries: list[Entry], promotions: Iterable[Promotion]) -> list[Entry]:
    """Credit entries for promotions, authored by whoever wrote the source attempt.

    The new statements are theirs; X's complete attempt (a proved step) and the reduction count
    as proofs by them, so nobody earns first-proof credit for them later (and they earn none:
    the statements are theirs). Never merged into the stored entries, so caps never count them.
    Unknown source author (an external or legacy attempt): no entries."""
    author = {en.attempt: en.author for en in entries if en.attempt is not None}
    out: list[Entry] = []
    for p in promotions:
        who = author.get(p.source)
        if who is None:
            continue
        added = [h for h in p.added if h == p.statement] + [h for h in p.added if h != p.statement]
        if added:
            out.append(
                Entry(p.pr, who, "statement", added[0], None, p.merged_at, tuple(sorted(added[1:])))
            )
        if p.attempt is not None and p.reduction is None:
            out.append(Entry(p.pr, who, "proof", p.statement, p.attempt, p.merged_at))
        if p.reduction is not None and p.reduction_attempt is not None:
            out.append(Entry(p.pr, who, "proof", p.reduction, p.reduction_attempt, p.merged_at))
    return out


def merge_promotions(*lists: Iterable[Promotion]) -> list[Promotion]:
    """One per PR (the first seen wins), oldest first."""
    seen: dict[int, Promotion] = {}
    for ps in lists:
        for p in ps:
            seen.setdefault(p.pr, p)
    return sorted(seen.values(), key=lambda p: (p.merged_at, p.pr))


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


def dumps(entries: list[Entry], promotions: Iterable[Promotion] = ()) -> str:
    return json.dumps(
        {
            "version": VERSION,
            "entries": [asdict(en) for en in entries],
            "promotions": [asdict(p) for p in merge_promotions(promotions)],
        },
        indent=1,
    )


def _promotion(raw: Any) -> Promotion:
    keys = set(Promotion.__slots__)
    if not isinstance(raw, dict) or set(raw) != keys:
        raise LedgerError(f"bad promotion {raw!r}")

    def hexes(*vs: Any) -> bool:
        return all(isinstance(v, str) and bool(_HEX_RE.match(v)) for v in vs)

    def opt(v: Any) -> bool:
        return v is None or hexes(v)

    added = raw["added"]
    ok = (
        type(raw["pr"]) is int
        and raw["pr"] > 0
        and isinstance(raw["by"], str)
        and bool(_LOGIN_RE.match(raw["by"]))
        and hexes(raw["source"], raw["statement"])
        and opt(raw["attempt"])
        and opt(raw["reduction"])
        and opt(raw["reduction_attempt"])
        and (raw["reduction"] is None) == (raw["reduction_attempt"] is None)
        and isinstance(added, list)
        and hexes(*added)
        and added == sorted(set(added))
        and set(added) <= {raw["statement"], raw["reduction"]}
        and isinstance(raw["merged_at"], str)
        and bool(_TIME_RE.match(raw["merged_at"]))
    )
    if not ok:
        raise LedgerError(f"bad promotion {raw!r}")
    return Promotion(**{**raw, "added": tuple(added)})


def loads_promotions(text: str) -> list[Promotion]:
    """The promotions in a ledger file (none before version 3)."""
    try:
        data = json.loads(text)
    except json.JSONDecodeError as err:
        raise LedgerError(f"ledger is not JSON: {err}") from err
    if (
        not isinstance(data, dict)
        or type(data.get("version")) is not int
        or data["version"] not in (1, 2, VERSION)
    ):
        raise LedgerError("unknown ledger version")
    raw = data.get("promotions", [])
    if (data["version"] < 3 and "promotions" in data) or not isinstance(raw, list):
        raise LedgerError("bad promotions list")
    return merge_promotions([_promotion(r) for r in raw])


def _entry(raw: Any, version: int) -> Entry:
    keys = set(Entry.__slots__) - ({"parts"} if version == 1 else set())  # same in 2 and 3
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
    if version not in (1, 2, VERSION) or type(version) is not int:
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
    text, started = read_ledger_text(get_json, get_bytes, base, workflow)
    return loads(text), started


def read_ledger_text(
    get_json: Callable[[str], Any], get_bytes: Callable[[str], bytes], base: str, workflow: str
) -> tuple[str, str | None]:
    """`read_ledger`'s file as text (for `loads` and `loads_promotions`)."""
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
    return text, (str(started) if started else None)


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


def merged_promotions(repo: str, token: str, since: str) -> list[Promotion]:
    """Promotion PRs merged at or after `since` (`promotion_from_pr` decides what counts)."""
    out: list[Promotion] = []
    q = f"repo:{repo} is:pr is:merged label:{PROMOTION_LABEL} merged:>={since}"
    for page in range(1, 11):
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
            head = pr.get("head") or {}
            p = promotion_from_pr(
                number,
                str(pr["user"]["login"]),
                str(pr["user"].get("type", "")),
                str(head.get("ref", "")),
                (head.get("repo") or {}).get("full_name") == repo,
                [str(lab["name"]) for lab in pr.get("labels", [])],
                pr.get("merged_at"),
                str(pr.get("body") or ""),
                [str(f["filename"]) for f in files],
            )
            if p is not None:
                out.append(p)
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
    promoted: list[Promotion] = []
    text: str | None = None
    if args.previous is not None:
        text = args.previous.read_text(encoding="utf-8")
    else:
        try:
            text, _ = read_ledger_text(
                lambda url: _api(url, token),
                lambda url: download(url, token),
                f"https://api.github.com/repos/{repo}",
                LEDGER_WORKFLOW,
            )
        except (LedgerError, OSError) as err:
            print(f"no previous ledger ({err}): rebuilding from the API")
    if text is not None:
        previous, promoted = loads(text), loads_promotions(text)
    legacy = legacy_entries(Path.cwd())
    since = previous[-1].merged_at if previous else "2026-11-01T00:00:00Z"
    if promoted:
        since = min(since, promoted[-1].merged_at)
    fresh = merged_since(repo, token, since)
    entries = merge(previous, legacy, fresh)
    promotions = merge_promotions(promoted, merged_promotions(repo, token, since))
    args.out.write_text(dumps(entries, promotions) + "\n", encoding="utf-8")
    print(f"ledger: {len(entries)} entries, {len(promotions)} promotions (since {since})")
    credit = entries + promotion_entries(entries, promotions)
    for flag in collusion(credit):
        print(f"::warning::{flag.describe()}")
    if args.announce:
        _announce(Path.cwd(), repo, token, previous, entries, credit)
    return 0


def _announce(
    root: Path,
    repo: str,
    token: str,
    previous: list[Entry],
    entries: list[Entry],
    credit: list[Entry],
) -> None:
    """Update each newly merged PR's status comment with its outcome and badges."""
    from tools import announce, arginf

    info: dict[str, tuple[int, int]] = {}
    for s in layout.statement_dirs(root):
        for a in layout.attempt_dirs(s):
            i = arginf.attempt_info(a)
            info[a.name] = (int(i["size"]), int(i["openGoals"]))
    externals = external_proofs(root, git_added(root))
    settled = settled_statements(credit, externals, arginf.composed_formulas(root))
    now = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
    base = f"https://api.github.com/repos/{repo}"
    for en in announce.to_announce(previous, entries, now):
        announce.upsert(
            lambda method, url, body=None: _call(method, url, token, body),
            base,
            en.pr,
            announce.merged_body(en, credit, info, externals, settled),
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
