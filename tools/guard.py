"""The `guard` check (Python 3.11+, stdlib only): contributors may change Theorems/ only.

Runs from main on pull_request_target (.github/workflows/guard.yml) and never checks out or
executes PR code, so a PR cannot rewrite it, unlike the `scope` job in pr.yml, which runs the
PR's own copy of the tools. It reads the PR's file list and the author's permission through
the API. Maintainers (write access or more) and Dependabot pass, and so does the import bot
on its own branches when it changes only Theorems/, sources.toml and NOTICE; everyone else
fails if any added, changed, removed or renamed path (old or new name) is outside Theorems/.
What a theorem folder may hold is `scope`'s and automerge's job; this only keeps contributors
out of the rest.
"""

from __future__ import annotations

import json
import os
import re
import sys
import urllib.error
import urllib.request
from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

from tools import https

MAINTAINER_ROLES = frozenset({"admin", "maintain", "write"})
# GitHub's own bot, opening version-bump PRs from a branch in this repo. GitHub reserves the
# [bot] logins and sets user.type itself, so none of the three can be faked by a contributor.
# Its PRs still need a maintainer's merge: automerge handles Theorems/ only.
TRUSTED_BOTS = frozenset({"dependabot[bot]"})
# The arginf GitHub App's bot, opening draft import PRs (.github/workflows/import.yml) from
# infra/import-* branches here. It may add theorem folders and update the two credit files,
# nothing else; a maintainer still reviews and merges (automerge refuses multi-folder PRs).
IMPORT_BOT = "arginf-bot[bot]"
IMPORT_BRANCH = "infra/import-"
IMPORT_FILES = frozenset({"sources.toml", "NOTICE"})
# The same bot opens draft promotion PRs (.github/workflows/promote.yml, tools/promote.py) from
# infra/promote-* branches here: theorem folders only; a maintainer reviews and merges.
PROMOTE_BRANCH = "infra/promote-"
PREFIX = "Theorems/"
MAX_PAGES = 30  # GitHub lists at most 3000 files for a PR
_SHA = re.compile(r"^[0-9a-f]{40}$")
_PR = re.compile(r"^[1-9][0-9]{0,8}$")


class NotFound(Exception):
    pass


@dataclass(frozen=True)
class Verdict:
    ok: bool
    reason: str


def inside(path: str) -> bool:
    """A file under Theorems/, with no path tricks (GitHub reports normalized paths anyway)."""
    if not path.startswith(PREFIX) or len(path) == len(PREFIX):
        return False
    return "\\" not in path and all(p not in ("", ".", "..") for p in path.split("/"))


def verdict(permission: str, files: list[dict[str, Any]], changed_files: int) -> Verdict:
    if permission in MAINTAINER_ROLES:
        return Verdict(True, f"maintainer ({permission})")
    if not files or changed_files != len(files):
        return Verdict(False, f"file list incomplete ({len(files)} of {changed_files})")
    for entry in files:
        for key in ("filename", "previous_filename"):
            if key in entry and not inside(str(entry[key])):
                # repr(): one line, escaped; the prefix keeps it from starting a workflow command.
                return Verdict(False, f"outside {PREFIX}: {str(entry[key])!r}")
    return Verdict(True, f"all {len(files)} files under {PREFIX}")


def import_verdict(files: list[dict[str, Any]], changed_files: int) -> Verdict:
    """The import bot: theorem folders plus sources.toml and NOTICE, nothing else."""
    if not files or changed_files != len(files):
        return Verdict(False, f"file list incomplete ({len(files)} of {changed_files})")
    for entry in files:
        for key in ("filename", "previous_filename"):
            if key in entry:
                name = str(entry[key])
                if not inside(name) and name not in IMPORT_FILES:
                    return Verdict(False, f"import outside {PREFIX}: {name!r}")
    return Verdict(True, f"import bot: {len(files)} files")


def promote_verdict(files: list[dict[str, Any]], changed_files: int) -> Verdict:
    """The promotion bot: theorem folders, nothing else."""
    if not files or changed_files != len(files):
        return Verdict(False, f"file list incomplete ({len(files)} of {changed_files})")
    for entry in files:
        for key in ("filename", "previous_filename"):
            if key in entry and not inside(str(entry[key])):
                return Verdict(False, f"promotion outside {PREFIX}: {str(entry[key])!r}")
    return Verdict(True, f"promotion bot: {len(files)} files")


def check(get: Callable[[str], Any], base: str, number: int, head_sha: str) -> Verdict:
    pr = get(f"{base}/pulls/{number}")
    if pr["head"]["sha"] != head_sha:
        return Verdict(False, "the PR changed while checking; the newer run decides")
    files: list[dict[str, Any]] = []
    for page in range(1, MAX_PAGES + 1):
        batch = list(get(f"{base}/pulls/{number}/files?per_page=100&page={page}"))
        files += batch
        if len(batch) < 100:
            break
    login = str(pr["user"]["login"])
    repo = base.removeprefix("https://api.github.com/repos/")
    if (
        login in TRUSTED_BOTS
        and pr["user"].get("type") == "Bot"
        and (pr["head"].get("repo") or {}).get("full_name") == repo
    ):
        return Verdict(True, f"{login} from this repository")
    if (
        login == IMPORT_BOT
        and pr["user"].get("type") == "Bot"
        and (pr["head"].get("repo") or {}).get("full_name") == repo
        and str(pr["head"].get("ref", "")).startswith(IMPORT_BRANCH)
    ):
        return import_verdict(files, int(pr["changed_files"]))
    if (
        login == IMPORT_BOT
        and pr["user"].get("type") == "Bot"
        and (pr["head"].get("repo") or {}).get("full_name") == repo
        and str(pr["head"].get("ref", "")).startswith(PROMOTE_BRANCH)
    ):
        return promote_verdict(files, int(pr["changed_files"]))
    try:
        role = str(get(f"{base}/collaborators/{login}/permission")["permission"])
    except NotFound:
        role = "none"
    return verdict(role, files, int(pr["changed_files"]))


def _get(token: str) -> Callable[[str], Any]:
    def get(url: str) -> Any:
        req = https.request(
            url,
            {
                "Accept": "application/vnd.github+json",
                "Authorization": f"Bearer {token}",
                "User-Agent": "arginf-guard",
            },
        )
        try:
            with https.urlopen(req, timeout=30) as r:
                return json.loads(r.read())
        except urllib.error.HTTPError as err:
            if err.code == 404:
                raise NotFound(url) from err
            raise

    return get


def main(argv: list[str] | None = None) -> int:
    """`guard <pr-number> <head-sha>`; env GITHUB_REPOSITORY, GH_TOKEN. Exit 1 fails the check."""
    args = argv if argv is not None else sys.argv[1:]
    if len(args) != 2 or not _PR.match(args[0]) or not _SHA.match(args[1]):
        print("usage: guard <pr-number> <head-sha>", file=sys.stderr)
        return 2
    base = f"https://api.github.com/repos/{os.environ['GITHUB_REPOSITORY']}"
    v = check(_get(os.environ["GH_TOKEN"]), base, int(args[0]), args[1])
    print(f"guard {'pass' if v.ok else 'FAIL'}: {v.reason}")
    return 0 if v.ok else 1


if __name__ == "__main__":
    sys.exit(main())
