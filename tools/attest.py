#!/usr/bin/env python3
"""Attestations a pull request makes (Python 3.11+, standard library only).

- **Source.** A PR that adds a statement names where it came from, on a line of its description:
  `Source: <https URL>` (the paper, library file or problem list it formalizes) or
  `Source: own formalization`. Automerge holds a new statement without one (tools/automerge.py);
  a maintainer turns the link into a citation in sources.toml.
- **Sign-off (DCO).** Every commit carries `Signed-off-by: Name <email>` matching its author, the
  contributor's statement that they may submit it under Apache-2.0
  (https://developercertificate.org). `git commit -s` adds it. Merge commits are exempt.

Neither is proof of anything: they are declarations a contributor can be held to (Code of
Conduct). Errors never echo the description, which is untrusted text.

    python3 -m tools.attest signoff --base <sha>
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import urllib.parse
from dataclasses import dataclass
from pathlib import Path

SOURCE_HELP = (
    "say where this statement comes from: add a line `Source: <https link>` (the paper, "
    "library file or problem list it formalizes) or `Source: own formalization` to the PR "
    "description, then push again or ask a maintainer"
)
SIGNOFF_HELP = (
    "sign off every commit (`git commit -s`, or `git commit --amend -s --no-edit` for the last "
    "one): CONTRIBUTING.md, Sign-off"
)
_SOURCE_LINE = re.compile(r"^[ \t]*source:[ \t]*(?P<value>\S.*?)[ \t]*\r?$", re.I | re.M)
_OWN = re.compile(r"own formali[sz]ation", re.I)
_HOST = re.compile(r"^(?=.{4,253}$)([a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+[a-z]{2,63}$")
_SIGNOFF = re.compile(r"^Signed-off-by: (?P<name>[^<>\n]+?) <(?P<email>[^<>\s]+)>[ \t]*$", re.M)


def _valid_source(value: str) -> bool:
    if _OWN.fullmatch(value):
        return True
    if any(c.isspace() for c in value):
        return False
    try:
        url = urllib.parse.urlsplit(value)
    except ValueError:
        return False
    return url.scheme == "https" and _HOST.match(url.hostname or "") is not None


def source_errors(body: str) -> list[str]:
    """[] when some line of the description is a usable `Source:` line."""
    if any(_valid_source(m.group("value")) for m in _SOURCE_LINE.finditer(body)):
        return []
    return [f"no usable `Source:` line in the PR description: {SOURCE_HELP}"]


@dataclass(frozen=True, slots=True)
class Commit:
    sha: str
    author_name: str
    author_email: str
    message: str
    parents: int


def signoff_errors(commits: list[Commit]) -> list[str]:
    """One error per commit without a sign-off by its own author (merge commits are exempt)."""
    if not commits:
        return ["no commits to check"]
    errors: list[str] = []
    for c in commits:
        if c.parents > 1:
            continue
        lines = c.message.split("\n", 1)
        trailers = lines[1] if len(lines) > 1 else ""  # never the subject line
        emails = {m.group("email").lower() for m in _SIGNOFF.finditer(trailers)}
        if c.author_email.lower() not in emails:
            errors.append(
                f"commit {c.sha[:12]} has no Signed-off-by for its author: {SIGNOFF_HELP}"
            )
    return errors


def git_commits(repo: Path, base: str) -> list[Commit]:
    """The commits on HEAD that `base` doesn't have, oldest first."""
    out = subprocess.run(
        [
            "git",
            "-C",
            str(repo),
            "log",
            "--reverse",
            "--format=%H%x00%an%x00%ae%x00%P%x00%B%x1e",
            f"{base}..HEAD",
        ],
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    commits: list[Commit] = []
    for raw in out.split("\x1e"):
        rec = raw.lstrip("\n")
        if not rec:
            continue
        sha, name, email, parents, message = rec.split("\x00", 4)
        commits.append(Commit(sha, name, email, message.strip(), len(parents.split())))
    return commits


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="attest")
    sub = parser.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("signoff", help="every commit since --base is signed off by its author")
    s.add_argument("--base", required=True)
    args = parser.parse_args(argv)
    errors = signoff_errors(git_commits(Path.cwd(), args.base))
    for e in errors:
        print(f"::error::{e}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
