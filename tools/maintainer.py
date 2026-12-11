"""Which PRs skip the one-folder scope check in pr.yml (Python 3.11+, stdlib only).

`maintainer`: a branch named infra/* in this repository whose author has write access or more.
`dependabot`: GitHub's dependabot[bot] (type Bot) on its own dependabot/* branch in this
repository, changing nothing under Theorems/. `import`: the arginf app's bot on an
infra/import-* branch here, changing only Theorems/, sources.toml and NOTICE (its multi-folder
import is checked by the plan and check-all like a maintainer change). `promote`: the same bot
on an infra/promote-* branch here, changing only Theorems/ (tools/promote.py). `refuse`:
Dependabot touching Theorems/, or the bot touching anything else. `contributor`: everyone
else, checked by `arginf.py check`.

This is convenience, not enforcement: pr.yml runs the PR's own copy of this file. The `guard`
check (tools/guard.py, run from main) is what keeps non-maintainers out of everything but
Theorems/, and the same two exemptions live there.
"""

from __future__ import annotations

import argparse
import sys

from tools.guard import (
    IMPORT_BOT,
    IMPORT_BRANCH,
    IMPORT_FILES,
    MAINTAINER_ROLES,
    PREFIX,
    PROMOTE_BRANCH,
    TRUSTED_BOTS,
)


def classify(
    author: str,
    author_type: str,
    head_ref: str,
    same_repo: bool,
    permission: str,
    changed: list[str],
) -> str:
    if same_repo and head_ref.startswith("infra/") and permission in MAINTAINER_ROLES:
        return "maintainer"
    if (
        author in TRUSTED_BOTS
        and author_type == "Bot"
        and same_repo
        and head_ref.startswith("dependabot/")
    ):
        if any(p == PREFIX.rstrip("/") or p.startswith(PREFIX) for p in changed):
            return "refuse"
        return "dependabot"
    if (
        author == IMPORT_BOT
        and author_type == "Bot"
        and same_repo
        and head_ref.startswith(IMPORT_BRANCH)
    ):
        ok = all(p.startswith(PREFIX) or p in IMPORT_FILES for p in changed)
        return "import" if ok else "refuse"
    if (
        author == IMPORT_BOT
        and author_type == "Bot"
        and same_repo
        and head_ref.startswith(PROMOTE_BRANCH)
    ):
        return "promote" if all(p.startswith(PREFIX) for p in changed) else "refuse"
    return "contributor"


def main(argv: list[str] | None = None, changed: list[str] | None = None) -> int:
    """Prints the kind; changed files are read from stdin (`git diff --name-only`)."""
    p = argparse.ArgumentParser()
    for flag in ("--author", "--author-type", "--head-ref", "--permission"):
        p.add_argument(flag, required=True)
    p.add_argument("--same-repo", required=True, choices=["true", "false"])
    a = p.parse_args(sys.argv[1:] if argv is None else argv)
    files = changed if changed is not None else [ln for ln in sys.stdin.read().split("\n") if ln]
    print(classify(a.author, a.author_type, a.head_ref, a.same_repo == "true", a.permission, files))
    return 0


if __name__ == "__main__":
    sys.exit(main())
