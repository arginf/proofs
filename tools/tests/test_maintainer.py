"""Which PRs skip the one-folder scope check (pr.yml `scope`).

User stories: a maintainer's infra/* branch changes tooling; Dependabot bumps pinned actions
and lint tools. Both skip the one-folder rule (CI still runs the tests, the plan and Lean),
and a maintainer still merges them. Everyone else, and Dependabot touching Theorems/, is scoped.
"""

from __future__ import annotations

import unittest

from tools import maintainer

BUMP = [".github/workflows/pr.yml", "tools/lint-requirements.txt"]


def kind(**kw: object) -> str:
    args: dict[str, object] = {
        "author": "dependabot[bot]",
        "author_type": "Bot",
        "head_ref": "dependabot/pip/tools/lint-ee9f05754e",
        "same_repo": True,
        "permission": "none",
        "changed": BUMP,
    }
    args.update(kw)
    return maintainer.classify(**args)  # type: ignore[arg-type]


class ClassifyTests(unittest.TestCase):
    def test_maintainer_infra_branch(self) -> None:
        for role in ("admin", "maintain", "write"):
            got = kind(author="adam", author_type="User", head_ref="infra/x", permission=role)
            self.assertEqual(got, "maintainer", role)

    def test_maintainer_needs_infra_branch_in_this_repo(self) -> None:
        self.assertEqual(
            kind(author="adam", author_type="User", head_ref="ab12/x", permission="admin"),
            "contributor",
        )
        self.assertEqual(
            kind(
                author="adam",
                author_type="User",
                head_ref="infra/x",
                permission="admin",
                same_repo=False,
            ),
            "contributor",
        )

    def test_dependabot_bump_skips_scope(self) -> None:
        self.assertEqual(kind(), "dependabot")

    def test_dependabot_must_be_the_real_bot_on_its_own_branch_here(self) -> None:
        for change in (
            {"author_type": "User"},
            {"same_repo": False},
            {"head_ref": "infra/x"},
            {"author": "dependabot-preview[bot]"},
            {"author": "mallory"},
        ):
            with self.subTest(change=change):
                self.assertEqual(kind(**change), "contributor")

    def test_dependabot_touching_theorems_is_refused(self) -> None:
        for path in ("Theorems/ab/" + "ab" * 10 + "/Statement.lean", "Theorems/x"):
            self.assertEqual(kind(changed=[*BUMP, path]), "refuse", path)

    def test_the_import_bot_on_its_branch_is_an_import(self) -> None:
        imp = {"author": "arginf-bot[bot]", "head_ref": "infra/import-lin-1",
               "changed": ["Theorems/ab/x", "sources.toml", "NOTICE"]}  # fmt: skip
        self.assertEqual(kind(**imp), "import")
        self.assertEqual(kind(**{**imp, "changed": ["tools/x.py"]}), "refuse")
        for change in ({"author_type": "User"}, {"same_repo": False}, {"head_ref": "infra/x"},
                       {"author": "arginf-bot"}):  # fmt: skip
            with self.subTest(change=change):
                self.assertEqual(kind(**{**imp, **change}), "contributor")

    def test_contributors_are_scoped(self) -> None:
        self.assertEqual(
            kind(author="amy", author_type="User", head_ref="ab12/x", permission="read"),
            "contributor",
        )


class MainTests(unittest.TestCase):
    def test_cli(self) -> None:
        import io
        from contextlib import redirect_stdout

        argv = [
            "--author",
            "dependabot[bot]",
            "--author-type",
            "Bot",
            "--head-ref",
            "dependabot/github_actions/x",
            "--same-repo",
            "true",
            "--permission",
            "none",
        ]
        for changed, want in ((BUMP, "dependabot"), ([*BUMP, "Theorems/a"], "refuse")):
            out = io.StringIO()
            with redirect_stdout(out):
                code = maintainer.main(argv, changed=changed)
            self.assertEqual((code, out.getvalue().split()[0]), (0, want))


if __name__ == "__main__":
    unittest.main()
