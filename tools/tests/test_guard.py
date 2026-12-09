"""Tests for tools/guard.py: the required check a PR cannot rewrite (it runs from main)."""

from __future__ import annotations

import unittest
from typing import Any

from tools import guard

SHA = "a" * 40
OTHER = "b" * 40


def f(name: str, previous: str | None = None) -> dict[str, Any]:
    d: dict[str, Any] = {"filename": name, "status": "added"}
    if previous is not None:
        d["previous_filename"] = previous
        d["status"] = "renamed"
    return d


THEOREM = [f("Theorems/ab/" + "ab" * 10 + "/Statement.lean")]


class VerdictTests(unittest.TestCase):
    def test_contributor_inside_theorems_passes(self) -> None:
        self.assertTrue(guard.verdict("read", THEOREM, 1).ok)
        self.assertTrue(guard.verdict("none", THEOREM * 2, 2).ok)

    def test_contributor_outside_theorems_fails(self) -> None:
        for name in (
            ".github/workflows/pr.yml",
            "tools/arginf.py",
            "limits.toml",
            "README.md",
            "theorems/x.lean",  # case matters
            "Theorems",  # the folder itself is not a file inside it
            "TheoremsX/a.lean",
            "Theorems/../tools/arginf.py",
            "Theorems/a\\..\\b",
            "/Theorems/a.lean",
            "",
        ):
            with self.subTest(name=name):
                self.assertFalse(guard.verdict("triage", THEOREM + [f(name)], 2).ok)

    def test_rename_out_of_or_into_theorems_fails(self) -> None:
        self.assertFalse(guard.verdict("read", [f("Theorems/x.lean", "tools/x.py")], 1).ok)
        self.assertFalse(guard.verdict("read", [f("tools/x.py", "Theorems/x.lean")], 1).ok)
        self.assertTrue(guard.verdict("read", [f("Theorems/y.lean", "Theorems/x.lean")], 1).ok)

    def test_maintainers_pass_anything(self) -> None:
        for role in ("admin", "maintain", "write"):
            self.assertTrue(guard.verdict(role, [f("tools/arginf.py")], 1).ok)

    def test_unknown_roles_are_contributors(self) -> None:
        for role in ("", "Admin", "WRITE", "push", "owner"):
            self.assertFalse(guard.verdict(role, [f("tools/arginf.py")], 1).ok, role)

    def test_incomplete_or_empty_file_list_fails(self) -> None:
        self.assertFalse(guard.verdict("read", THEOREM, 2).ok)
        self.assertFalse(guard.verdict("read", [], 0).ok)

    def test_reason_never_starts_a_workflow_command(self) -> None:
        # File names are contributor text: the log line must not start with "::" or span lines.
        v = guard.verdict("read", [f("::add-mask::x\n::error::y")], 1)
        self.assertFalse(v.ok)
        self.assertFalse(v.reason.startswith("::"))
        self.assertNotIn("\n", v.reason)


class CheckTests(unittest.TestCase):
    base = "https://api.github.com/repos/o/r"

    def api(
        self,
        head: str = SHA,
        role: str | None = "read",
        files: list[dict[str, Any]] | None = None,
        login: str = "amy",
        user_type: str = "User",
        head_repo: str = "o/r",
        head_ref: str = "ab12/x",
    ) -> Any:
        names = THEOREM if files is None else files

        def call(url: str) -> Any:
            if url == f"{self.base}/pulls/7":
                return {
                    "head": {"sha": head, "ref": head_ref, "repo": {"full_name": head_repo}},
                    "user": {"login": login, "type": user_type},
                    "changed_files": len(names),
                }
            if url.startswith(f"{self.base}/pulls/7/files?per_page=100&page="):
                page = int(url.rsplit("=", 1)[1])
                return names[(page - 1) * 100 : page * 100]
            if url == f"{self.base}/collaborators/{login}/permission":
                if role is None:
                    raise guard.NotFound(url)
                return {"permission": role}
            raise AssertionError(url)

        return call

    def test_reads_the_pr_from_the_api(self) -> None:
        self.assertTrue(guard.check(self.api(), self.base, 7, SHA).ok)
        self.assertFalse(guard.check(self.api(files=[f("tools/x.py")]), self.base, 7, SHA).ok)
        self.assertTrue(
            guard.check(self.api(role="write", files=[f("tools/x.py")]), self.base, 7, SHA).ok
        )

    def test_not_a_collaborator_is_a_contributor(self) -> None:
        self.assertTrue(guard.check(self.api(role=None), self.base, 7, SHA).ok)
        self.assertFalse(
            guard.check(self.api(role=None, files=[f("tools/x.py")]), self.base, 7, SHA).ok
        )

    def test_dependabot_from_this_repo_passes(self) -> None:
        bump = [f(".github/workflows/pr.yml")]
        bot = {"login": "dependabot[bot]", "user_type": "Bot", "role": None, "files": bump}
        self.assertTrue(guard.check(self.api(**bot), self.base, 7, SHA).ok)  # type: ignore[arg-type]
        for change in ({"user_type": "User"}, {"head_repo": "mallory/r"}, {"login": "other[bot]"}):
            with self.subTest(change=change):
                api = self.api(**{**bot, **change})  # type: ignore[arg-type]
                self.assertFalse(guard.check(api, self.base, 7, SHA).ok)

    def test_the_import_bot_may_add_theorems_sources_and_notice_on_its_branches(self) -> None:
        files = [f("Theorems/x/a.lean"), f("sources.toml"), f("NOTICE")]
        bot = {"login": "arginf-bot[bot]", "user_type": "Bot", "role": None,
               "head_ref": "infra/import-lin-gerstenhaber-1", "files": files}  # fmt: skip
        self.assertTrue(guard.check(self.api(**bot), self.base, 7, SHA).ok)  # type: ignore[arg-type]
        for change in (
            {"user_type": "User"},
            {"head_repo": "mallory/r"},
            {"login": "other[bot]"},
            {"head_ref": "infra/x"},
            {"files": [*files, f("tools/guard.py")]},
            {"files": [f("Theorems/x/a.lean", previous="tools/x.py")]},
        ):
            with self.subTest(change=change):
                api = self.api(**{**bot, **change})  # type: ignore[arg-type]
                self.assertFalse(guard.check(api, self.base, 7, SHA).ok)

    def test_head_moved_fails(self) -> None:
        self.assertFalse(guard.check(self.api(head=OTHER), self.base, 7, SHA).ok)

    def test_pages_past_the_first(self) -> None:
        many = [f(f"Theorems/x/{i}.lean") for i in range(250)]
        self.assertTrue(guard.check(self.api(files=many), self.base, 7, SHA).ok)
        bad = many[:-1] + [f("tools/x.py")]
        self.assertFalse(guard.check(self.api(files=bad), self.base, 7, SHA).ok)


class MainTests(unittest.TestCase):
    def test_bad_arguments(self) -> None:
        for args in ([], ["7"], ["x", SHA], ["0", SHA], ["7", "abc"], ["7", SHA, "extra"]):
            self.assertEqual(guard.main(args), 2, args)


if __name__ == "__main__":
    unittest.main()
