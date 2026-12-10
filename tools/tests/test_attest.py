"""Attestations: a new statement's PR names its source, and every commit is signed off (DCO)."""

import subprocess
import tempfile
import unittest
from pathlib import Path

from tools import attest


class SourceTests(unittest.TestCase):
    def test_accepts_a_url_or_own_formalization(self) -> None:
        for body in (
            "Source: https://arxiv.org/abs/2101.00001",
            "Adds Goldbach.\n\nsource:   https://en.wikipedia.org/wiki/Goldbach%27s_conjecture  \n",
            "Source: own formalization",
            "Source: Own formalisation",
            "Notes first\r\nSource: https://github.com/org/repo/blob/0123/File.lean#L10\r\n",
        ):
            with self.subTest(body=body):
                self.assertEqual(attest.source_errors(body), [])

    def test_refuses_missing_or_unusable_sources(self) -> None:
        for body in (
            "",
            "No source line here.",
            "Source:",
            "Source: TBD",
            "Source: http://example.com/paper",
            "Source: javascript:alert(1)",
            "Source: https://localhost/x",
            "Source: https://exa mple.com",
            "My source: https://arxiv.org/abs/1",
            "`Source: https://arxiv.org/abs/1`",
        ):
            with self.subTest(body=body):
                errors = attest.source_errors(body)
                self.assertEqual(len(errors), 1)
                self.assertIn("Source:", errors[0])

    def test_error_never_echoes_the_description(self) -> None:
        (err,) = attest.source_errors("Source: <b>zqxjv</b>")
        self.assertNotIn("zqxjv", err)


def commit(
    message: str, email: str = "a@example.com", name: str = "Ada", parents: int = 1
) -> attest.Commit:
    return attest.Commit("c" * 40, name, email, message, parents)


class SignoffTests(unittest.TestCase):
    def test_signed_commits_pass(self) -> None:
        ok = commit("Attempt\n\nSigned-off-by: Ada <a@example.com>\n")
        upper = commit("Attempt\n\nSigned-off-by: Ada <A@Example.com>", email="a@example.com")
        self.assertEqual(attest.signoff_errors([ok, upper]), [])

    def test_unsigned_or_mismatched_commits_fail(self) -> None:
        for c in (
            commit("Attempt"),
            commit("Attempt\n\nSigned-off-by: Bob <b@example.com>"),
            commit("Attempt\n\nSigned-off-by: Ada"),
            commit("Signed-off-by: Ada <a@example.com> in the subject"),
        ):
            with self.subTest(message=c.message):
                (err,) = attest.signoff_errors([c])
                self.assertIn("cccccccccccc", err)
                self.assertIn("git commit -s", err)

    def test_merge_commits_from_the_base_are_exempt(self) -> None:
        self.assertEqual(attest.signoff_errors([commit("Merge main", parents=2)]), [])

    def test_no_commits_is_an_error(self) -> None:
        self.assertEqual(len(attest.signoff_errors([])), 1)

    def test_reads_commits_from_git(self) -> None:
        repo = Path(tempfile.mkdtemp())

        def git(*args: str) -> str:
            return subprocess.run(
                ["git", "-C", str(repo), *args], check=True, capture_output=True, text=True
            ).stdout.strip()

        git("init", "-q", "-b", "main")
        git("config", "user.name", "Ada")
        git("config", "user.email", "a@example.com")
        (repo / "f").write_text("1")
        git("add", "f")
        git("commit", "-q", "-m", "base")
        base = git("rev-parse", "HEAD")
        (repo / "f").write_text("2")
        git("commit", "-q", "-a", "-s", "-m", "signed")
        (repo / "f").write_text("3")
        git("commit", "-q", "-a", "-m", "unsigned")
        cs = attest.git_commits(repo, base)
        self.assertEqual([c.message.splitlines()[0] for c in cs], ["signed", "unsigned"])
        self.assertEqual(len(attest.signoff_errors(cs)), 1)
