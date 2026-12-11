"""Promoting a proof step: the issue workflow's commands (request, cap, build, comment).

User stories: anyone opens a "Promote a proof step" issue; the workflow checks the form, holds
each person to a daily number of requests, builds the promotion with our own tools, and opens a
draft PR for a maintainer on a branch named after the step, so one step has one open promotion.
Every refusal is a fixed sentence on the issue, never text the opener typed.
"""

import io
import json
import re
import tempfile
import unittest
from contextlib import redirect_stdout
from datetime import UTC, datetime, timedelta
from pathlib import Path
from typing import Any

from tools import guard, layout, maintainer, promote
from tools.tests.test_promote import LINK, PATH, TEXT, A, P, body, extract_text

NOW = datetime(2026, 12, 11, 12, 0, 0, tzinfo=UTC)
ROOT = Path(__file__).resolve().parents[2]


def issue(login: str = "amy", hours: float = 1, number: int = 1, **over: Any) -> dict[str, Any]:
    row: dict[str, Any] = {
        "number": number,
        "user": {"login": login},
        "created_at": (NOW - timedelta(hours=hours)).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "labels": [{"name": "promote"}],
    }
    row.update(over)
    return row


def run(*argv: str) -> tuple[int, str]:
    out = io.StringIO()
    with redirect_stdout(out):
        code = promote.main(list(argv))
    return code, out.getvalue()


def outputs(text: str) -> dict[str, str]:
    return dict(line.split("=", 1) for line in text.splitlines() if "=" in line)


class Repo:
    """A temporary checkout holding the fixture attempt, as main would."""

    def __init__(self, tmp: str) -> None:
        self.root = Path(tmp)
        f = self.root / PATH
        f.parent.mkdir(parents=True)
        f.write_text(TEXT, encoding="utf-8")

    def write(self, name: str, text: str) -> Path:
        f = self.root / "work" / name
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(text, encoding="utf-8")
        return f

    def refusal(self) -> dict[str, Any]:
        data: dict[str, Any] = json.loads((self.root / "work" / "refusal.json").read_text())
        return data


class RequestCommandTests(unittest.TestCase):
    def test_a_good_form_writes_the_checked_request_and_its_outputs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Repo(tmp)
            b = repo.write("body.md", body())
            out, ref = repo.root / "work" / "request.json", repo.root / "work" / "refusal.json"
            code, text = run("request", str(b), str(out), "--root", str(repo.root),
                             "--refusal", str(ref))  # fmt: skip
            self.assertEqual(code, 0)
            self.assertEqual(
                outputs(text),
                {
                    "statement": P,
                    "attempt": A,
                    "module": layout.attempt_module(P, A),
                    "namespace": layout.attempt_namespace(P, A),
                    "file": PATH,
                },
            )
            req = promote.load_request(json.loads(out.read_text(encoding="utf-8")))
            self.assertEqual(req, promote.parse_request(body()))
            self.assertFalse(ref.exists())

    def test_an_attempt_that_is_not_on_main_is_refused(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Repo(tmp)
            other = LINK.replace(A, "fe" + "0" * 18)
            b = repo.write("body.md", body(Permalink=f"{other}#L16"))
            code, _ = run("request", str(b), str(repo.root / "work" / "r.json"),
                          "--root", str(repo.root),
                          "--refusal", str(repo.root / "work" / "refusal.json"))  # fmt: skip
            self.assertEqual(code, 2)
            self.assertEqual(repo.refusal(), {"code": "not-merged", "names": []})

    def test_a_bad_form_is_refused_with_its_code(self) -> None:
        for over, want in (
            ({"Permalink": "https://example.com/x"}, "permalink"),
            ({"Source": "ftp://x"}, "source"),
            ({"Step name": "two words"}, "step-name"),
        ):
            with self.subTest(want=want), tempfile.TemporaryDirectory() as tmp:
                repo = Repo(tmp)
                b = repo.write("body.md", body(**over))
                code, _ = run("request", str(b), str(repo.root / "work" / "r.json"),
                              "--root", str(repo.root),
                              "--refusal", str(repo.root / "work" / "refusal.json"))  # fmt: skip
                self.assertEqual(code, 2)
                self.assertEqual(repo.refusal()["code"], want)

    def test_a_request_file_is_checked_again_when_loaded(self) -> None:
        good = promote.request_json(promote.parse_request(body()))
        self.assertEqual(promote.load_request(good), promote.parse_request(body()))
        bad: object
        for bad in (
            {**good, "permalink": "https://github.com/arginf/proofs/blob/x/y#L1"},
            {**good, "source": "javascript:alert(1)"},
            {**good, "step": "a b"},
            {**good, "extra": 1},
            {k: v for k, v in good.items() if k != "source"},
            [],
            {**good, "step": 3},
        ):
            with self.subTest(bad=bad), self.assertRaises(promote.PromoteError):
                promote.load_request(bad)


class CapTests(unittest.TestCase):
    def test_up_to_the_daily_number_per_person_is_allowed(self) -> None:
        mine = [issue(number=i) for i in range(1, promote.MAX_PER_PERSON + 1)]
        promote.check_cap(mine, "amy", NOW)
        with self.assertRaises(promote.PromoteError) as err:
            promote.check_cap([*mine, issue(number=99)], "AMY", NOW)
        self.assertEqual(err.exception.code, "cap")

    def test_old_requests_pull_requests_and_other_labels_do_not_count(self) -> None:
        rows = [issue(number=i) for i in range(1, promote.MAX_PER_PERSON + 1)]
        rows += [
            issue(hours=25, number=50),
            issue(number=51, pull_request={"url": "x"}),
            issue(number=52, labels=[{"name": "import"}]),
            issue(login="bob", number=53),
        ]
        promote.check_cap(rows, "amy", NOW)

    def test_everyone_together_has_a_daily_number_too(self) -> None:
        rows = [issue(login=f"u{i}", number=i) for i in range(1, promote.MAX_PER_DAY + 1)]
        promote.check_cap(rows, "amy", NOW)
        with self.assertRaises(promote.PromoteError) as err:
            promote.check_cap([*rows, issue(login="z", number=999)], "amy", NOW)
        self.assertEqual(err.exception.code, "cap")

    def test_malformed_rows_fail_closed(self) -> None:
        for bad in (
            {"number": 1},
            issue(created_at="yesterday"),
            issue(user={"login": 3}),
            issue(labels="promote"),
            "x",
        ):
            with self.subTest(bad=bad), self.assertRaises(promote.PromoteError) as err:
                promote.check_cap([bad], "amy", NOW)
            self.assertEqual(err.exception.code, "invalid")

    def test_the_command_reads_pages_of_issues(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Repo(tmp)
            rows = [issue(number=i) for i in range(1, promote.MAX_PER_PERSON + 2)]
            pages = repo.write("issues.json", json.dumps(rows[:3]) + "\n" + json.dumps(rows[3:]))
            ref = repo.root / "work" / "refusal.json"
            now = NOW.strftime("%Y-%m-%dT%H:%M:%SZ")
            old = ("--account-created", "2020-01-01T00:00:00Z", "--merged", "0")
            code, _ = run(
                "cap", str(pages), "--who", "amy", "--now", now, "--refusal", str(ref), *old
            )
            self.assertEqual((code, repo.refusal()["code"]), (2, "cap"))
            ok = repo.write("ok.json", json.dumps(rows[:2]))
            ref.unlink()
            code, _ = run("cap", str(ok), "--who", "amy", "--now", now, "--refusal", str(ref), *old)
            self.assertEqual(code, 0)
            self.assertFalse(ref.exists())


class EligibilityTests(unittest.TestCase):
    def created(self, days: float) -> str:
        return (NOW - timedelta(days=days)).strftime("%Y-%m-%dT%H:%M:%SZ")

    def test_an_older_account_or_a_merged_pr_may_ask(self) -> None:
        promote.check_eligible(self.created(promote.MIN_ACCOUNT_DAYS + 1), 0, NOW)
        promote.check_eligible(self.created(1), 1, NOW)

    def test_a_new_account_with_nothing_merged_is_refused(self) -> None:
        with self.assertRaises(promote.PromoteError) as err:
            promote.check_eligible(self.created(promote.MIN_ACCOUNT_DAYS - 1), 0, NOW)
        self.assertEqual(err.exception.code, "new-account")

    def test_malformed_inputs_fail_closed(self) -> None:
        for created, merged in (("yesterday", 5), (self.created(400), -1)):
            with self.subTest(created=created), self.assertRaises(promote.PromoteError) as err:
                promote.check_eligible(created, merged, NOW)
            self.assertEqual(err.exception.code, "invalid")

    def test_the_cap_command_checks_eligibility_first(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Repo(tmp)
            ok = repo.write("ok.json", "[]")
            ref = repo.root / "work" / "refusal.json"
            now = NOW.strftime("%Y-%m-%dT%H:%M:%SZ")
            code, _ = run("cap", str(ok), "--who", "amy", "--now", now, "--refusal", str(ref),
                          "--account-created", self.created(1), "--merged", "0")  # fmt: skip
            self.assertEqual((code, repo.refusal()["code"]), (2, "new-account"))


class BranchTests(unittest.TestCase):
    def test_one_branch_per_step_named_by_its_key(self) -> None:
        k = promote.StepKey(A, "proof", 2, "key")
        b = promote.branch(k)
        self.assertTrue(b.startswith(guard.PROMOTE_BRANCH))
        self.assertRegex(b, r"^infra/promote-[0-9a-f]{20}-[0-9a-f]{12}$")
        self.assertEqual(b, promote.branch(promote.StepKey(A, "proof", 2, "renamed")))
        self.assertNotEqual(b, promote.branch(promote.StepKey(A, "proof", 3, "key")))
        self.assertNotEqual(b, promote.branch(promote.StepKey(A, "helper", 2, "key")))


class BuildCommandTests(unittest.TestCase):
    def build(
        self, repo: Repo, line: int = 9, extract: str | None = None, opener: str = "amy"
    ) -> tuple[int, dict[str, str]]:
        req = promote.request_json(promote.parse_request(body(Permalink=f"{LINK}#L{line}")))
        r = repo.write("request.json", json.dumps(req))
        e = repo.write("steps.jsonl", extract_text() if extract is None else extract)
        code, text = run(
            "build", "--request", str(r), "--extract", str(e), "--root", str(repo.root),
            "--issue", "12", "--opener", opener, "--body", str(repo.root / "work" / "body.md"),
            "--refusal", str(repo.root / "work" / "refusal.json"),
        )  # fmt: skip
        return code, outputs(text)

    def test_a_proved_step_writes_its_files_and_a_body(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Repo(tmp)
            code, out = self.build(repo)
            self.assertEqual(code, 0)
            ex = promote.parse_extract(extract_text())
            step = next(s for s in ex.steps if s.name == "h1")
            want = promote.promote(P, A, TEXT, ex, step)
            for path, text in want.files:
                self.assertEqual((repo.root / path).read_text(encoding="utf-8"), text, path)
            self.assertEqual(out["branch"], promote.branch(want.key))
            self.assertEqual(out["statement"], want.statement)
            text = (repo.root / "work" / "body.md").read_text(encoding="utf-8")
            self.assertTrue(text.startswith("Requested in #12."))
            self.assertIn("\nPromoted-by: amy\n", text)
            self.assertIn("\nSource: own formalization\n", text)
            self.assertIn(f"\nStep-key: {out['branch'].removeprefix(guard.PROMOTE_BRANCH)}\n", text)
            self.assertNotIn("@", text)

    def test_an_existing_identical_file_is_kept_and_noted(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Repo(tmp)
            self.assertEqual(self.build(repo)[0], 0)
            statement = next((repo.root / "Theorems").rglob("Statement.lean"))
            for f in (repo.root / "Theorems").rglob("*"):
                if f.is_file() and f != statement and f != repo.root / PATH:
                    f.unlink()
            self.assertEqual(self.build(repo)[0], 0)
            text = (repo.root / "work" / "body.md").read_text(encoding="utf-8")
            self.assertIn("already in the catalog", text)
            statement.write_text("changed", encoding="utf-8")
            self.assertEqual(self.build(repo)[0], 2)
            self.assertEqual(repo.refusal()["code"], "invalid")

    def test_a_step_promoted_before_is_refused(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Repo(tmp)
            self.assertEqual(self.build(repo)[0], 0)
            self.assertEqual(self.build(repo)[0], 2)
            self.assertEqual(repo.refusal()["code"], "promoted")

    def test_refusals_come_back_as_codes(self) -> None:
        for kw, want in (
            ({"line": 2}, "no-step"),
            ({"extract": "{"}, "extract"),
            ({"opener": "not a login"}, "invalid"),
        ):
            with self.subTest(want=want), tempfile.TemporaryDirectory() as tmp:
                repo = Repo(tmp)
                code, _ = self.build(repo, **kw)
                self.assertEqual((code, repo.refusal()["code"]), (2, want))
                self.assertEqual(list((repo.root / "Theorems").rglob("Statement.lean")), [])


class CommentCommandTests(unittest.TestCase):
    def comment(self, content: str | None) -> str:
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "refusal.json"
            if content is not None:
                f.write_text(content, encoding="utf-8")
            code, text = run("comment", str(f))
            self.assertEqual(code, 0)
            return text

    def test_a_refusal_file_becomes_the_fixed_comment(self) -> None:
        text = self.comment(json.dumps({"code": "ambiguous", "names": ["h1", "h 2", "x`y"]}))
        self.assertEqual(
            text,
            promote.refusal_comment(promote.PromoteError("ambiguous", names=["h1"])),
        )

    def test_anything_unexpected_is_the_generic_refusal(self) -> None:
        generic = promote.refusal_comment(promote.PromoteError("invalid"))
        for content in (None, "", "[]", '{"code": "<b>"}', '{"code": "cap", "names": "x"}'):
            with self.subTest(content=content):
                self.assertEqual(self.comment(content), generic)


class WorkflowFileTests(unittest.TestCase):
    workflow = (ROOT / ".github" / "workflows" / "promote.yml").read_text(encoding="utf-8")
    template = (ROOT / ".github" / "ISSUE_TEMPLATE" / "promote.yml").read_text(encoding="utf-8")

    def test_the_issue_form_has_exactly_the_headings_the_parser_reads(self) -> None:
        labels = re.findall(r"(?m)^      label: (.+)$", self.template)
        self.assertEqual(labels, list(promote.FORM_FIELDS))
        self.assertIn(f'labels: ["{promote.LABEL}"]', self.template)
        self.assertIn(f"contains(github.event.issue.labels.*.name, '{promote.LABEL}')",
                      self.workflow)  # fmt: skip

    def test_no_privileged_trigger_and_no_issue_text_in_scripts(self) -> None:
        self.assertNotIn("pull_request_target", self.workflow)
        self.assertNotIn("workflow_run", self.workflow)
        for field in ("title", "body", "user.login"):
            self.assertNotIn(f"github.event.issue.{field}", self.workflow)
        self.assertIn("types: [opened]", self.workflow)
        self.assertRegex(self.workflow, r"(?m)^permissions: \{\}$")

    def test_the_extract_job_has_no_token_and_runs_in_a_container(self) -> None:
        job = self.workflow.split("\n  extract:\n", 1)[1].split("\n  build:\n", 1)[0]
        self.assertIn("    permissions: {}\n", job)
        self.assertIn("docker run --rm", job)
        self.assertNotIn("secrets.", job)
        self.assertNotIn("actions/cache", job)

    def test_the_workflow_calls_each_command_and_pushes_the_step_branch(self) -> None:
        self.assertIn("--account-created", self.workflow)
        self.assertIn("is:merged", self.workflow)
        for cmd in ("request", "cap", "program", "build", "comment"):
            self.assertIn(f"python3 -m tools.promote {cmd} ", self.workflow, cmd)
        self.assertIn("secrets.ARGINF_APP_KEY", self.workflow)
        self.assertIn('"HEAD:refs/heads/$BRANCH"', self.workflow)
        self.assertIn("-F draft=true", self.workflow)


class BotScopeTests(unittest.TestCase):
    def test_the_bot_may_add_theorem_folders_on_a_promote_branch(self) -> None:
        ref = promote.branch(promote.StepKey(A, "proof", 1, "h"))

        def kind(changed: list[str], author_type: str = "Bot") -> str:
            return maintainer.classify(guard.IMPORT_BOT, author_type, ref, True, "none", changed)

        self.assertEqual(kind(["Theorems/ab/x"]), "promote")
        self.assertEqual(kind(["sources.toml"]), "refuse")
        self.assertEqual(kind(["Theorems/ab/x"], author_type="User"), "contributor")

    def test_guard_allows_only_theorems_for_a_promotion(self) -> None:
        def f(name: str) -> dict[str, str]:
            return {"filename": name}

        self.assertTrue(guard.promote_verdict([f("Theorems/ab/x")], 1).ok)
        for files, n in (
            ([f("NOTICE")], 1),
            ([f("Theorems/ab/x")], 2),
            ([], 0),
            ([{"filename": "Theorems/ab/x", "previous_filename": "tools/x.py"}], 1),
        ):
            with self.subTest(files=files):
                self.assertFalse(guard.promote_verdict(files, n).ok)

    def test_guard_routes_the_bots_promote_branch(self) -> None:
        base = "https://api.github.com/repos/o/r"
        sha = "a" * 40

        def api(files: list[str]) -> Any:
            def call(url: str) -> Any:
                if url == f"{base}/pulls/7":
                    return {
                        "head": {"sha": sha, "ref": "infra/promote-" + "a" * 20 + "-" + "b" * 12,
                                 "repo": {"full_name": "o/r"}},
                        "user": {"login": guard.IMPORT_BOT, "type": "Bot"},
                        "changed_files": len(files),
                    }  # fmt: skip
                if url.startswith(f"{base}/pulls/7/files"):
                    return [{"filename": n} for n in files]
                raise AssertionError(url)

            return call

        self.assertTrue(guard.check(api(["Theorems/ab/x"]), base, 7, sha).ok)
        self.assertFalse(guard.check(api(["Theorems/ab/x", "NOTICE"]), base, 7, sha).ok)


if __name__ == "__main__":
    unittest.main()
