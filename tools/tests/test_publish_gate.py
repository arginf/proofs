"""Data publishing stays off until Adam turns it on.

User story: merging the publishing code must not create the `data` branch or touch Pages.
Every job in publish.yml and enrich.yml runs only when the repository variable
DATA_PUBLISH is "on" (Settings > Secrets and variables > Actions > Variables), which Adam
sets after he enables Pages and DNS. Jobs that only depend on a gated job are gated through it.
"""

import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
GATE = "vars.DATA_PUBLISH == 'on'"


def jobs(text: str) -> dict[str, str]:
    """Top-level jobs of a workflow, name -> its block (stdlib only: no YAML parser)."""
    body = text.split("\njobs:\n", 1)[1]
    parts = re.split(r"(?m)^  ([A-Za-z0-9_-]+):\n", body)
    return {parts[i]: parts[i + 1] for i in range(1, len(parts) - 1, 2)}


def condition(block: str) -> str:
    """The job's `if:` (a one-line value or a folded `>-` block), or ''."""
    m = re.search(r"(?m)^    if: (>-\n(?:      .*\n)+|.*\n)", block)
    return m.group(1) if m else ""


class PublishGateTests(unittest.TestCase):
    def test_every_job_is_gated_or_needs_a_gated_job(self) -> None:
        for name in ("publish.yml", "enrich.yml"):
            text = (ROOT / ".github" / "workflows" / name).read_text(encoding="utf-8")
            js = jobs(text)
            self.assertTrue(js, name)
            for job, block in js.items():
                needs = re.search(r"(?m)^    needs: (\S+)", block)
                if GATE in condition(block):
                    continue
                self.assertIsNotNone(needs, f"{name}:{job} runs without {GATE}")
                assert needs is not None
                self.assertIn(GATE, condition(js[needs.group(1)]), f"{name}:{job}")

    def test_parser_sees_the_jobs(self) -> None:
        text = (ROOT / ".github" / "workflows" / "publish.yml").read_text(encoding="utf-8")
        self.assertEqual(set(jobs(text)), {"publish", "data-size", "squash"})


class ReviewsRefreshTests(unittest.TestCase):
    """User story: a PR whose checks pass shows as "under review" on arginf.com within minutes,
    not only after the next merge. publish.yml also runs after a successful "PR checks" run, so
    reviews.json is rebuilt; it still checks out main only, and the 6-minute gap still holds."""

    def setUp(self) -> None:
        self.text = (ROOT / ".github" / "workflows" / "publish.yml").read_text(encoding="utf-8")
        self.cond = condition(jobs(self.text)["publish"])

    def test_triggered_by_pr_checks_as_well_as_main(self) -> None:
        on = self.text.split("\npermissions:", 1)[0]
        self.assertRegex(on, r"workflows: \[main, \"PR checks\"\]")

    def test_pr_runs_must_be_pr_yml_on_a_pull_request_and_succeed(self) -> None:
        pr_branch = re.search(
            r"\(github\.event\.workflow_run\.path == '\.github/workflows/pr\.yml'[^()]*\)",
            self.cond,
        )
        self.assertIsNotNone(pr_branch, self.cond)
        assert pr_branch is not None
        self.assertIn("github.event.workflow_run.event == 'pull_request'", pr_branch.group(0))
        self.assertIn("github.event.workflow_run.conclusion == 'success'", pr_branch.group(0))

    def test_main_runs_still_need_a_push_in_this_repository(self) -> None:
        self.assertIn("github.event.workflow_run.path == '.github/workflows/main.yml'", self.cond)
        self.assertIn(
            "github.event.workflow_run.head_repository.full_name == github.repository", self.cond
        )

    def test_main_branches_filter_does_not_drop_pr_runs(self) -> None:
        # `branches: [main]` on workflow_run filters by the triggering run's head branch, which
        # for a PR is the contributor's branch: it would silently drop every PR run.
        on = self.text.split("\npermissions:", 1)[0]
        self.assertNotRegex(on, r"(?m)^    branches:")


if __name__ == "__main__":
    unittest.main()
