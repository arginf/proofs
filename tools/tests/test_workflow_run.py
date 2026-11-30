"""workflow_run triggers match workflows by *name*, and a PR can add a workflow with any name.

User story: a contributor's PR that adds a workflow called "main" or "PR checks" must not start
our privileged follow-up jobs. So every workflow triggered by workflow_run names the exact file
it trusts (`github.event.workflow_run.path == '...'`) in each job that runs on that event.
"""

import re
import unittest
from pathlib import Path

from tools.tests.test_publish_gate import condition, jobs

WORKFLOWS = Path(__file__).resolve().parents[2] / ".github" / "workflows"
PATH_CHECK = re.compile(r"github\.event\.workflow_run\.path == '\.github/workflows/[\w.-]+\.yml'")


class WorkflowRunTests(unittest.TestCase):
    def test_every_workflow_run_job_checks_the_triggering_file(self) -> None:
        seen = 0
        for wf in sorted(WORKFLOWS.glob("*.yml")):
            text = wf.read_text(encoding="utf-8")
            on = text.split("\njobs:\n", 1)[0]
            if not re.search(r"(?m)^  workflow_run:", on):
                continue
            seen += 1
            for job, block in jobs(text).items():
                cond = " ".join(condition(block).split())
                # A job that runs after a checked job, or only on its own schedule, is covered.
                after = re.search(r"(?m)^    needs: ", block)
                if after or "github.event_name == 'schedule'" in cond:
                    continue
                with self.subTest(workflow=wf.name, job=job):
                    self.assertRegex(cond, PATH_CHECK)
        self.assertGreaterEqual(seen, 3)  # automerge, publish, enrich


if __name__ == "__main__":
    unittest.main()
