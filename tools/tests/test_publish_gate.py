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


if __name__ == "__main__":
    unittest.main()
