"""Generated proof annotations: per-step comments on merged proofs from the pinned reading model.

User stories:
- As a reader of a merged proof, I can switch on an annotated view where the pinned open-weights
  model explains the steps, clearly marked unverified and naming the model, and download the
  proof with those notes spliced in as `--` comments.
- As a maintainer, theorem files stay comment-free: annotations live only in published data,
  never in `Theorems/`, so the comment ban and the checker are unchanged.
- As a maintainer, model output can only publish short plain notes on real proof steps: no
  markup, TeX, links, control or bidi characters, no line that isn't a step of that exact file,
  and nothing that can end the `--` comment it is spliced into.
- As the project, CI spends model time only on complete proofs that fit the model's context,
  only when they are new or the model or prompt changed, and each run stops in time to stay
  under the 60-minute job limit; the backlog drains over later runs.
"""

import json
import re
import tempfile
import unittest
from pathlib import Path
from typing import Any

from tools import annotate, arginf, layout, publish
from tools.tests.test_publish_gate import jobs

SHA = "a" * 64
PROOF = (
    "import Theorems.«bd».«bdb47f9dc7199f64b3dc».Statement\n"
    "\n"
    "namespace Theorems.«bdb47f9dc7199f64b3dc».Attempt_5a9f9cd7c481653f6811\n"
    "\n"
    "theorem proof : Theorems.«bdb47f9dc7199f64b3dc».statement := by\n"
    "  intro n\n"
    "  simp\n"
    "\n"
    "end Theorems.«bdb47f9dc7199f64b3dc».Attempt_5a9f9cd7c481653f6811\n"
)


def proved(root: Path, prop: str, body: str) -> tuple[str, str]:
    """A statement with one complete attempt whose proof is `body` (after `:= by`)."""
    h = arginf.new_theorem(root, prop, imports=("Init",))
    a = arginf.start_attempt(root, h, None)
    f = root / layout.attempt_path(h, a)
    f.write_text(f.read_text().replace("by\n  sorry", body))
    return h, arginf.seal_attempt(f.parent)


def checkpoint(root: Path, h: str) -> str:
    a = arginf.start_attempt(root, h, None)
    f = root / layout.attempt_path(h, a)
    f.write_text(f.read_text().replace("by\n  sorry", "by\n  intro n\n  sorry"))
    return arginf.seal_attempt(f.parent)


def fresh() -> Path:
    root = Path(tempfile.mkdtemp())
    (root / "Theorems").mkdir()
    return root


def entry(
    h: str, a: str, raw: str, lean: str, sha: str = SHA, prompt: str = "p" * 64
) -> dict[str, Any]:
    return {
        "hash": h,
        "attempt": a,
        "notes": [n.record() for n in annotate.parse_notes(raw, lean)] or None,
        "raw": raw,
        "model": "M",
        "modelSha256": sha,
        "runtime": "llama.cpp b1",
        "cpu": "c",
        "promptSha256": prompt,
        "leanSha256": annotate.digest(lean),
        "maxTokens": annotate.MAX_TOKENS,
        "seconds": 1.0,
    }


class StepLineTests(unittest.TestCase):
    def test_steps_are_the_proof_lines_not_the_scaffolding(self) -> None:
        self.assertEqual(annotate.step_lines(PROOF), [5, 6, 7])

    def test_options_sections_opens_and_variables_are_not_steps(self) -> None:
        text = (
            "import Mathlib\n"
            "section\n"
            "set_option maxHeartbeats 2000000\n"
            "noncomputable section\n"
            "open Module\n"
            "variable (k : Type*)\n"
            "theorem t : True := by\n"
            "  trivial\n"
            "end\n"
        )
        self.assertEqual(annotate.step_lines(text), [7, 8])

    def test_numbered_view_numbers_every_line(self) -> None:
        got = annotate.numbered("a\n\n  b\n").splitlines()
        self.assertEqual(got, ["1| a", "2| ", "3|   b"])


class NoteFilterTests(unittest.TestCase):
    def test_plain_notes_pass_and_are_tidied(self) -> None:
        self.assertEqual(
            annotate.valid_note("  Introduce   `n`, the natural number.  "),
            "Introduce n, the natural number.",
        )
        self.assertEqual(
            annotate.valid_note("Rewrite with Nat.add_zero: n + 0 = n, so x₁ ≤ x₂ → ∀ y ∈ S"),
            "Rewrite with Nat.add_zero: n + 0 = n, so x₁ ≤ x₂ → ∀ y ∈ S",
        )

    def test_markup_tex_links_and_invisible_characters_are_refused(self) -> None:
        for bad in (
            "",
            "   ",
            "Use $x^2$ here",
            "By \\cref{lem}",
            "See https://example.com",
            "See www.example.com",
            "Visit javascript:alert(1)",
            "Hidden\u202echaracters",
            "Zero\u200bwidth",
            "Bell\x07",
            "two\nlines",
            "line\u2028separator",
            "ends a block -/ comment",
            "opens a /- block",
            "x" * (annotate.MAX_NOTE_CHARS + 1),
            " ".join(["word"] * (annotate.MAX_NOTE_WORDS + 1)),
            "...",
        ):
            self.assertIsNone(annotate.valid_note(bad), repr(bad))


class ParseNotesTests(unittest.TestCase):
    def test_notes_on_step_lines_are_kept_in_line_order(self) -> None:
        reply = (
            "L6: Introduce the natural number n.\nL5: State the goal.\nL7: simp closes n + 0 = n."
        )
        got = annotate.parse_notes(reply, PROOF)
        self.assertEqual(
            [(n.line, n.text) for n in got],
            [
                (5, "State the goal."),
                (6, "Introduce the natural number n."),
                (7, "simp closes n + 0 = n."),
            ],
        )

    def test_list_markers_bold_labels_and_think_tags_are_tolerated(self) -> None:
        reply = "<think>\n\n</think>\n- **L6**: Introduce n.\n* Line 7 - Close the goal by simp."
        got = annotate.parse_notes(reply, PROOF)
        self.assertEqual(
            [(n.line, n.text) for n in got], [(6, "Introduce n."), (7, "Close the goal by simp.")]
        )

    def test_lines_that_are_not_steps_or_not_notes_are_dropped(self) -> None:
        reply = (
            "Here are the notes:\nL1: the import\nL4: blank\nL99: past the end\n"
            "L6: Introduce n.\nL6: again\nL0: zero"
        )
        got = annotate.parse_notes(reply, PROOF)
        self.assertEqual([(n.line, n.text) for n in got], [(6, "Introduce n.")])

    def test_refused_text_drops_only_that_note(self) -> None:
        reply = "L6: Introduce $n$.\nL7: Close it."
        self.assertEqual([n.line for n in annotate.parse_notes(reply, PROOF)], [7])

    def test_at_most_max_notes(self) -> None:
        lean = "theorem t : True := by\n" + "  skip\n" * 80 + "  trivial\n"
        reply = "\n".join(f"L{i}: Step {i}." for i in range(1, 83))
        got = annotate.parse_notes(reply, lean)
        self.assertEqual(len(got), annotate.MAX_NOTES)
        self.assertEqual(got[0].line, 1)

    def test_an_empty_or_useless_reply_has_no_notes(self) -> None:
        self.assertEqual(annotate.parse_notes("", PROOF), [])
        self.assertEqual(annotate.parse_notes("I cannot help with that.", PROOF), [])


class SpliceTests(unittest.TestCase):
    def test_notes_become_comment_lines_above_their_step_at_its_indent(self) -> None:
        notes = [annotate.Note(6, "Introduce n."), annotate.Note(5, "Goal.")]
        out = annotate.splice(PROOF, notes).splitlines()
        self.assertEqual(out[4], "-- Goal.")
        self.assertEqual(out[5], "theorem proof : Theorems.«bdb47f9dc7199f64b3dc».statement := by")
        self.assertEqual(out[6], "  -- Introduce n.")
        self.assertEqual(out[7], "  intro n")
        self.assertTrue(annotate.splice(PROOF, notes).endswith("\n"))

    def test_no_notes_leave_the_text_unchanged(self) -> None:
        self.assertEqual(annotate.splice(PROOF, []), PROOF)

    def test_a_note_can_never_add_more_than_one_comment_line(self) -> None:
        # Even a hand-edited cache can't smuggle code past the `--`: invalid notes are skipped.
        notes = [annotate.Note(6, "fine\ntheorem evil : False := sorry")]
        self.assertEqual(annotate.splice(PROOF, notes), PROOF)


class TargetTests(unittest.TestCase):
    def test_complete_attempts_are_targets_and_checkpoints_are_not(self) -> None:
        root = fresh()
        h, a = proved(root, "∀ n : Nat, n + 0 = n", "by\n  intro n\n  simp")
        checkpoint(root, h)
        self.assertEqual(annotate.targets(root), [(h, a)])

    def test_one_line_proofs_and_proofs_too_long_for_the_context_are_skipped(self) -> None:
        root = fresh()
        proved(root, "1 = 1", "rfl")
        h2, a2 = proved(root, "2 = 2", "by\n  rfl")
        long = "by\n" + "  skip\n" * (annotate.MAX_INPUT_CHARS // 7 + 1) + "  rfl"
        proved(root, "3 = 3", long)
        self.assertEqual(annotate.targets(root), [(h2, a2)])

    def test_prompt_holds_the_statement_and_the_numbered_proof(self) -> None:
        root = fresh()
        h, a = proved(root, "∀ n : Nat, n + 0 = n", "by\n  intro n\n  simp")
        msg = annotate.user_message(root, h, a)
        self.assertIn("∀ n : Nat, n + 0 = n", msg)
        self.assertIn("6|   intro n", msg)
        self.assertTrue(msg.endswith(annotate.NO_THINK))
        # Succinct and for people (Adam): the idea of the steps that matter, briefly.
        self.assertIn("human mathematician", msg)
        self.assertIn("at most 12 words", msg)
        self.assertIn("Skip routine steps", msg)
        # The first real run (2026-12-11) narrated scaffolding ("Variables are declared", "Set up
        # computational limits") and wrote up to 25 notes; ask for the few that matter.
        self.assertIn(f"at most {annotate.ASK_NOTES} comments", msg)
        self.assertLessEqual(annotate.ASK_NOTES, 8)
        self.assertIn(
            "never comment on imports, namespaces, sections, options or variable declarations", msg
        )
        self.assertLessEqual(annotate.MAX_NOTES, 12)


class CacheTests(unittest.TestCase):
    def test_missing_is_per_attempt_model_and_prompt(self) -> None:
        pairs = [("h1", "a1"), ("h1", "a2"), ("h2", "a3")]
        prompts = {p: "p" * 64 for p in pairs}
        existing = [
            entry("h1", "a1", "", PROOF),  # done (a refusal counts as done)
            entry("h1", "a2", "", PROOF, prompt="q" * 64),  # prompt changed
            entry("h2", "a3", "", PROOF, sha="b" * 64),  # other model
        ]
        self.assertEqual(
            annotate.missing(pairs, existing, SHA, prompts), [("h1", "a2"), ("h2", "a3")]
        )

    def test_merge_keeps_one_entry_per_attempt_and_model(self) -> None:
        old = [entry("h1", "a1", "L6: Old.", PROOF), entry("h1", "a2", "L6: Other.", PROOF)]
        new = [entry("h1", "a1", "L6: New.", PROOF)]
        got = annotate.merge(old, new)
        self.assertEqual(
            [(e["attempt"], e["raw"]) for e in got], [("a1", "L6: New."), ("a2", "L6: Other.")]
        )

    def test_publish_cache_keeps_attempts_of_one_statement_apart(self) -> None:
        out = Path(tempfile.mkdtemp())
        h = "a" * 20
        changed = publish.write_cache(
            out, [entry(h, "1" * 20, "L6: One.", PROOF), entry(h, "2" * 20, "L6: Two.", PROOF)]
        )
        self.assertEqual(changed, {h})
        self.assertEqual(len(publish.read_cache(out, [h])), 2)


class BudgetTests(unittest.TestCase):
    def test_generation_stops_starting_new_proofs_at_the_deadline(self) -> None:
        clock = iter([0.0, 10.0, 50.0, 70.0, 200.0])
        done: list[tuple[str, str]] = []

        def run(pair: tuple[str, str]) -> dict[str, Any]:
            done.append(pair)
            return {"hash": pair[0], "attempt": pair[1]}

        todo = [("h", str(i)) for i in range(5)]
        got = annotate.within_budget(todo, run, deadline=60.0, now=lambda: next(clock))
        self.assertEqual(done, todo[:3])
        self.assertEqual(len(got), 3)


class EmbedTests(unittest.TestCase):
    def index(self, lean: str = PROOF, complete: bool = True) -> dict[str, Any]:
        att = {"hash": "a1", "complete": complete, "lean": lean}
        return {
            "theorems": [{"hash": "h1", "statement": "∀ n : Nat, n + 0 = n", "attempts": [att]}]
        }

    def test_valid_notes_reach_the_attempt_with_reproduction_details(self) -> None:
        idx = annotate.embed(self.index(), [entry("h1", "a1", "L6: Introduce n.", PROOF)], {SHA})
        got = idx["theorems"][0]["attempts"][0]["annotations"]
        self.assertEqual(got["notes"], [{"line": 6, "text": "Introduce n."}])
        self.assertEqual(got["model"], "M")
        self.assertEqual(got["leanSha256"], annotate.digest(PROOF))
        self.assertNotIn("raw", got)
        self.assertNotIn("seconds", got)

    def test_notes_are_parsed_again_from_raw_not_trusted_from_the_cache(self) -> None:
        e = entry("h1", "a1", "L6: Introduce $n$.", PROOF)
        e["notes"] = [{"line": 6, "text": "<script>"}]
        idx = annotate.embed(self.index(), [e], {SHA})
        self.assertIsNone(idx["theorems"][0]["attempts"][0]["annotations"])

    def test_notes_for_other_text_models_off_the_allowlist_or_checkpoints_are_dropped(self) -> None:
        good = entry("h1", "a1", "L6: Introduce n.", PROOF)
        changed = self.index(lean=PROOF.replace("simp", "omega"))
        self.assertIsNone(
            annotate.embed(changed, [good], {SHA})["theorems"][0]["attempts"][0]["annotations"]
        )
        self.assertIsNone(
            annotate.embed(self.index(), [good], {"b" * 64})["theorems"][0]["attempts"][0][
                "annotations"
            ]
        )
        partial = self.index(complete=False)
        self.assertIsNone(
            annotate.embed(partial, [good], {SHA})["theorems"][0]["attempts"][0]["annotations"]
        )

    def test_every_attempt_gets_the_field(self) -> None:
        idx = annotate.embed(self.index(), [], {SHA})
        self.assertIn("annotations", idx["theorems"][0]["attempts"][0])
        self.assertIsNone(idx["theorems"][0]["attempts"][0]["annotations"])


class TheoremFilesStayCommentFreeTests(unittest.TestCase):
    def test_the_tool_never_writes_under_theorems(self) -> None:
        src = (Path(__file__).resolve().parents[1] / "annotate.py").read_text(encoding="utf-8")
        self.assertNotIn("write_text", src.split("def main", 1)[0])


class WorkflowTests(unittest.TestCase):
    ROOT = Path(__file__).resolve().parents[2]

    def test_main_runs_annotations_in_their_own_job_within_the_time_limit(self) -> None:
        text = (self.ROOT / ".github/workflows/main.yml").read_text(encoding="utf-8")
        js = jobs(text)
        block = js["annotations"]
        self.assertIn("timeout-minutes: 60", block)
        self.assertIn("tools.annotate generate", block)
        m = re.search(r"--budget-minutes (\d+)", block)
        assert m is not None
        self.assertLessEqual(int(m.group(1)), 45)
        self.assertNotIn("tools.annotate", js["readings"])
        pub = js["publish-index"]
        self.assertRegex(pub, r"needs: \[[^\]]*\bannotations\b")
        self.assertIn("if: ${{ !cancelled() && needs.verify.result == 'success' }}", pub)
        self.assertIn("tools.annotate embed out/index.json out/annotations.json", pub)
        self.assertIn("out/annotations.json", pub)

    def test_enrich_annotates_the_data_branch_after_the_other_model_work(self) -> None:
        text = (self.ROOT / ".github/workflows/enrich.yml").read_text(encoding="utf-8")
        js = jobs(text)
        block = js["annotate"]
        self.assertRegex(block, r"(?m)^    needs: enrich$")
        self.assertIn("timeout-minutes: 60", block)
        self.assertIn("--budget-minutes 40", block)
        self.assertIn("cache-split --dir data/cache/annotations", block)
        self.assertNotIn("tools.annotate", js["enrich"])

    def test_publish_merges_with_what_the_branch_has_now(self) -> None:
        # Two main runs overlap: the later one's file must not drop the earlier one's notes.
        text = (self.ROOT / ".github/workflows/main.yml").read_text(encoding="utf-8")
        pub = jobs(text)["publish-index"]
        self.assertIn("tools.annotate merge --out out/annotations.json", pub)
        merge_at = pub.index("tools.annotate merge")
        self.assertLess(merge_at, pub.index("tools.annotate embed"))

    def test_a_run_leaves_annotating_to_an_earlier_run_still_going(self) -> None:
        text = (self.ROOT / ".github/workflows/main.yml").read_text(encoding="utf-8")
        block = jobs(text)["annotations"]
        self.assertIn("actions: read", block)
        self.assertIn("status=in_progress", block)
        self.assertIn("steps.earlier.outputs.busy != 'true'", block)

    def test_merge_cli_keeps_both_files_and_the_later_wins(self) -> None:
        d = Path(tempfile.mkdtemp())
        a = [entry("h1", "a1", "L6: Old.", PROOF), entry("h1", "a2", "L6: Two.", PROOF)]
        b = [entry("h1", "a1", "L6: New.", PROOF), entry("h2", "a3", "L6: Three.", PROOF)]
        (d / "a.json").write_text(json.dumps(a), encoding="utf-8")
        (d / "b.json").write_text(json.dumps(b), encoding="utf-8")
        argv = ["merge", "--out", str(d / "o.json"), str(d / "a.json"), str(d / "b.json"), "x"]
        self.assertEqual(annotate.main(argv, root=d), 0)
        got = json.loads((d / "o.json").read_text(encoding="utf-8"))
        self.assertEqual(
            [(e["attempt"], e["raw"]) for e in got],
            [("a1", "L6: New."), ("a2", "L6: Two."), ("a3", "L6: Three.")],
        )

    def test_cli_round_trip(self) -> None:
        d = Path(tempfile.mkdtemp())
        (d / "index.json").write_text(json.dumps(EmbedTests().index()), encoding="utf-8")
        (d / "a.json").write_text(json.dumps([entry("h1", "a1", "L6: Introduce n.", PROOF)]))
        (d / "models.toml").write_text(
            '[runtime]\nname = "llama.cpp"\nversion = "b1"\nurl = "https://github.com/ggml-org/llama.cpp/releases/download/b1/x.tgz"\n'
            f'sha256 = "{"e" * 64}"\n\n[[model]]\nname = "M"\nlicense = "Apache-2.0"\n'
            'url = "https://huggingface.co/x/y/resolve/abc/m.gguf"\n'
            f'sha256 = "{SHA}"\ntemplate = "chatml"\n'
        )
        self.assertEqual(
            annotate.main(["embed", str(d / "index.json"), str(d / "a.json")], root=d), 0
        )
        idx = json.loads((d / "index.json").read_text(encoding="utf-8"))
        self.assertEqual(idx["theorems"][0]["attempts"][0]["annotations"]["notes"][0]["line"], 6)


if __name__ == "__main__":
    unittest.main()
