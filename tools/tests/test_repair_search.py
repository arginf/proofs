from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from tools import repair_search, repairs

COMMIT = "54c3e27589c55fa18f8679ef01b1e30feb2a9915"
P = "Theorems/1e/1efca0a0fc8b1853ff44/attempts/f4/f429f2100c3fb907e5c2/Attempt.lean"
Q = "Theorems/86/8612803166ed0331eccd/attempts/1c/1cb7c82ebc36377a81bf/Attempt.lean"
BAD = "  map_add' v w := by ext <;> simp [add_assoc,add_left_comm,add_comm]"


class ErrorParsingTests(unittest.TestCase):
    def test_lake_and_lean_error_lines_parse_and_warnings_do_not(self) -> None:
        log = "\n".join([
            "✖ [12/40] Building Theorems.x",
            f"error: ././{P}:40:29: Tactic `simp` failed with a nested error:",
            f"warning: {P}:3:1: declaration uses 'sorry'",
            f"{Q}:7:2: error: unknown identifier 'mapPullbackSplit'",
            f"{P}:31:30: error: (deterministic) timeout",
            "error: build failed",
        ])  # fmt: skip
        errs = repair_search.lean_errors(log)
        self.assertEqual([(e.path, e.line, e.col) for e in errs],
                         [(P, 40, 29), (Q, 7, 2), (P, 31, 30)])  # fmt: skip
        self.assertTrue(errs[0].message.startswith("Tactic"))

    def test_the_first_error_per_file_is_the_one_lean_reported_first(self) -> None:
        log = f"{P}:40:29: error: simp failed\n{P}:31:30: error: timeout\n"
        first = repair_search.first_errors(log)
        self.assertEqual((first[P].line, first[P].col), (40, 29))

    def test_absolute_paths_are_made_relative_to_the_root(self) -> None:
        log = f"/work/{P}:40:29: error: x\n"
        self.assertIn(P, repair_search.first_errors(log, Path("/work")))


class CandidateTests(unittest.TestCase):
    def test_the_rest_of_the_line_from_the_error_is_replaced_by_each_tactic(self) -> None:
        col = BAD.index("simp")
        got = repair_search.candidates(BAD, col, ("simp [add_add_add_comm]", "abel"))
        old = "simp [add_assoc,add_left_comm,add_comm]"
        self.assertEqual(got, [
            ("simp [add_add_add_comm]", "  map_add' v w := by ext <;> simp [add_add_add_comm]"),
            (f"{old} <;> simp [add_add_add_comm]", f"{BAD} <;> simp [add_add_add_comm]"),
            ("abel", "  map_add' v w := by ext <;> abel"),
            (f"{old} <;> abel", f"{BAD} <;> abel"),
        ])  # fmt: skip

    def test_an_error_at_by_keeps_by(self) -> None:
        line = "  left_inv v := by simp"
        got = repair_search.candidates(line, line.index("by"), ("abel",))
        self.assertEqual(got, [("abel", "  left_inv v := by abel"),
                               ("simp <;> abel", "  left_inv v := by simp <;> abel")])  # fmt: skip

    def test_nothing_to_replace_gives_no_candidates(self) -> None:
        line = "  toFun v := ⟨(v.2,v.1+l v.2),by"
        self.assertEqual(repair_search.candidates(line, line.index("by"), ("abel",)), [])
        self.assertEqual(repair_search.candidates(line, len(line) + 5, ("abel",)), [])

    def test_a_candidate_equal_to_the_line_is_skipped(self) -> None:
        line = "  x := by abel"
        got = repair_search.candidates(line, line.index("abel"), ("abel",))
        self.assertEqual(got, [("abel <;> abel", "  x := by abel <;> abel")])


Q_MODULE = "Theorems.«86».«8612803166ed0331eccd».attempts.«1c».«1cb7c82ebc36377a81bf».Attempt"
CARRIER = (
    f"import {Q_MODULE}\n"
    """

namespace Theorems.«1efca0a0fc8b1853ff44».Attempt_f429f2100c3fb907e5c2

end Theorems.«1efca0a0fc8b1853ff44».Attempt_f429f2100c3fb907e5c2

section

namespace Gerstenhaber.DP2.LinearRow

def mapPullbackSplit : Nat := by
  simp
"""
    + BAD
    + """
  rfl

theorem later : True := trivial

end Gerstenhaber.DP2.LinearRow

end

namespace Theorems.«1efca0a0fc8b1853ff44».Attempt_f429f2100c3fb907e5c2

theorem proof : True := trivial

end Theorems.«1efca0a0fc8b1853ff44».Attempt_f429f2100c3fb907e5c2
"""
)


class TrialSourceTests(unittest.TestCase):
    def test_the_trial_stops_after_the_failing_declaration_and_closes_scopes(self) -> None:
        n = CARRIER.split("\n").index(BAD) + 1
        new = "  map_add' v w := by ext <;> abel"
        src = repair_search.trial_source(CARRIER, n, new)
        self.assertIn(new, src)
        self.assertNotIn(BAD, src)
        self.assertIn("  rfl", src)
        self.assertNotIn("later", src)
        self.assertNotIn("proof", src)
        self.assertTrue(src.rstrip().endswith("end Gerstenhaber.DP2.LinearRow\nend"), src)

    def test_imports_mark_knock_on_failures(self) -> None:
        self.assertTrue(repair_search.imports_any(CARRIER, {Q_MODULE}))
        self.assertFalse(repair_search.imports_any(CARRIER, {"Theorems.Other"}))


class AttributionTests(unittest.TestCase):
    def test_the_line_belongs_to_the_one_module_holding_it_once(self) -> None:
        texts = {"A": "def a := 1\n", "B": "x\n" + BAD + "\n"}
        self.assertEqual(repair_search.owner(BAD.strip(), texts), "B")

    def test_missing_or_ambiguous_lines_have_no_owner(self) -> None:
        self.assertIsNone(repair_search.owner(BAD.strip(), {"A": "nothing"}))
        self.assertIsNone(repair_search.owner(BAD.strip(), {"A": BAD + BAD}))
        self.assertIsNone(repair_search.owner(BAD.strip(), {"A": BAD, "B": BAD}))


class BlockTests(unittest.TestCase):
    BLOCK = (
        "theorem t : True := by",
        "  have hWu : W u=0 := by",
        "    simp only [W]",
        "",
        "    rw [← hab]",
        "  exact trivial",
    )

    def test_unsolved_goals_at_a_trailing_by_append_a_line_to_the_block(self) -> None:
        got = repair_search.edits(self.BLOCK, 1, self.BLOCK[1].index("by"), ("module", "abel"))
        self.assertEqual([e.tactic for e in got], ["module", "abel"])
        e = got[0]
        self.assertEqual((e.start, e.end), (1, 4))
        self.assertEqual(e.new[-1], "    module")
        self.assertEqual(
            e.find(self.BLOCK), "have hWu : W u=0 := by\n    simp only [W]\n\n    rw [← hab]"
        )
        self.assertTrue(e.replace().endswith("rw [← hab]\n    module"))
        src = repair_search.trial_text("\n".join(self.BLOCK), e)
        self.assertIn("    rw [← hab]\n    module\n  exact trivial", src)

    def test_a_by_with_nothing_under_it_gives_nothing(self) -> None:
        self.assertEqual(repair_search.edits(["  x := by", "y"], 0, 7, ("abel",)), [])

    def test_errors_inside_a_line_use_line_candidates(self) -> None:
        got = repair_search.edits([BAD], 0, BAD.index("simp"), ("abel",))
        self.assertEqual(got[0].new, ("  map_add' v w := by ext <;> abel",))


class SearchTests(unittest.TestCase):
    """The driver, with Lean replaced by functions (as presubmit's tests do)."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.root = Path(self._tmp.name)
        self.texts = {"Gerstenhaber.DP2.LinearRow.ProjectiveSyzygy": "x\n" + BAD + "\ny\n"}
        self.rebuilds: list[tuple[repairs.Patch, ...]] = []
        self.broken = False

    def rebuild(self, found: tuple[repairs.Patch, ...]) -> list[repair_search.CarrierFile]:
        self.rebuilds.append(found)
        text = CARRIER if not found else CARRIER.replace(BAD, "  " + found[0].replace)
        (self.root / P).parent.mkdir(parents=True, exist_ok=True)
        (self.root / P).write_text(text, encoding="utf-8")
        return [repair_search.CarrierFile(P, "M.P", tuple(self.texts))]

    def build(self, modules: list[str]) -> tuple[int, str]:
        text = (self.root / P).read_text(encoding="utf-8")
        if self.broken:
            return 1, "error: unknown target 'M.P'\n"
        if BAD not in text:
            return 0, "Build completed successfully.\n"
        n = text.split("\n").index(BAD) + 1
        return 1, f"error: {P}:{n}:{BAD.index('simp')}: Tactic `simp` failed\n"

    def search(self, trial_ok: str) -> repair_search.Result:
        return repair_search.search(
            self.root, "lin-gerstenhaber", COMMIT, ("abel", "simp [add_add_add_comm]"),
            self.texts, self.rebuild, self.build, lambda src: trial_ok in src, rounds=3,
        )  # fmt: skip

    def test_a_working_tactic_becomes_a_patch_and_the_rebuild_is_clean(self) -> None:
        r = self.search("simp [add_add_add_comm]")
        (p,) = r.found
        self.assertEqual(p.find, BAD.strip())
        self.assertEqual(p.replace, "map_add' v w := by ext <;> simp [add_add_add_comm]")
        self.assertEqual(p.module, "Gerstenhaber.DP2.LinearRow.ProjectiveSyzygy")
        self.assertIn("simp [add_add_add_comm]", p.reason)
        self.assertEqual(r.stuck, ())
        self.assertEqual(self.rebuilds[-1], r.found)  # the tree on disk has the fix

    def test_no_working_tactic_leaves_it_for_a_person(self) -> None:
        r = self.search("never")
        self.assertEqual(r.found, ())
        (stuck,) = r.stuck
        self.assertIn("Tactic `simp` failed", stuck)
        self.assertEqual(len(self.rebuilds), 1)

    def test_a_build_that_fails_outside_the_carriers_is_never_a_success(self) -> None:
        self.broken = True
        r = self.search("simp [add_add_add_comm]")
        self.assertEqual(r.found, ())
        (stuck,) = r.stuck
        self.assertIn("unknown target", stuck)

    def test_code_outside_the_allowlist_is_never_compiled(self) -> None:
        def rebuild(found: tuple[repairs.Patch, ...]) -> list[repair_search.CarrierFile]:
            (self.root / P).parent.mkdir(parents=True, exist_ok=True)
            (self.root / P).write_text(
                CARRIER.replace(
                    "def mapPullbackSplit", "initialize x : Nat ← pure 0\ndef mapPullbackSplit"
                ),
                encoding="utf-8",
            )
            return [repair_search.CarrierFile(P, "M.P", tuple(self.texts))]

        def build(modules: list[str]) -> tuple[int, str]:
            raise AssertionError("compiled code outside the allowlist")

        r = repair_search.search(self.root, "lin-gerstenhaber", COMMIT, ("abel",), self.texts,
                                 rebuild, build, lambda src: True)  # fmt: skip
        self.assertEqual(r.found, ())
        self.assertIn("allowlist", r.stuck[0])

    def test_found_patches_render_as_valid_repairs_entries(self) -> None:
        r = self.search("simp [add_add_add_comm]")
        parsed, errors = repairs.parse(repair_search.render(r.found))
        self.assertEqual(errors, [])
        assert parsed is not None
        self.assertEqual(parsed.patches, r.found)


if __name__ == "__main__":
    unittest.main()
