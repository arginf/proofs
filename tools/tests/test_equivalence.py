"""Equivalence probe: a new statement one cheap tactic shows equivalent to a catalog statement.

User stories (integrity plan §3, "reformulation"):
- As the catalog, a restatement of an existing claim (reordered, renamed, an unfolded definition,
  a different but trivially equal form) doesn't merge as new: the author is pointed to the
  original instead.
- Only cheap tactics count: an equivalence that needs a real proof is a new result and merges.
- Candidates come from similar statements (tools/similar.py), so the cost stays bounded.
- A maintainer can accept a statement anyway (`equivalent_ok` in curation.toml on main).
- Lean breaking never fails a PR: a run that didn't elaborate is a note.
"""

import shutil
import tempfile
import unittest
from pathlib import Path

from tools import arginf, equivalence, layout, probe
from tools.tests.test_probe import fake_lean


class Repo:
    def __init__(self) -> None:
        self.root = Path(tempfile.mkdtemp())
        (self.root / "Theorems").mkdir()

    def close(self) -> None:
        shutil.rmtree(self.root)

    def add(self, prop: str, imports: tuple[str, ...] = ("Init",)) -> str:
        return arginf.new_theorem(self.root, prop, imports=imports)


class CandidateTests(unittest.TestCase):
    def setUp(self) -> None:
        self.repo = Repo()
        self.addCleanup(self.repo.close)

    def test_candidates_are_similar_catalog_statements_never_other_new_ones(self) -> None:
        old = self.repo.add("∀ p : Nat, Nat.Prime p → 2 ≤ p")
        other = self.repo.add("∀ q : Nat, q.Prime → q ≠ 1")
        unrelated = self.repo.add("∀ l : List Nat, l.reverse.reverse = l")
        new = self.repo.add("∀ r : Nat, r.Prime → 1 < r")
        got = equivalence.candidates(self.repo.root, [new, other])
        self.assertEqual(got[new], [old])
        self.assertNotIn(unrelated, got[new])
        self.assertEqual(got[other], [old])

    def test_at_most_max_candidates(self) -> None:
        for i in range(6):
            self.repo.add(f"∀ p : Nat, Nat.Prime p → {i} ≤ p + {i}")
        new = self.repo.add("∀ p : Nat, Nat.Prime p → 0 < p")
        self.assertEqual(
            len(equivalence.candidates(self.repo.root, [new])[new]), equivalence.CANDIDATES
        )


class ProbeTests(unittest.TestCase):
    N, C = "1" * 20, "2" * 20

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)

    def test_one_iff_goal_per_pair_unfolding_both(self) -> None:
        g = equivalence.pair_goal(self.N, self.C)
        self.assertEqual(g.target, f"Theorems.«{self.N}».statement ↔ Theorems.«{self.C}».statement")
        self.assertEqual(g.unfold, f"Theorems.«{self.N}».statement Theorems.«{self.C}».statement")

    def test_a_cheap_equivalence_is_a_finding_with_the_tactic_and_the_original(self) -> None:
        run = fake_lean({f"«{self.N}».statement ↔ Theorems.«{self.C}»": "simp"})
        found, notes = equivalence.check(
            self.tmp, {self.N: [self.C]}, False, None, run, set(), lambda hs: []
        )
        self.assertEqual(notes, [])
        self.assertEqual(len(found), 1)
        self.assertIn(self.N, found[0])
        self.assertIn(f"https://arginf.com/theorems/{self.C}", found[0])
        self.assertIn("`simp`", found[0])

    def test_nothing_closes_nothing_found(self) -> None:
        found, _ = equivalence.check(
            self.tmp,
            {self.N: [self.C]},
            True,
            None,
            fake_lean({}),
            set(),
            lambda hs: [],
        )
        self.assertEqual(found, [])

    def test_allowed_and_candidate_free_statements_are_not_probed(self) -> None:
        def run(path: Path, lean_path: Path | None) -> str:
            raise AssertionError("must not run Lean")

        found, notes = equivalence.check(
            self.tmp,
            {self.N: [self.C], "3" * 20: []},
            False,
            None,
            run,
            {self.N},
            lambda hs: [],
        )
        self.assertEqual(found, [])
        self.assertTrue(any("equivalent_ok" in n for n in notes))

    def test_lean_or_build_trouble_is_a_note_never_a_finding(self) -> None:
        root = self.tmp
        broken = fake_lean({f"«{self.N}»": "simp"}, sentinel=False)
        found, notes = equivalence.check(
            root, {self.N: [self.C]}, False, None, broken, set(), lambda hs: []
        )
        self.assertEqual(found, [])
        self.assertTrue(any("not judged" in n for n in notes))
        found, notes = equivalence.check(
            root, {self.N: [self.C]}, False, None, fake_lean({}), set(), lambda hs: ["no lake"]
        )
        self.assertEqual(found, [])
        self.assertTrue(any("not judged" in n for n in notes))

    def test_tactics_are_cheap_and_mathlib_only_with_mathlib(self) -> None:
        self.assertIn("exact Iff.rfl", equivalence.CORE_TACTICS)
        self.assertNotIn("aesop", equivalence.CORE_TACTICS)
        self.assertIn("aesop", equivalence.MATHLIB_TACTICS)


class FastPathTests(unittest.TestCase):
    def test_only_core_only_candidates_are_compared_on_the_fast_path(self) -> None:
        repo = Repo()
        self.addCleanup(repo.close)
        core = repo.add("∀ p : Nat, Nat.Prime p → 2 ≤ p")
        mathlib = repo.add("∀ p : ℕ, Nat.Prime p → 1 ≤ p", imports=("Mathlib",))
        kept, skipped = equivalence.core_only(repo.root, {"f" * 20: [core, mathlib]})
        self.assertEqual(kept, {"f" * 20: [core]})
        self.assertEqual(skipped, 1)

    def test_a_mathlib_candidate_sends_the_fast_path_to_the_full_path(self) -> None:
        repo = Repo()
        self.addCleanup(repo.close)
        repo.add("∀ p : ℕ, Nat.Prime p → 2 ≤ p", imports=("Mathlib",))
        new = repo.add("∀ r : Nat, Nat.Prime r → 2 ≤ r")
        run = fake_lean({})
        code = equivalence.main(["check", "--fast", "--no-build", new], run=run, root=repo.root)
        self.assertEqual(code, equivalence.NEEDS_FULL_PATH)

    def test_core_only_candidates_are_judged_on_the_fast_path(self) -> None:
        repo = Repo()
        self.addCleanup(repo.close)
        old = repo.add("∀ p : Nat, Nat.Prime p → 2 ≤ p")
        new = repo.add("∀ r : Nat, Nat.Prime r → 2 ≤ r")
        run = fake_lean({f"«{new}».statement ↔ Theorems.«{old}»": "exact Iff.rfl"})
        self.assertEqual(
            equivalence.main(["check", "--fast", "--no-build", new], run=run, root=repo.root), 1
        )


class CompareTests(unittest.TestCase):
    """`compare`: the one entry point CI (`main`) and `arginf.py presubmit` share."""

    def test_finds_a_restatement_and_says_when_the_fast_path_cannot_judge(self) -> None:
        repo = Repo()
        self.addCleanup(repo.close)
        old = repo.add("∀ p : Nat, Nat.Prime p → 2 ≤ p")
        new = repo.add("∀ r : Nat, Nat.Prime r → 2 ≤ r")
        run = fake_lean({f"«{new}».statement ↔ Theorems.«{old}»": "simp"})
        got = equivalence.compare(repo.root, [new], False, run, set(), build=lambda _h: [])
        self.assertFalse(got.needs_full_path)
        self.assertEqual(len(got.found), 1)
        self.assertIn("`simp`", got.found[0])
        repo.add("∀ q : ℕ, Nat.Prime q → 2 ≤ q", imports=("Mathlib",))
        fast = equivalence.compare(repo.root, [new], True, run, set(), build=lambda _h: [])
        self.assertTrue(fast.needs_full_path)
        self.assertEqual(fast.found, [])

    def test_an_allowed_statement_is_noted_even_on_the_fast_path(self) -> None:
        repo = Repo()
        self.addCleanup(repo.close)
        repo.add("∀ q : ℕ, Nat.Prime q → 2 ≤ q", imports=("Mathlib",))
        new = repo.add("∀ r : Nat, Nat.Prime r → 2 ≤ r")
        got = equivalence.compare(repo.root, [new], True, fake_lean({}), {new}, build=lambda _h: [])
        self.assertFalse(got.needs_full_path)
        self.assertTrue(any("equivalent_ok" in n for n in got.notes))


class CliTests(unittest.TestCase):
    def test_main_fails_contributor_prs_and_reports_for_groups(self) -> None:
        repo = Repo()
        self.addCleanup(repo.close)
        old = repo.add("∀ p : Nat, Nat.Prime p → 2 ≤ p")
        new = repo.add("∀ r : Nat, r.Prime → 2 ≤ r")
        run = fake_lean({f"«{new}».statement ↔ Theorems.«{old}»": "exact Iff.rfl"})
        args = ["check", "--no-build", new]
        self.assertEqual(equivalence.main(args, run=run, root=repo.root), 1)
        self.assertEqual(
            equivalence.main(
                ["check", "--report-only", "--no-build", new], run=run, root=repo.root
            ),
            0,
        )
        self.assertEqual(
            equivalence.main(["check", "--no-build", "zz"], run=run, root=repo.root), 2
        )

    def test_canary_needs_the_true_pair_closed_and_the_false_one_open(self) -> None:
        tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, tmp)
        good = fake_lean({"equivCanaryA ↔ equivCanaryB": "simp"})
        self.assertEqual(equivalence.canary_errors(False, None, good, tmp), [])
        dead = fake_lean({})
        self.assertTrue(equivalence.canary_errors(False, None, dead, tmp))
        liar = fake_lean({"equivCanaryA ↔ equivCanaryB": "simp", "4 ↔": "simp"})
        self.assertTrue(equivalence.canary_errors(False, None, liar, tmp))

    def test_a_changed_probe_runs_the_canaries(self) -> None:
        from tools import incremental

        self.assertIn("tools/equivalence.py", incremental.CANARY_TRIGGERS)
        self.assertTrue(layout.HASH_RE.match("f" * 20))
        self.assertIsInstance(probe.HEARTBEATS, int)


class CurationTests(unittest.TestCase):
    def test_equivalent_ok_is_read_from_curation_and_may_name_future_statements(self) -> None:
        root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, root)
        (root / "Theorems").mkdir()
        h, g = "a" * layout.HASH_LEN, "b" * layout.HASH_LEN
        cur_file = root / "curation.toml"
        cur_file.write_text(f'equivalent_ok = ["{h}", "nothex", 3]\ntrivial_ok = ["{g}"]\n')
        self.assertEqual(equivalence.allowed(root, None), {h})
        self.assertEqual(probe.allowed(root, None), {g})
        cur_file.write_text(f'equivalent_ok = ["{h}"]\n')
        cur, errors = arginf.load_curation(root)
        self.assertEqual(errors, [])
        self.assertIn(h, cur["equivalent_ok"])
