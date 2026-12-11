"""Similar statements: what a statement is about, from its own text, to find related work.

User stories:
- Before I add a statement, `arginf.py similar` shows me the catalog statements closest to mine,
  so I can reuse one instead of adding a near copy (integrity plan §4).
- On a statement's page, I see the statements most like it, to find related work.
- CI notes the closest catalog statements on a PR that adds one, for the author and a maintainer.
- Similarity is deterministic and local: no model, no network, same answer everywhere.
- Variable names never matter: `∀ n, Nat.Prime n` and `∀ p, p.Prime` use the same things.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import ClassVar

from tools import arginf, layout, similar

GOLDBACH_ODD = "∀ n : ℕ, 6 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 2 * q = n"
MATRIX = (
    "∀ (K : Type) [Field K] (n : ℕ) (A B C : Matrix (Fin n) (Fin n) K), "
    "({A, B, C} : Set (Matrix (Fin n) (Fin n) K)).Pairwise Commute → Module.finrank K A ≤ n"
)


class TokenTests(unittest.TestCase):
    def test_constants_and_symbols_not_variables(self) -> None:
        self.assertEqual(similar.tokens(GOLDBACH_ODD), frozenset({"ℕ", "Odd", "Prime"}))
        got = similar.tokens(MATRIX)
        for t in ("Field", "Matrix", "Fin", "Set", "Pairwise", "Commute", "finrank", "ℕ"):
            self.assertIn(t, got)
        for t in ("K", "n", "A", "B", "C", "Type", "Module"):
            self.assertNotIn(t, got)

    def test_dot_notation_and_qualified_names_agree(self) -> None:
        self.assertEqual(
            similar.tokens("∀ p : ℕ, Nat.Prime p → p ∣ 6"),
            similar.tokens("∀ q : ℕ, q.Prime → q ∣ 6"),
        )

    def test_binders_of_every_kind_are_dropped(self) -> None:
        text = "∃ x ∈ Finset.range 10, ∀ ⦃y⦄, (fun z => z + x) y = 0 ∧ {w : ℕ | Even w}.Finite"
        self.assertEqual(similar.tokens(text), frozenset({"range", "ℕ", "Even", "Finite"}))

    def test_composed_statements_have_no_tokens(self) -> None:
        a, b = "a" * 20, "b" * 20
        text = f"Theorems.«{a}».statement → Theorems.«{b}».statement"
        self.assertEqual(similar.tokens(text), frozenset())

    def test_keywords_and_numerals_are_not_tokens(self) -> None:
        self.assertEqual(similar.tokens("∀ n : ℕ, if n = 0 then True else 1 ≤ n"), frozenset({"ℕ"}))


class RankTests(unittest.TestCase):
    CATALOG: ClassVar[dict[str, frozenset[str]]] = {
        "1" * 20: frozenset({"ℕ", "Prime", "Odd"}),
        "2" * 20: frozenset({"ℕ", "Prime", "Even"}),
        "3" * 20: frozenset({"ℝ", "Irrational"}),
        "4" * 20: frozenset({"ℕ", "Even"}),
        "5" * 20: frozenset(),  # composed: never similar
    }

    def test_ranks_by_shared_rare_tokens(self) -> None:
        got = similar.rank(frozenset({"ℕ", "Prime", "Odd"}), self.CATALOG, exclude="1" * 20)
        self.assertEqual([m.statement for m in got], ["2" * 20])
        self.assertEqual(got[0].shared, ("Prime", "ℕ"))
        self.assertGreater(got[0].score, 0)
        self.assertLessEqual(got[0].score, 1)

    def test_an_exact_token_match_scores_one(self) -> None:
        got = similar.rank(frozenset({"ℝ", "Irrational"}), self.CATALOG)
        self.assertEqual(got[0].statement, "3" * 20)
        self.assertEqual(got[0].score, 1.0)

    def test_nothing_shared_nothing_returned(self) -> None:
        self.assertEqual(similar.rank(frozenset({"Matrix"}), self.CATALOG), [])
        self.assertEqual(similar.rank(frozenset(), self.CATALOG), [])

    def test_common_tokens_alone_are_not_enough(self) -> None:
        catalog = {f"{i:020x}": frozenset({"ℕ", f"T{i}"}) for i in range(1, 30)}
        self.assertEqual(similar.rank(frozenset({"ℕ", "Matrix"}), catalog), [])

    def test_limit_and_deterministic_ties(self) -> None:
        catalog = {f"{i:020x}": frozenset({"Prime"}) for i in range(1, 9)}
        got = similar.rank(frozenset({"Prime"}), catalog, limit=3)
        self.assertEqual([m.statement for m in got], [f"{i:020x}" for i in range(1, 4)])


class CliTests(unittest.TestCase):
    def repo(self) -> Path:
        root = Path(tempfile.mkdtemp())
        (root / "Theorems").mkdir()
        return root

    def test_similar_to_a_catalog_hash_and_to_a_new_file(self) -> None:
        root = self.repo()
        p = arginf.new_theorem(root, "∀ p : ℕ, Nat.Prime p → 2 ≤ p")
        q = arginf.new_theorem(root, "∀ q : ℕ, q.Prime → Odd q ∨ q = 2")
        r = arginf.new_theorem(root, "Irrational (Real.sqrt 2)")
        got = similar.for_statement(root, p)
        self.assertEqual([m.statement for m in got], [q])
        draft = root / "draft.lean"
        draft.write_text("def statement : Prop := Irrational Real.pi\n")
        self.assertEqual([m.statement for m in similar.for_file(root, draft)], [r])

    def test_report_lines_name_the_page(self) -> None:
        root = self.repo()
        p = arginf.new_theorem(root, "∀ p : ℕ, Nat.Prime p → 2 ≤ p")
        q = arginf.new_theorem(root, "∀ q : ℕ, q.Prime → Odd q ∨ q = 2")
        lines = similar.report(root, [p])
        self.assertEqual(len(lines), 1)
        self.assertIn(q, lines[0])
        self.assertIn("https://arginf.com/theorems/", lines[0])
        self.assertIn(p, lines[0])

    def test_index_records_carry_uses(self) -> None:
        root = self.repo()
        p = arginf.new_theorem(root, "∀ p : ℕ, Nat.Prime p → 2 ≤ p")
        r = arginf.statement_record(root, p)
        self.assertEqual(r["uses"], ["Prime", "ℕ"])
        self.assertTrue(layout.statement_dir(root, p).is_dir())


class CommandTests(unittest.TestCase):
    def test_arginf_similar_for_hashes_files_and_ci_notes(self) -> None:
        import contextlib
        import io
        import os

        root = Path(tempfile.mkdtemp())
        (root / "Theorems").mkdir()
        p = arginf.new_theorem(root, "∀ p : ℕ, Nat.Prime p → 2 ≤ p")
        q = arginf.new_theorem(root, "∀ q : ℕ, q.Prime → Odd q ∨ q = 2")
        draft = root / "draft.lean"
        draft.write_text("def statement : Prop := ∀ r : ℕ, r.Prime → 1 < r\n")
        cwd = os.getcwd()
        os.chdir(root)
        self.addCleanup(os.chdir, cwd)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(arginf.main(["similar", p, "draft.lean"]), 0)
        text = out.getvalue()
        self.assertIn(q, text)
        self.assertIn(p, text)  # the draft is close to both
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(arginf.main(["similar", "--notice", p]), 0)
        lines = out.getvalue().splitlines()
        self.assertEqual(len(lines), 1)
        self.assertTrue(lines[0].startswith("::notice title=Similar statements::"), lines[0])
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(arginf.main(["similar", "f" * 20]), 1)


class ScriptTests(unittest.TestCase):
    """`python3 tools/arginf.py ...` (how CONTRIBUTING and AGENTS run it) puts tools/ on the path,
    not the repo root; modules loaded later import `tools.x`, so that must still resolve."""

    def test_similar_runs_as_a_script_on_a_draft_file(self) -> None:
        repo = Path(__file__).resolve().parents[2]
        with tempfile.TemporaryDirectory() as tmp:
            draft = Path(tmp) / "Draft.lean"
            draft.write_text("def statement : Prop := ∀ p : Nat, Nat.Prime p → 2 ≤ p\n")
            done = subprocess.run(
                [sys.executable, "-I", "tools/arginf.py", "similar", str(draft)],
                cwd=repo, capture_output=True, text=True, check=False,
            )  # fmt: skip
        self.assertEqual(done.returncode, 0, done.stderr[-2000:])
        self.assertIn(str(draft), done.stdout)
