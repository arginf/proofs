"""Atomic or composed statements (composition design §2-§4).

User stories:
- As a contributor, I add `A ∧ B → C` over statements already in the catalog, and it is accepted
  as a composed statement: its only imports are those statements' Statement modules.
- As a contributor, if my composed statement is the same formula as one in the catalog up to
  logic (`B ∧ A` for `A ∧ B`, `¬¬A` for `A`, De Morgan), CI points me to the original.
- As a contributor, a composed statement that is true or false by logic alone, or doesn't depend
  on one of its parts, is refused with the reason.
- As a contributor, a statement that imports another statement must be composed: it can't mix
  raw Lean with references, and it can't import a proof (an Attempt).
- As a contributor, `arginf.py compose` writes the one canonical text for my formula.
"""

from __future__ import annotations

import itertools
import shutil
import tempfile
import unittest
from collections.abc import Mapping
from pathlib import Path

from tools import arginf, compose, incremental, layout
from tools.compose import Bin, Not, Ref


def h(i: int) -> str:
    return f"{i:020x}"


A, B, C, D = Ref(h(0xA)), Ref(h(0xB)), Ref(h(0xC)), Ref(h(0xD))


def ref_text(r: Ref) -> str:
    return f"Theorems.«{r.hash}».statement"


class RenderParseTests(unittest.TestCase):
    def formulas(self) -> list[compose.Formula]:
        leaves: list[compose.Formula] = [A, B, Not(A), Not(Not(B))]
        out = list(leaves)
        for op in compose.OPS:
            for x, y in itertools.product(leaves, repeat=2):
                out.append(Bin(op, x, y))
                out.append(Bin(op, Bin("and", x, y), Not(Bin(op, y, x))))
        return out

    def test_round_trip(self) -> None:
        for f in self.formulas():
            with self.subTest(f=f):
                self.assertEqual(compose.parse(compose.render(f)), f)

    def test_canonical_text(self) -> None:
        a, b, c = ref_text(A), ref_text(B), ref_text(C)
        self.assertEqual(compose.render(Bin("and", A, B)), f"{a} ∧ {b}")
        self.assertEqual(compose.render(Not(A)), f"¬{a}")
        self.assertEqual(compose.render(Bin("implies", Not(A), B)), f"¬{a} → {b}")
        self.assertEqual(compose.render(Bin("implies", Bin("and", A, B), C)), f"({a} ∧ {b}) → {c}")
        self.assertEqual(compose.render(Not(Bin("iff", A, B))), f"¬({a} ↔ {b})")

    def test_parse_refuses_non_canonical_or_foreign_text(self) -> None:
        a, b, c = ref_text(A), ref_text(B), ref_text(C)
        for body in [
            f"{a} ∧ {b} ∧ {c}",  # nested without parentheses
            f"({a} ∧ {b})",  # outer parentheses
            f"({a}) ∧ {b}",  # parentheses around a leaf
            f"{a} /\\ {b}",  # ASCII spelling
            f"{a} ∧ 1 = 1",  # raw Lean
            f"Xor {a} {b}",  # xor is written ¬(A ↔ B)
            f"{a} ∧",
            "",
            f"Theorems.«{h(1)[:-1]}».statement",  # short hash
            f"Theorems.«{h(1)}».proof",
            f"¬ {a}",  # space after ¬
            f"{a}  ∧ {b}",
        ]:
            with self.subTest(body=body):
                self.assertIsNone(compose.parse(body))

    def test_sexpr_from_lean(self) -> None:
        a, b = A.hash, B.hash
        self.assertEqual(
            compose.parse_sexpr(f"(implies (not (ref {a})) (ref {b}))"), Bin("implies", Not(A), B)
        )
        self.assertEqual(compose.parse_sexpr(f"(xor (ref {a}) (ref {b}))"), Not(Bin("iff", A, B)))
        # Hashes that start with a letter (a-f) must not split into a word and a number.
        for h in ("bdb47f9dc7199f64b3dc", "d6a2c6f1b4acf6bb98c6", "f" * 20, "abcdef0123456789abcd"):
            with self.subTest(hash=h):
                self.assertEqual(compose.parse_sexpr(f"(not (ref {h}))"), Not(Ref(h)))
                self.assertEqual(
                    compose.parse_sexpr(f"(and (ref {h}) (ref {a}))"), Bin("and", Ref(h), A)
                )
        for bad in [
            f"(ite (ref {a}) (ref {a}) (ref {b}))",
            f"(and (ref {a}))",
            f"(ref {a[:-1]})",
            f"(and (ref {a}) (ref {b})) extra",
            "(nand (ref x) (ref y))",
            f"(ref{a})",
            f"(not (ref {a}x))",
            "",
        ]:
            with self.subTest(bad=bad):
                self.assertIsNone(compose.parse_sexpr(bad))


class TruthTableTests(unittest.TestCase):
    def test_key_ignores_logic_only_differences(self) -> None:
        same: list[tuple[compose.Formula, compose.Formula]] = [
            (Bin("and", A, B), Bin("and", B, A)),
            (Not(Not(A)), A),
            (Not(Bin("and", A, B)), Bin("or", Not(A), Not(B))),
            (Bin("implies", A, B), Bin("or", Not(A), B)),
            (Bin("iff", A, B), Bin("iff", B, A)),
            (Bin("or", A, Bin("and", B, Not(B))), A),
        ]
        for x, y in same:
            with self.subTest(x=x, y=y):
                self.assertEqual(compose.key(x, {}), compose.key(y, {}))
        self.assertNotEqual(
            compose.key(Bin("implies", A, B), {}), compose.key(Bin("implies", B, A), {})
        )

    def test_key_expands_composed_leaves(self) -> None:
        c_hash = h(0xC0)
        defs = {c_hash: Bin("and", A, B)}
        self.assertEqual(
            compose.key(Bin("or", Ref(c_hash), D), defs),
            compose.key(Bin("or", Bin("and", A, B), D), {}),
        )

    def test_atom_cap(self) -> None:
        f: compose.Formula = Ref(h(0))
        for i in range(1, compose.MAX_ATOMS + 1):
            f = Bin("or", f, Ref(h(i)))
        with self.assertRaises(compose.FormulaError):
            compose.key(f, {})


class RefusalTests(unittest.TestCase):
    def errors(self, f: compose.Formula, defs: dict[str, compose.Formula] | None = None) -> str:
        return " ".join(compose.formula_errors(f, defs or {}))

    def test_accepted(self) -> None:
        for f in [Bin("and", A, B), Bin("implies", Not(A), B), Bin("iff", A, Not(B))]:
            with self.subTest(f=f):
                self.assertEqual(compose.formula_errors(f, {}), [])

    def test_refused(self) -> None:
        cases: list[tuple[compose.Formula, str]] = [
            (Bin("implies", A, A), "true by logic alone"),
            (Bin("or", A, Not(A)), "true by logic alone"),
            (Bin("and", A, Not(A)), "false by logic alone"),
            (Bin("and", A, A), f"same statement as {A.hash}"),
            (Not(Not(A)), f"same statement as {A.hash}"),
            (Not(A), ""),  # the negation of one statement is allowed: it's how A is refuted
            (Bin("or", A, Bin("and", A, B)), f"same statement as {A.hash}"),
            (Bin("and", Bin("or", A, B), Bin("or", A, Not(B))), f"same statement as {A.hash}"),
            (Bin("and", Bin("or", A, B), Bin("or", C, Bin("and", D, Not(D)))), "doesn't depend"),
        ]
        for f, want in cases:
            with self.subTest(f=f):
                got = self.errors(f)
                if want:
                    self.assertIn(want, got)
                else:
                    self.assertEqual(got, "")

    def test_leaf_cap(self) -> None:
        f: compose.Formula = A
        for _ in range(compose.MAX_LEAVES):
            f = Bin("and", f, B)
        self.assertIn("at most", self.errors(f))

    def test_catalog_duplicates(self) -> None:
        x, y, z = h(0x100), h(0x200), h(0x300)
        formulas = {x: Bin("and", A, B), y: Bin("and", B, A), z: Bin("or", A, B)}
        errors = compose.catalog_errors(formulas)
        self.assertTrue(any(y in e and x in e and "same statement" in e for e in errors))
        self.assertFalse(any(z in e for e in errors))
        only_new = compose.catalog_errors(formulas, only={z})
        self.assertEqual(only_new, [])


class FolderTests(unittest.TestCase):
    """The scope job's lexical rules for statements that import other statements."""

    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp())
        (self.root / "Theorems").mkdir()
        self.a = arginf.new_theorem(self.root, "∀ n : Nat, n + 0 = n", imports=("Init",))
        self.b = arginf.new_theorem(self.root, "∀ n : Nat, 0 + n = n", imports=("Init",))

    def write(self, imports: list[str], body: str) -> str:
        return arginf.new_theorem(self.root, body, imports=tuple(imports))

    def folder_errors(self, h_: str) -> str:
        return " ".join(arginf.check_folder(layout.statement_dir(self.root, h_)))

    def test_compose_cli_writes_canonical_statement(self) -> None:
        h_ = arginf.compose_statement(self.root, f"~{self.a} -> {self.b}")
        text = (self.root / layout.statement_path(h_)).read_text(encoding="utf-8")
        self.assertIn(f"import {layout.statement_module(self.a)}", text)
        self.assertIn(f"¬Theorems.«{self.a}».statement → Theorems.«{self.b}».statement", text)
        self.assertNotIn("Mathlib", text)
        self.assertEqual(arginf.check_folder(layout.statement_dir(self.root, h_)), [])
        # Same formula up to logic: refused before anything is written.
        with self.assertRaises(arginf.ToolError):
            arginf.compose_statement(self.root, f"{self.b} | {self.a}")

    def test_compose_cli_refuses_unknown_statements(self) -> None:
        with self.assertRaises(arginf.ToolError):
            arginf.compose_statement(self.root, f"{self.a} & {h(0xEEE)}")

    def test_mixed_text_is_refused(self) -> None:
        h_ = self.write([layout.statement_module(self.a)], f"Theorems.«{self.a}».statement ∧ 1 = 1")
        self.assertIn("composed", self.folder_errors(h_))

    def test_attempt_import_is_refused(self) -> None:
        mod = layout.attempt_module(self.a, h(0x1))
        h_ = self.write([mod], f"Theorems.«{self.a}».statement ∧ Theorems.«{self.b}».statement")
        self.assertIn("Statement modules", self.folder_errors(h_))

    def test_imports_must_match_leaves(self) -> None:
        body = f"Theorems.«{self.a}».statement ∧ Theorems.«{self.b}».statement"
        for imports in [
            [layout.statement_module(self.a)],  # missing b
            ["Mathlib", layout.statement_module(self.a), layout.statement_module(self.b)],
            [layout.statement_module(self.b), layout.statement_module(self.a)],  # unsorted
        ]:
            with self.subTest(imports=imports):
                h_ = self.write(imports, body)
                self.assertIn("imports", self.folder_errors(h_))
                shutil.rmtree(layout.statement_dir(self.root, h_))  # imports aren't hashed

    def test_leaf_must_exist(self) -> None:
        missing = h(0xEEE)
        body = f"Theorems.«{self.a}».statement ∧ Theorems.«{missing}».statement"
        imports = sorted([layout.statement_module(self.a), layout.statement_module(missing)])
        h_ = self.write(imports, body)
        self.assertIn(f"{missing} is not in the catalog", self.folder_errors(h_))

    def test_atomic_statements_unchanged(self) -> None:
        self.assertEqual(arginf.check_folder(layout.statement_dir(self.root, self.a)), [])

    def test_check_all_reports_duplicate_composed_statements(self) -> None:
        x = arginf.compose_statement(self.root, f"{self.a} & {self.b}")
        y = self.write(
            sorted([layout.statement_module(self.a), layout.statement_module(self.b)]),
            f"Theorems.«{self.b}».statement ∧ Theorems.«{self.a}».statement",
        )
        errors = " ".join(arginf.check_all(self.root))
        self.assertIn("same statement", errors)
        self.assertTrue(x in errors and y in errors)

    def test_branch_errors_compare_new_statement_with_catalog(self) -> None:
        arginf.compose_statement(self.root, f"{self.a} & {self.b}")
        y = self.write(
            sorted([layout.statement_module(self.a), layout.statement_module(self.b)]),
            f"Theorems.«{self.b}».statement ∧ Theorems.«{self.a}».statement",
        )
        errors = arginf.branch_errors(self.root, [layout.statement_path(y)], f"{y}/new")
        self.assertTrue(any("same statement" in e for e in errors))

    def test_merge_group_lexical_check_catches_queued_duplicates(self) -> None:
        mods = sorted([layout.statement_module(self.a), layout.statement_module(self.b)])
        x = self.write(mods, f"Theorems.«{self.a}».statement ∧ Theorems.«{self.b}».statement")
        y = self.write(mods, f"Theorems.«{self.b}».statement ∧ Theorems.«{self.a}».statement")
        errors = incremental.lexical(self.root, [x, y])
        self.assertTrue(any("same statement" in e for e in errors))


if __name__ == "__main__":
    unittest.main()


class SettledTests(unittest.TestCase):
    """A composed statement is settled on arrival when its parts' proofs, merged before its first
    proof, already decide it: that proof gets no 💡 and no credit (integrity plan §3.3)."""

    A, B, C, X = "a" * 20, "b" * 20, "c" * 20, "d" * 20

    def look(
        self, formulas: Mapping[str, compose.Formula], proved: Mapping[str, str]
    ) -> compose.Lookup:
        return lambda h: (formulas.get(h), proved.get(h))

    def test_a_proved_disjunct_settles_an_or(self) -> None:
        f = {self.C: compose.Bin("or", compose.Ref(self.A), compose.Ref(self.X))}
        look = self.look(f, {self.A: "2026-01-01T00:00:00Z"})
        self.assertTrue(compose.settled(self.C, "2026-02-01T00:00:00Z", look))
        # A proof of A merged after C's first proof doesn't count.
        self.assertFalse(compose.settled(self.C, "2025-12-01T00:00:00Z", look))
        # Same instant: not before.
        self.assertFalse(compose.settled(self.C, "2026-01-01T00:00:00Z", look))

    def test_a_real_reduction_is_not_settled(self) -> None:
        f = {self.C: compose.Bin("implies", compose.Ref(self.A), compose.Ref(self.B))}
        self.assertFalse(compose.settled(self.C, "2026-02-01T00:00:00Z", self.look(f, {})))
        # A proved premise doesn't settle A → B; a proved conclusion does.
        a = {self.A: "2026-01-01T00:00:00Z"}
        self.assertFalse(compose.settled(self.C, "2026-02-01T00:00:00Z", self.look(f, a)))
        b = {self.B: "2026-01-01T00:00:00Z"}
        self.assertTrue(compose.settled(self.C, "2026-02-01T00:00:00Z", self.look(f, b)))

    def test_composed_parts_count_as_their_formulas(self) -> None:
        # P = A → B proved, A proved: then C = B ∨ X is settled through P.
        p = "e" * 20
        f = {
            p: compose.Bin("implies", compose.Ref(self.A), compose.Ref(self.B)),
            self.C: compose.Bin(
                "and", compose.Ref(p), compose.Bin("or", compose.Ref(self.B), compose.Ref(self.X))
            ),
        }
        t = "2026-01-01T00:00:00Z"
        look = self.look(f, {p: t, self.A: t})
        self.assertTrue(compose.settled(self.C, "2026-02-01T00:00:00Z", look))

    def test_an_undated_external_counts_as_earlier(self) -> None:
        f = {self.C: compose.Bin("or", compose.Ref(self.A), compose.Ref(self.X))}
        self.assertTrue(compose.settled(self.C, "2026-02-01T00:00:00Z", self.look(f, {self.A: ""})))

    def test_atoms_and_unknown_statements_are_never_settled(self) -> None:
        look = self.look({}, {self.A: "2026-01-01T00:00:00Z"})
        self.assertFalse(compose.settled(self.A, "2026-02-01T00:00:00Z", look))

    def test_a_cycle_is_not_settled(self) -> None:
        f = {self.C: compose.Not(compose.Ref(self.C))}
        self.assertFalse(compose.settled(self.C, "2026-02-01T00:00:00Z", self.look(f, {})))
