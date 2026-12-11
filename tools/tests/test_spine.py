"""Atomic, composed or mixed, decided on the elaborated term (composition design §2-§3).

User stories:
- As a contributor, if my statement joins whole claims with logic in raw Lean (`¬ X → ∃ f, …`),
  CI fails and names each claim to pull out as its own statement.
- As a contributor, Goldbach-style statements, whose `→` and `∧` talk about a bound variable,
  are atomic and pass unchanged.
- As the project, the check reads what Lean elaborated, so notation, `≠`, `∉`, `Xor` or
  if-then-else can't hide a composition, and a composed statement's text and term must agree.
- As a maintainer, a full build runs the classifier on the sample, so a Lean or Mathlib bump that
  breaks it fails here and not on contributors.
"""

from __future__ import annotations

import io
import json
import shutil
import subprocess
import tempfile
import unittest
from collections.abc import Sequence
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any, ClassVar

from tools import arginf, compose, incremental, layout, spine
from tools.compose import Bin, Not, Ref


def h(i: int) -> str:
    return f"{i:020x}"


def line(
    x: str, cls: str, formula: str | None = None, pieces: list[dict[str, str]] | None = None
) -> bytes:
    obj = {"hash": x, "class": cls, "formula": formula, "pieces": pieces or []}
    return (json.dumps(obj, ensure_ascii=False) + "\n").encode()


class ParseOutputTests(unittest.TestCase):
    def test_reads_each_class(self) -> None:
        a, b = h(0xA), h(0xB)
        data = (
            line(h(1), "atomic")
            + line(h(2), "composed", f"(and (ref {a}) (not (ref {b})))")
            + line(h(3), "mixed", None, [{"path": ".0", "kind": "leaf", "text": "Nat.Prime 7"}])
        )
        out = spine.parse_output(data, [h(1), h(2), h(3)])
        self.assertEqual(out[h(1)].kind, "atomic")
        self.assertEqual(out[h(2)].formula, Bin("and", Ref(a), Not(Ref(b))))
        self.assertEqual(out[h(3)].pieces, (spine.Piece(".0", "leaf", "Nat.Prime 7"),))

    def test_refuses_anything_unexpected(self) -> None:
        good = line(h(1), "atomic")
        bad_cases: list[tuple[bytes, list[str]]] = [
            (b"", [h(1)]),  # missing
            (good + good, [h(1)]),  # twice
            (line(h(2), "atomic"), [h(1)]),  # not asked for
            (line(h(1), "weird"), [h(1)]),
            (b"not json\n", [h(1)]),
            (good.replace(b"}", b', "extra": 1}'), [h(1)]),
            (line(h(1), "mixed", None, [{"path": "x", "kind": "leaf", "text": "t"}]), [h(1)]),
            (line(h(1), "mixed", None, [{"path": ".0", "kind": "magic", "text": "t"}]), [h(1)]),
            (
                line(h(1), "mixed", None, [{"path": ".0", "kind": "leaf", "text": "t" * 5000}]),
                [h(1)],
            ),
            (line(h(1), "mixed"), [h(1)]),  # mixed with nothing to pull out
            (line(h(1), "atomic", "(ref " + h(2) + ")"), [h(1)]),  # formula on an atom
        ]
        for data, expected in bad_cases:
            with self.subTest(data=data[:80]):
                with self.assertRaises(spine.SpineError):
                    spine.parse_output(data, expected)


class ErrorTests(unittest.TestCase):
    def test_mixed_names_the_pieces_safely(self) -> None:
        r = spine.Result(
            "mixed",
            None,
            None,
            (spine.Piece(".0.0", "leaf", "SAT ∈ P"), spine.Piece(".1", "binder", "::error::x")),
        )
        errors = spine.errors({h(1): r}, {h(1): None})
        text = "\n".join(errors)
        self.assertIn(h(1), text)
        self.assertIn("'SAT ∈ P'", text)
        self.assertIn("arginf.py compose", text)
        for e in errors:  # nothing from the term can start a workflow command
            for ln in e.splitlines():
                self.assertFalse(ln.startswith("::"))

    def test_composed_must_match_text(self) -> None:
        f = Bin("and", Ref(h(0xA)), Ref(h(0xB)))
        ok = spine.Result("composed", f, "(and …)", ())
        self.assertEqual(spine.errors({h(1): ok}, {h(1): f}), [])
        other = spine.Result("composed", Bin("or", Ref(h(0xA)), Ref(h(0xB))), "(or …)", ())
        self.assertIn("different formula", " ".join(spine.errors({h(1): other}, {h(1): f})))

    def test_ite_between_claims_is_refused(self) -> None:
        r = spine.Result(
            "composed", None, f"(ite (ref {h(0xA)}) (ref {h(0xB)}) (ref {h(0xC)}))", ()
        )
        self.assertIn("if-then-else", " ".join(spine.errors({h(1): r}, {h(1): None})))

    def test_atomic_passes(self) -> None:
        self.assertEqual(spine.errors({h(1): spine.Result("atomic", None, None, ())}, {}), [])

    def test_canary_allows_only_the_legacy_mixed(self) -> None:
        legacy = sorted(spine.LEGACY_MIXED)[0]
        mixed = spine.Result("mixed", None, None, (spine.Piece(".0", "leaf", "x"),))
        self.assertEqual(spine.canary_errors({legacy: mixed}), [])
        self.assertTrue(spine.canary_errors({h(1): mixed}))


class TriggerTests(unittest.TestCase):
    def test_changing_the_classifier_builds_the_sample(self) -> None:
        for path in ["tools/spine.py", "tools/lean/Spine.lean"]:
            with self.subTest(path=path):
                self.assertTrue(incremental.plan([path]).full)
        self.assertTrue(incremental.plan(["tools/compose.py"]).lexical_full)


class CliTests(unittest.TestCase):
    def run_main(self, argv: list[str], results: dict[str, spine.Result]) -> tuple[int, str]:
        out, err = io.StringIO(), io.StringIO()

        def fake(hashes: Sequence[str]) -> dict[str, spine.Result]:
            return {x: results[x] for x in hashes}

        with redirect_stdout(out), redirect_stderr(err):
            code = spine.main(argv, classify=fake, root=Path(tempfile.mkdtemp()))
        return code, out.getvalue() + err.getvalue()

    def test_check_fails_on_mixed(self) -> None:
        mixed = spine.Result("mixed", None, None, (spine.Piece(".0", "leaf", "x"),))
        code, text = self.run_main(["check", h(1)], {h(1): mixed})
        self.assertEqual(code, 1)
        self.assertIn("error:", text)

    def test_check_passes_atomic(self) -> None:
        code, _ = self.run_main(["check", h(1)], {h(1): spine.Result("atomic", None, None, ())})
        self.assertEqual(code, 0)

    def test_no_hashes_is_a_no_op(self) -> None:
        code, _ = self.run_main(["check"], {})
        self.assertEqual(code, 0)

    def test_refuses_non_hashes(self) -> None:
        code, _ = self.run_main(["check", "../x"], {})
        self.assertEqual(code, 2)


@unittest.skipUnless(shutil.which("lean"), "needs lean on PATH (core only, no Mathlib)")
class LeanScriptTests(unittest.TestCase):
    """tools/lean/Spine.lean on core-only statements. Run locally before changing the script."""

    CASES: ClassVar[dict[str, tuple[str, str]]] = {
        # name: (prop, expected class)
        "forall_eq": ("∀ n : Nat, n + 0 = n", "atomic"),
        "bound_logic": ("∀ n : Nat, 2 < n → n % 2 = 0 → ∃ p q : Nat, p < n ∧ q < n", "atomic"),
        "raw_implies": ("(2 : Nat) + 2 = 4 → (1 : Nat) < 2", "mixed"),
        "closed_under_binder": ("∀ f : Nat → Nat, f 0 = 0 → (1 : Nat) < 2", "mixed"),
        "vacuous": ("∀ _ : Unit, (1 : Nat) < 2", "mixed"),
        "ne_closed": ("(2 : Nat) ≠ 3", "mixed"),
        "exists_prop": ("∃ _ : (1 : Nat) < 2, (2 : Nat) < 3", "mixed"),
        "true_and": ("True ∧ (1 : Nat) < 2", "mixed"),
        "ite_props": ("if (2 : Nat) < 3 then (1 : Nat) < 2 else (2 : Nat) < 1", "mixed"),
        "ite_bound": ("∀ n : Nat, if n < 3 then n < 5 else 2 < n", "atomic"),
    }

    root: ClassVar[Path]
    hashes: ClassVar[dict[str, str]]
    results: ClassVar[dict[str, spine.Result]]

    @classmethod
    def setUpClass(cls) -> None:
        cls.root = Path(tempfile.mkdtemp())
        (cls.root / "Theorems").mkdir()
        cls.hashes = {
            name: arginf.new_theorem(cls.root, prop, imports=("Init",))
            for name, (prop, _) in cls.CASES.items()
        }
        a, b = cls.hashes["forall_eq"], cls.hashes["bound_logic"]
        cls.hashes["composed"] = arginf.compose_statement(cls.root, f"~{a} -> {b}")
        build = cls.root / "build"
        build.mkdir()
        for x in cls.hashes.values():
            src = cls.root / layout.statement_path(x)
            mod = layout.statement_module(x)
            olean = build / Path(*[p.strip("«»") for p in mod.split(".")]).with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(
                ["lean", "-R", str(cls.root), "-o", str(olean), str(src)],
                check=True,
                env=spine.lean_env(build),
                capture_output=True,
            )
        repo = Path(__file__).resolve().parents[2]
        shutil.copytree(repo / "tools" / "lean", cls.root / "tools" / "lean")
        cls.results = spine.lean_classifier(cls.root, lean_path=build)(list(cls.hashes.values()))

    def test_classes(self) -> None:
        for name, (_, want) in self.CASES.items():
            with self.subTest(name=name):
                self.assertEqual(self.results[self.hashes[name]].kind, want)

    def test_composed_formula_matches_text(self) -> None:
        x = self.hashes["composed"]
        text = (self.root / layout.statement_path(x)).read_text(encoding="utf-8")
        self.assertEqual(self.results[x].formula, arginf.composed_formula(text))

    def test_pieces_are_the_closed_claims(self) -> None:
        r = self.results[self.hashes["raw_implies"]]
        self.assertEqual([p.path for p in r.pieces], [".0", ".1"])

    def test_spine_check_compatible(self) -> None:
        lexical: dict[str, Any] = {}
        for x in self.hashes.values():
            lexical[x] = arginf.composed_formula(
                (self.root / layout.statement_path(x)).read_text(encoding="utf-8")
            )
        mixed = {self.hashes[n] for n, (_, c) in self.CASES.items() if c == "mixed"}
        flagged = {
            e.split()[1] for e in spine.errors(self.results, lexical) if e.startswith("statement ")
        }
        self.assertEqual(flagged, mixed)
        self.assertIsInstance(compose.render(Ref(h(1))), str)


if __name__ == "__main__":
    unittest.main()
