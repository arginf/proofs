"""Tests for `arginf.py port`: a locally compiling Lean file as an attempt (no Lean needed)."""

import contextlib
import io
import os
import tempfile
import unittest
from pathlib import Path

from tools import arginf, layout, port

PROP = "∀ n : Nat, n + 0 = n"

FILE = """import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Basic

/-! # My proof

A module docstring. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 400000

namespace Mine

/-- The lemma. -/
theorem add_zero' (n : Nat) : n + 0 = n := by
  -- trivial
  simp

#eval 1 + 1

end Mine
"""


def statement(root: Path) -> str:
    return arginf.new_theorem(root, PROP, imports=("Init",))


class PortTests(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp())
        (self.root / "Theorems").mkdir()
        self.h = statement(self.root)

    def attempt_text(self, r: port.PortResult) -> str:
        return (self.root / layout.attempt_path(self.h, r.attempt)).read_text(encoding="utf-8")

    def test_ports_a_standard_file_into_a_sealed_attempt(self) -> None:
        r = port.port_file(self.root, self.h, FILE, "Mine.add_zero'")
        self.assertEqual(r.errors, ())
        text = self.attempt_text(r)
        for gone in ("--", "/-", "#eval", "linter.", "public import"):
            self.assertNotIn(gone, text)
        self.assertIn("import Mathlib.Data.Nat.Basic\nimport Mathlib.Order.Basic\n", text)
        self.assertIn("set_option maxHeartbeats 400000", text)
        self.assertIn(f"theorem proof : Theorems.«{self.h}».statement := @Mine.add_zero'", text)
        folder = self.root / layout.attempt_path(self.h, r.attempt)
        self.assertEqual(arginf.check_attempt(folder.parent), [])

    def test_adds_no_section_wide_budget(self) -> None:
        r = port.port_file(self.root, self.h, "theorem t (n : Nat) : n + 0 = n := rfl\n", "t")
        self.assertNotIn("2000000", self.attempt_text(r))

    def test_drops_the_statements_own_import(self) -> None:
        src = f"import {layout.statement_module(self.h)}\ntheorem t (n : Nat) : n + 0 = n := rfl\n"
        r = port.port_file(self.root, self.h, src, "t")
        self.assertEqual(self.attempt_text(r).count(layout.statement_module(self.h)), 1)

    def test_reports_what_a_person_must_fix(self) -> None:
        src = 'import MyProject.Lemmas\ndef s : String := "x"\ntheorem t : 1 = 1 := rfl\n'
        r = port.port_file(self.root, self.h, src, "t")
        joined = "\n".join(r.errors)
        self.assertIn("MyProject.Lemmas", joined)
        self.assertIn("string literal", joined)
        self.assertTrue((self.root / layout.attempt_path(self.h, r.attempt)).is_file())

    def test_reports_dropped_options(self) -> None:
        src = "set_option maxHeartbeats 0 in\ntheorem t (n : Nat) : n + 0 = n := rfl\n"
        r = port.port_file(self.root, self.h, src, "t")
        self.assertTrue(any("maxHeartbeats" in n for n in r.notes), r.notes)
        self.assertNotIn("maxHeartbeats 0", self.attempt_text(r))

    def test_missing_declaration_is_an_error(self) -> None:
        r = port.port_file(self.root, self.h, "theorem t : 1 = 1 := rfl\n", "u")
        self.assertTrue(any("no declaration named `u`" in e for e in r.errors), r.errors)

    def test_refuses_bad_names_and_proof_collisions(self) -> None:
        for bad in ("", "a b", "x;y", "proof", "Foo.proof", "#eval"):
            with self.subTest(bad=bad), self.assertRaises(arginf.ToolError):
                port.port_file(self.root, self.h, "theorem t : 1 = 1 := rfl\n", bad)
        r = port.port_file(
            self.root, self.h, "theorem proof : 1 = 1 := rfl\ntheorem t : 1 = 1 := rfl\n", "t"
        )
        self.assertTrue(any("named `proof`" in e for e in r.errors), r.errors)

    def test_unknown_statement_and_repeat_port(self) -> None:
        with self.assertRaises(arginf.ToolError):
            port.port_file(self.root, "f" * 20, FILE, "Mine.add_zero'")
        port.port_file(self.root, self.h, FILE, "Mine.add_zero'")
        with self.assertRaises(arginf.ToolError):
            port.port_file(self.root, self.h, FILE, "Mine.add_zero'")

    def test_sorry_makes_a_checkpoint(self) -> None:
        r = port.port_file(
            self.root, self.h, "theorem t (n : Nat) : n + 0 = n := by\n  sorry\n", "t"
        )
        self.assertEqual(r.errors, ())
        folder = (self.root / layout.attempt_path(self.h, r.attempt)).parent
        self.assertFalse(arginf.attempt_info(folder)["complete"])

    def test_continues_a_parent(self) -> None:
        first = port.port_file(
            self.root, self.h, "theorem t (n : Nat) : n + 0 = n := by\n  sorry\n", "t"
        )
        r = port.port_file(self.root, self.h, FILE, "Mine.add_zero'", parent=first.attempt)
        self.assertIn(
            f'parent = "{first.attempt}"',
            (self.root / layout.attempt_path(self.h, r.attempt, "attempt.toml")).read_text(),
        )

    def test_cli(self) -> None:
        src = self.root / "Mine.lean"
        src.write_text(FILE, encoding="utf-8")
        out, err = io.StringIO(), io.StringIO()
        cwd = os.getcwd()
        try:
            os.chdir(self.root)
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                code = arginf.main(["port", str(src), self.h, "--decl", "Mine.add_zero'"])
        finally:
            os.chdir(cwd)
        self.assertEqual(code, 0, err.getvalue())
        a = out.getvalue().strip()
        self.assertRegex(a, r"^[0-9a-f]{20}$")
        self.assertIn("presubmit", err.getvalue())
