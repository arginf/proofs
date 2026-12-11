"""Declaration-level slicing: commands, closure, owners and scope replay (pure, no Lean)."""

import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from tools import slicing
from tools.slicing import Command, Node

UP = """\
namespace Foo
open Nat
variable (n : Nat)

def twice := n + n

/-- doc for twice_eq; namespace Bar inside a comment -/
@[simp]
theorem twice_eq : twice n = 2 * n := by
  unfold twice
  omega

section Bar
open List
theorem unused : True := trivial
end Bar

open Nat in
theorem target : twice n = n * 2 := by
  rw [twice_eq]
  omega

end Foo
"""


def nodes(**over: Node) -> dict[str, Node]:
    base = {
        "Foo.twice": Node("Foo.twice", "Up", (), (5, 5)),
        "Foo.twice_eq": Node("Foo.twice_eq", "Up", ("Foo.twice", "Foo.twice_eq._proof_1"), (8, 11)),
        "Foo.twice_eq._proof_1": Node("Foo.twice_eq._proof_1", "Up", ("Foo.twice",)),
        "Foo.unused": Node("Foo.unused", "Up", (), (15, 15)),
        "Foo.target": Node("Foo.target", "Up", ("Foo.twice", "Foo.twice_eq"), (18, 21)),
    }
    base.update(over)
    return base


class MaskTests(unittest.TestCase):
    def test_comments_and_strings_become_spaces_keeping_lines(self) -> None:
        text = 'a -- b\n/- x /- y -/\nz -/ c "s -- t" \'"\' d\n'
        m = slicing.mask(text)
        self.assertEqual(len(m), len(text))
        self.assertEqual(m.count("\n"), text.count("\n"))
        self.assertEqual(m.split(), ["a", "c", "d"])

    def test_primes_in_names_are_not_char_literals(self) -> None:
        self.assertEqual(slicing.mask("h' x' 'a'").split(), ["h'", "x'"])

    def test_unterminated_comment_is_an_error(self) -> None:
        with self.assertRaises(slicing.SliceError):
            slicing.mask("/- open")


class CommandTests(unittest.TestCase):
    def test_commands_of_a_module(self) -> None:
        got = [(c.first, c.last, c.kind, c.name) for c in slicing.commands("Up", UP)]
        self.assertEqual(
            got,
            [
                (1, 1, "namespace", "Foo"),
                (2, 2, "scope", None),
                (3, 3, "scope", None),
                (5, 5, "decl", None),  # the doc comment below is not part of `twice`
                (8, 11, "decl", None),  # `@[simp]` on its own line belongs to the theorem
                (13, 13, "section", "Bar"),
                (14, 14, "scope", None),
                (15, 15, "decl", None),
                (16, 16, "end", "Bar"),
                (18, 21, "decl", None),  # `open Nat in` prefixes the theorem
                (23, 23, "end", "Foo"),
            ],
        )

    def test_mutual_blocks_and_continuations_stay_whole(self) -> None:
        text = (
            "mutual\ndef a : Nat → Nat\n| 0 => 0\n| n+1 => b n\ndef b : Nat → Nat\n"
            "| 0 => 1\n| n+1 => a n\nend\n\ninductive T\n| x\nderiving Repr\n\n"
            "theorem t : True := by\n  trivial\ntermination_by 0\n"
        )
        got = [(c.first, c.last, c.kind) for c in slicing.commands("M", text)]
        self.assertEqual(got, [(1, 8, "decl"), (10, 12, "decl"), (14, 16, "decl")])

    def test_local_attribute_is_scope_and_global_is_not(self) -> None:
        text = "attribute [local simp] f\nattribute [simp] g\n"
        kinds = [c.kind for c in slicing.commands("M", text)]
        self.assertEqual(kinds, ["scope", "attribute"])

    def test_public_section_is_not_a_scope(self) -> None:
        (c,) = slicing.commands("M", "public section\n")
        self.assertEqual(c.kind, "other")

    def test_noncomputable_section(self) -> None:
        (c,) = slicing.commands("M", "noncomputable section Q\n")
        self.assertEqual((c.kind, c.name), ("section", "Q"))


class TrimTests(unittest.TestCase):
    def test_a_comment_opened_on_a_code_line_is_kept_whole(self) -> None:
        text = "def x := 1 /- a\n b -/\n\n/-- doc -/\ntheorem y : True := trivial\n"
        got = [(c.first, c.last) for c in slicing.commands("M", text)]
        self.assertEqual(got, [(1, 2), (5, 5)])


class ClosureTests(unittest.TestCase):
    def test_closure_lists_dependencies_first(self) -> None:
        got = slicing.closure(nodes(), ["Foo.target"])
        self.assertEqual(got, ("Foo.twice", "Foo.twice_eq._proof_1", "Foo.twice_eq", "Foo.target"))

    def test_stop_names_are_listed_but_not_walked(self) -> None:
        got = slicing.closure(nodes(), ["Foo.target"], stop=["Foo.twice_eq"])
        self.assertEqual(got, ("Foo.twice", "Foo.twice_eq", "Foo.target"))

    def test_unknown_names_are_skipped(self) -> None:
        ns = nodes(**{"Foo.x": Node("Foo.x", "Up", ("Nat.add", "Foo.twice"), (1, 1))})
        self.assertEqual(slicing.closure(ns, ["Foo.x", "Nope"]), ("Foo.twice", "Foo.x"))

    def test_cycles_terminate(self) -> None:
        ns = {"a": Node("a", "M", ("b",), (1, 1)), "b": Node("b", "M", ("a",), (2, 2))}
        self.assertEqual(set(slicing.closure(ns, ["a"])), {"a", "b"})


def firsts(g: slicing.Graph) -> list[int]:
    return [c.first for c in g.order]


def deps_of(g: slicing.Graph, first: int) -> list[int]:
    (c,) = [c for c in g.order if c.first == first]
    return [d.first for d in g.units[c].deps]


class CommandsForTests(unittest.TestCase):
    def test_a_closure_maps_to_its_commands(self) -> None:
        names = slicing.closure(nodes(), ["Foo.target"], stop=["Foo.twice_eq"])
        got = slicing.commands_for(nodes(), {"Up": UP}, names)
        self.assertEqual([c.first for c in got], [5, 8, 18])


class GraphTests(unittest.TestCase):
    def test_every_reached_command_is_one_unit_deps_first(self) -> None:
        g = slicing.graph(nodes(), {"Up": UP}, ["Up"], ["Foo.target", "Foo.twice_eq"])
        self.assertEqual(firsts(g), [5, 8, 18])
        self.assertEqual(deps_of(g, 5), [])
        self.assertEqual(deps_of(g, 8), [5])
        self.assertEqual(deps_of(g, 18), [5, 8])
        self.assertEqual(g.statements["Foo.target"].first, 18)
        self.assertEqual(g.units[g.statements["Foo.twice_eq"]].statement, "Foo.twice_eq")
        self.assertIsNone(g.units[g.order[0]].statement)
        self.assertEqual(g.errors, ())

    def test_units_do_not_depend_on_which_statements_are_chosen(self) -> None:
        one = slicing.graph(nodes(), {"Up": UP}, ["Up"], ["Foo.target"])
        two = slicing.graph(nodes(), {"Up": UP}, ["Up"], ["Foo.target", "Foo.twice_eq"])
        self.assertEqual(one.order, two.order)
        self.assertEqual({c: u.deps for c, u in one.units.items()},
                         {c: u.deps for c, u in two.units.items()})  # fmt: skip

    def test_unreached_commands_are_left_out(self) -> None:
        g = slicing.graph(nodes(), {"Up": UP}, ["Up"], ["Foo.twice_eq"])
        self.assertEqual(firsts(g), [5, 8])

    def test_regenerated_names_are_followed_through(self) -> None:
        ns = nodes(
            **{
                "Up._auxLemma.1": Node("Up._auxLemma.1", "Up", ("Foo.twice_eq",)),
                "Foo.target": Node("Foo.target", "Up", ("Up._auxLemma.1",), (18, 21)),
            }
        )
        g = slicing.graph(ns, {"Up": UP}, ["Up"], ["Foo.target"])
        self.assertEqual(deps_of(g, 18), [8])

    def test_order_is_by_module_then_line(self) -> None:
        a = "def a := 1\n"
        b = "def b := a\n\ntheorem t : b = 1 := rfl\n"
        ns = {
            "a": Node("a", "A", (), (1, 1)),
            "b": Node("b", "B", ("a",), (1, 1)),
            "t": Node("t", "B", ("b",), (3, 3)),
        }
        g = slicing.graph(ns, {"A": a, "B": b}, ["A", "B"], ["t"])
        self.assertEqual([(c.module, c.first) for c in g.order], [("A", 1), ("B", 1), ("B", 3)])

    def test_statement_without_range_is_an_error(self) -> None:
        ns = nodes(**{"Foo.target": Node("Foo.target", "Up", ())})
        with self.assertRaises(slicing.SliceError):
            slicing.graph(ns, {"Up": UP}, ["Up"], ["Foo.target"])

    def test_range_outside_any_command_is_reported(self) -> None:
        ns = nodes(**{"Foo.unused": Node("Foo.unused", "Up", (), (900, 900))})
        g = slicing.graph(ns, {"Up": UP}, ["Up"], ["Foo.target"])
        self.assertEqual(len(g.errors), 1)
        self.assertIn("Foo.unused", g.errors[0])


class RenderTests(unittest.TestCase):
    def test_scope_is_replayed_around_each_command(self) -> None:
        index = slicing.commands("Up", UP)
        pick = [c for c in index if c.first in (18,)]
        self.assertEqual(
            slicing.render("Up", UP, pick),
            "namespace Foo\nopen Nat\nvariable (n : Nat)\n\nopen Nat in\n"
            "theorem target : twice n = n * 2 := by\n  rw [twice_eq]\n  omega\n\nend Foo\n",
        )

    def test_closed_sections_are_not_replayed_and_reopened_ones_are(self) -> None:
        index = slicing.commands("Up", UP)
        pick = [c for c in index if c.first in (5, 15, 18)]
        out = slicing.render("Up", UP, pick)
        self.assertEqual(out.count("namespace Foo"), 1)
        self.assertEqual(out.count("open List"), 1)
        self.assertIn("section Bar\nopen List\n\ntheorem unused : True := trivial\n\nend Bar", out)
        self.assertLess(out.index("end Bar"), out.index("theorem target"))
        self.assertTrue(out.endswith("end Foo\n"))

    def test_scope_lines_added_later_in_a_frame_are_written_once(self) -> None:
        text = "namespace A\ndef x := 1\nopen Nat\ndef y := 2\nend A\n"
        out = slicing.render("M", text, slicing.commands("M", text))
        self.assertEqual(out, "namespace A\n\ndef x := 1\n\nopen Nat\n\ndef y := 2\n\nend A\n")

    def test_nothing_selected_is_empty(self) -> None:
        self.assertEqual(slicing.render("Up", UP, []), "")

    def test_other_modules_commands_are_ignored(self) -> None:
        c = Command("Other", 18, 21, "decl")
        self.assertEqual(slicing.render("Up", UP, [c]), "")


UP2 = """\
namespace Baz

private theorem aux (n : Nat) : n + 0 = n := Nat.add_zero n

def f (n : Nat) : Nat := n + 0

theorem f_eq (n : Nat) : f n = n := aux n

attribute [simp] f_eq

theorem g (n : Nat) : f (f n) = n := by
  simp

end Baz
"""

AUX = "_private.Up2.0.Baz.aux"


def nodes2() -> dict[str, Node]:
    return {
        AUX: Node(AUX, "Up2", (), (3, 3)),
        "Baz.f": Node("Baz.f", "Up2", (), (5, 5)),
        "Baz.f_eq": Node("Baz.f_eq", "Up2", ("Baz.f", AUX), (7, 7)),
        "Baz.g": Node("Baz.g", "Up2", ("Baz.f", "Baz.f_eq"), (11, 12)),
    }


class AttributeAndPrivateTests(unittest.TestCase):
    def test_unmangle(self) -> None:
        self.assertEqual(slicing.unmangle(AUX), "Baz.aux")
        self.assertEqual(slicing.unmangle("_private.A.B.0.x"), "x")
        self.assertEqual(slicing.unmangle("Baz.f"), "Baz.f")

    def test_a_global_attribute_is_a_unit_that_later_users_import(self) -> None:
        g = slicing.graph(nodes2(), {"Up2": UP2}, ["Up2"], ["Baz.g", "Baz.f_eq"])
        self.assertEqual(firsts(g), [3, 5, 7, 9, 11])
        self.assertEqual(deps_of(g, 9), [7])
        self.assertEqual(deps_of(g, 11), [5, 7, 9])

    def test_an_attribute_nobody_needs_is_dropped(self) -> None:
        ns = nodes2()
        ns["Baz.g"] = Node("Baz.g", "Up2", (), (11, 12))
        g = slicing.graph(ns, {"Up2": UP2}, ["Up2"], ["Baz.g"])
        self.assertEqual(firsts(g), [11])

    def test_an_attribute_never_reaches_code_before_it(self) -> None:
        text = UP2.replace("attribute [simp] f_eq\n", "\n").replace(
            "end Baz\n", "attribute [simp] f_eq\n\nend Baz\n"
        )
        g = slicing.graph(nodes2(), {"Up2": text}, ["Up2"], ["Baz.g"])
        self.assertEqual(deps_of(g, 11), [5, 7])
        self.assertEqual(firsts(g), [3, 5, 7, 11])

    def test_private_names_used_outside_their_command_are_publicized(self) -> None:
        g = slicing.graph(nodes2(), {"Up2": UP2}, ["Up2"], ["Baz.g"])
        self.assertEqual(g.publicize, (AUX,))

    def test_a_publicized_name_clashing_with_a_public_one_is_an_error(self) -> None:
        ns = nodes2()
        ns["Baz.aux"] = Node("Baz.aux", "Up2", (), (5, 5))
        g = slicing.graph(ns, {"Up2": UP2}, ["Up2"], ["Baz.g"])
        self.assertTrue(any("Baz.aux" in e for e in g.errors), g.errors)

    def test_render_drops_private_only_where_asked(self) -> None:
        index = slicing.commands("Up2", UP2)
        aux = [c for c in index if c.first == 3]
        self.assertIn("\ntheorem aux", slicing.render("Up2", UP2, aux, publicize=aux))
        self.assertIn("private theorem aux", slicing.render("Up2", UP2, aux))
        attrs = "@[simp] protected private def x := 1\n"
        (c,) = slicing.commands("M", attrs)
        self.assertEqual(slicing.render("M", attrs, [c], [c]), "@[simp] protected def x := 1\n")


UP3 = """\
structure Foo where
  n : Nat

def Foo.double (x : Foo) : Nat := 2 * x.n

theorem Foo.double_eq (x : Foo) : x.double = x.n + x.n := by
  unfold Foo.double
  omega

theorem uses_root (x : Foo) : x.double = 2 * x.n := rfl
"""


def nodes3() -> dict[str, Node]:
    return {
        "Foo": Node("Foo", "Up3", (), (1, 2)),
        "Foo.mk": Node("Foo.mk", "Up3", ("Foo",), (1, 2)),
        "Foo.n": Node("Foo.n", "Up3", ("Foo",), (2, 2)),
        "Foo.double": Node("Foo.double", "Up3", ("Foo", "Foo.n"), (4, 4)),
        "Foo.double_eq": Node("Foo.double_eq", "Up3", ("Foo", "Foo.double", "Foo.n"), (6, 8)),
        "uses_root": Node("uses_root", "Up3", ("Foo", "Foo.double", "Foo.n"), (10, 10)),
    }


class RenderNamespaceTests(unittest.TestCase):
    def test_origin_namespace(self) -> None:
        self.assertEqual(
            slicing.origin_namespace("lin-gerstenhaber"), "Imported.«lin-gerstenhaber»"
        )
        for bad in ("", "Lin", "a»b", "a b", "-x"):
            with self.subTest(bad=bad), self.assertRaises(slicing.SliceError):
                slicing.origin_namespace(bad)

    def test_render_wraps_in_the_origin_namespace(self) -> None:
        (c,) = [c for c in slicing.commands("Up3", UP3) if c.first == 4]
        self.assertEqual(
            slicing.render("Up3", UP3, [c], namespace=slicing.origin_namespace("lin")),
            "namespace Imported.«lin»\n\ndef Foo.double (x : Foo) : Nat := 2 * x.n\n\n"
            "end Imported.«lin»\n",
        )


@unittest.skipUnless(shutil.which("lean"), "needs lean on PATH (core only)")
class LeanRenderTests(unittest.TestCase):
    def test_dot_notation_works_across_units_in_the_origin_namespace(self) -> None:
        g = slicing.graph(nodes3(), {"Up3": UP3}, ["Up3"], ["Foo.double_eq", "uses_root"])
        self.assertEqual(firsts(g), [1, 4, 6, 10])
        self._compile(g, nodes3(), "Up3", UP3, slicing.origin_namespace("lin"))

    def test_every_unit_compiles_against_its_deps(self) -> None:
        g = slicing.graph(nodes(), {"Up": UP}, ["Up"], ["Foo.target", "Foo.twice_eq"])
        self._compile(g, nodes(), "Up", UP, slicing.origin_namespace("lin"))

    def test_global_attributes_and_publicized_privates_compile(self) -> None:
        g = slicing.graph(nodes2(), {"Up2": UP2}, ["Up2"], ["Baz.g", "Baz.f_eq"])
        self.assertEqual(g.publicize, (AUX,))
        self._compile(g, nodes2(), "Up2", UP2, slicing.origin_namespace("lin"))

    def _compile(
        self, g: slicing.Graph, ns: dict[str, Node], module: str, text: str, space: str
    ) -> None:
        public = slicing.commands_for(ns, {module: text}, g.publicize)
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            for i, c in enumerate(g.order):
                head = "".join(f"import U{g.order.index(x)}\n" for x in g.units[c].deps)
                body = slicing.render(module, text, [c], public, space)
                (root / f"U{i}.lean").write_text(head + "\n" + body, encoding="utf-8")
                run = subprocess.run(
                    ["lean", "-o", f"U{i}.olean", f"U{i}.lean"],
                    cwd=root, capture_output=True, text=True, check=False,
                    env={"LEAN_PATH": str(root) + ":" + _libdir(), "PATH": _path()},
                )  # fmt: skip
                self.assertEqual(run.returncode, 0, body + run.stdout + run.stderr)


def _libdir() -> str:
    out = subprocess.run(["lean", "--print-libdir"], capture_output=True, text=True, check=True)
    return out.stdout.strip()


def _path() -> str:
    lean = shutil.which("lean")
    assert lean is not None
    return str(Path(lean).parent)


if __name__ == "__main__":
    unittest.main()
