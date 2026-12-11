"""The external-proof importer's pure parts: request, extract, module graph, plan, port."""

import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any

from tools import guard, importer, safety

COMMIT = "54c3e27589c55fa18f8679ef01b1e30feb2a9915"
MATHLIB = "07977d2921637684e9ecdf70fc1927570233637d"
H = "13e0458e0e6e321565c9"


def request(**over: Any) -> dict[str, Any]:
    raw: dict[str, Any] = {
        "origin": "lin-gerstenhaber",
        "name": "Gerstenhaber dimension bound (Y.-c. Lin)",
        "repository": "https://github.com/lin522026298/three-commuting-matrices",
        "commit": COMMIT,
        "license": "MIT",
        "copyright": "Copyright (c) 2026 Yan-cheng Lin",
        "by": ["Yan-cheng Lin"],
        "date": "2026-11",
        "lean": "leanprover/lean4:v4.36.0-rc2",
        "mathlib": MATHLIB,
        "target": "Gerstenhaber.finrank_adjoin_triple_le",
        "module": "Solution",
        "statement": H,
    }
    raw.update(over)
    return {k: v for k, v in raw.items() if v is not None}


class RequestTests(unittest.TestCase):
    def test_a_valid_request_parses_into_a_dataclass(self) -> None:
        req, errors = importer.parse_request(request())
        self.assertEqual(errors, [])
        assert req is not None
        self.assertIsInstance(req, importer.ImportRequest)
        self.assertEqual(req.by, ("Yan-cheng Lin",))
        self.assertEqual(req.commit, COMMIT)
        self.assertEqual(req.target, "Gerstenhaber.finrank_adjoin_triple_le")

    def test_date_is_optional(self) -> None:
        req, errors = importer.parse_request(request(date=None))
        self.assertEqual(errors, [])
        assert req is not None
        self.assertIsNone(req.date)

    def test_every_field_is_checked_strictly(self) -> None:
        bad = {
            "origin": "Lin Gerstenhaber",
            "repository": "https://gitlab.com/x/y",
            "commit": "main",
            "license": "GPL-3.0",
            "copyright": "a\u202eb",
            "by": [],
            "date": "2026-13",
            "lean": "nightly; rm -rf /",
            "mathlib": "master",
            "target": "foo bar",
            "statement": "../x",
            "name": "",
            "module": "../Solution",
        }
        for key, value in bad.items():
            with self.subTest(key=key):
                req, errors = importer.parse_request(request(**{key: value}))
                self.assertIsNone(req)
                self.assertTrue(any(key in e for e in errors), errors)

    def test_missing_and_unknown_keys_are_refused(self) -> None:
        raw = request()
        del raw["license"]
        self.assertTrue(any("license" in e for e in importer.parse_request(raw)[1]))
        self.assertTrue(any("unknown" in e for e in importer.parse_request(request(extra="x"))[1]))


def row(name: str, module: str, **over: Any) -> str:
    r: dict[str, Any] = {
        "name": name,
        "kind": "theorem",
        "module": module,
        "internal": False,
        "users": 1,
        "crossModuleUsers": 0,
        "typeSize": 100,
        "as": "inside",
    }
    r.update(over)
    return json.dumps(r)


def ok(text: str, **over: Any) -> dict[str, Any]:
    """Fields of an importable theorem: placed outside attempts, atomic, with statement text."""
    return {"as": "direct", "class": "atomic", "statement": text, **over}


EXTRACT = "\n".join(
    [
        row("T.target", "Solution", line=40, **ok("∀ n : Nat, n + 0 = n")),
        row("A.lemA", "A", crossModuleUsers=2, line=3, **ok("∀ n : Nat, 0 + n = n")),
        row("A.helper", "A"),
        row("B.lemB", "B", unfoldedSize=900, **ok("∀ n : Nat, n * 1 = n", **{"as": "unfolded"})),
        row("B.lemB2", "B", **ok("∀ n : Nat, 1 * n = n")),
        row("B.notext", "B", **{"as": "direct", "class": "atomic"}),
        row("B.unsafe", "B", **ok("True := by exact trivial\ntheorem x : True")),
        row("C.inner", "C"),
        row("C.mixed", "C", **{"as": "direct", "class": "mixed"}),
        row("C.def", "C", kind="def", **{"as": None}),
        row("C._proof_1", "C", internal=True),
        row("_private.C.0.C.aux._proof_1_1", "C", internal=True),
    ]
)


class ExtractTests(unittest.TestCase):
    def test_rows_parse_into_dataclasses(self) -> None:
        decls, errors = importer.parse_extract(EXTRACT)
        self.assertEqual(errors, [])
        self.assertEqual(len(decls), 12)
        d = decls[3]
        self.assertIsInstance(d, importer.Decl)
        self.assertEqual(
            (d.name, d.module, d.placement, d.cls), ("B.lemB", "B", "unfolded", "atomic")
        )
        self.assertEqual(d.statement, "∀ n : Nat, n * 1 = n")
        self.assertEqual((decls[0].line, decls[2].line, decls[2].statement), (40, None, None))

    def test_malformed_rows_are_reported_and_dropped(self) -> None:
        bad = [
            "not json",
            row("x y", "A"),
            row("X.ok", "../A"),
            row("X.line", "A", line=0),
            row("X.text", "A", statement=7),
            row("X.long", "A", statement="x" * 20001),
        ]
        decls, errors = importer.parse_extract(EXTRACT + "\n" + "\n".join(bad))
        self.assertEqual(len(decls), 12)
        self.assertEqual(len(errors), 6)

    def test_deps_and_range_parse(self) -> None:
        text = row("A.x", "A", deps=["A.y", "_private.A.0.A.z"], range=[3, 9])
        (d,), errors = importer.parse_extract(text)
        self.assertEqual(errors, [])
        self.assertEqual(d.deps, ("A.y", "_private.A.0.A.z"))
        self.assertEqual(d.range, (3, 9))

    def test_deps_and_range_are_optional(self) -> None:
        (d,), _ = importer.parse_extract(row("A.x", "A"))
        self.assertEqual((d.deps, d.range), ((), None))

    def test_duplicate_deps_keep_first_seen_order(self) -> None:
        (d,), _ = importer.parse_extract(row("A.x", "A", deps=["A.b", "A.a", "A.b"]))
        self.assertEqual(d.deps, ("A.b", "A.a"))

    def test_bad_deps_and_ranges_are_refused(self) -> None:
        bad: dict[str, dict[str, Any]] = {
            "deps not a list": {"deps": "A.y"},
            "dep not a name": {"deps": ["A.y", "x y"]},
            "dep not a string": {"deps": [7]},
            "too many deps": {"deps": [f"A.d{i}" for i in range(importer.MAX_DEPS + 1)]},
            "range not a pair": {"range": [3]},
            "range zero": {"range": [0, 2]},
            "range reversed": {"range": [5, 2]},
            "range bool": {"range": [True, 2]},
        }
        for label, over in bad.items():
            with self.subTest(label):
                decls, errors = importer.parse_extract(row("A.x", "A", **over))
                self.assertEqual((decls, len(errors)), ([], 1))


SOURCES = {
    "Solution": "module\n\npublic import B\npublic import C\n\npublic section\n",
    "A": "module\n\npublic import Mathlib.Data.Matrix.Basic\n",
    "B": "module\n\npublic import A\nimport Lean.Elab.Tactic.Omega\n",
    "C": "module\n\npublic import A\n",
    "Unused": "module\n\npublic import A\n",
}


class GraphTests(unittest.TestCase):
    def test_module_imports_keep_only_library_modules(self) -> None:
        self.assertEqual(importer.module_imports(SOURCES["B"], set(SOURCES)), ["A"])
        self.assertEqual(importer.module_imports(SOURCES["Solution"], set(SOURCES)), ["B", "C"])

    def test_topological_order_is_deterministic(self) -> None:
        graph = {m: importer.module_imports(t, set(SOURCES)) for m, t in SOURCES.items()}
        order = importer.topo_order(graph)
        self.assertEqual(order, ["A", "B", "C", "Solution", "Unused"])
        for m, deps in graph.items():
            for d in deps:
                self.assertLess(order.index(d), order.index(m))

    def test_a_cycle_is_an_error(self) -> None:
        with self.assertRaises(importer.ImportPlanError):
            importer.topo_order({"A": ["B"], "B": ["A"]})


class PlanTests(unittest.TestCase):
    def setUp(self) -> None:
        req, _ = importer.parse_request(request(target="T.target"))
        assert req is not None
        self.req = req
        self.decls, _ = importer.parse_extract(EXTRACT)
        self.graph = {m: importer.module_imports(t, set(SOURCES)) for m, t in SOURCES.items()}

    def plan(self, cap: int = 50) -> importer.Plan:
        return importer.plan(self.req, self.decls, self.graph, max_statements=cap)

    def test_statements_are_the_target_and_every_atomic_or_composed_lemma(self) -> None:
        p = self.plan()
        names = [s.decl for s in p.statements]
        self.assertEqual(names, ["A.lemA", "B.lemB", "B.lemB2", "T.target"])
        self.assertEqual(p.statements[-1].hash, H)  # the target keeps its existing statement
        self.assertTrue(all(s.hash is None for s in p.statements[:-1]))
        self.assertIn("C.mixed", p.skipped)  # mixed: split later by decompose, never imported raw
        self.assertIn("B.notext", p.skipped)  # no statement text: stays inside its attempt
        self.assertIn("B.unsafe", p.skipped)  # text our statement rules refuse: stays inside
        self.assertNotIn("C._proof_1", p.skipped)  # internal details are never candidates
        self.assertFalse(any(n.startswith("_private") for n in p.skipped))

    def test_modules_are_grouped_into_chunks_owned_by_statement_modules(self) -> None:
        p = self.plan()
        by_owner = {c.owner: c.modules for c in p.chunks}
        self.assertEqual(by_owner, {"A": ("A",), "B": ("B",), "Solution": ("C", "Solution")})
        self.assertNotIn("Unused", [m for c in p.chunks for m in c.modules])
        deps = {c.owner: c.imports for c in p.chunks}
        self.assertEqual(deps, {"A": (), "B": ("A",), "Solution": ("A", "B")})

    def test_chunks_are_acyclic_and_in_order(self) -> None:
        p = self.plan()
        seen: set[str] = set()
        for c in p.chunks:
            self.assertTrue(set(c.imports) <= seen, c)
            seen.add(c.owner)

    def test_each_chunk_carries_its_first_statement_and_others_get_thin_attempts(self) -> None:
        p = self.plan()
        carriers = {s.decl: s.carries_chunk for s in p.statements}
        self.assertEqual(
            carriers, {"A.lemA": "A", "B.lemB": "B", "B.lemB2": None, "T.target": "Solution"}
        )
        thin = next(s for s in p.statements if s.decl == "B.lemB2")
        self.assertEqual(thin.chunk, "B")

    def test_batches_respect_the_cap_and_dependency_order(self) -> None:
        p = self.plan(cap=2)
        self.assertEqual([[s.decl for s in b] for b in p.batches],
                         [["A.lemA", "B.lemB"], ["B.lemB2", "T.target"]])  # fmt: skip
        with self.assertRaises(importer.ImportPlanError):
            self.plan(cap=0)

    def test_the_target_must_be_in_the_extract(self) -> None:
        req, _ = importer.parse_request(request(target="Nope.missing"))
        assert req is not None
        with self.assertRaises(importer.ImportPlanError):
            importer.plan(req, self.decls, self.graph)


UPSTREAM = """module

public import Mathlib.Data.Matrix.Basic
import Lean.Elab.Tactic.Omega

/-!
# Header docs, with a "quote"
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000 in
/-- A docstring. -/
theorem lem (n : ℕ) : n + 0 = n := by
  simp -- trailing comment

namespace Foo

noncomputable section

private theorem aux : True := trivial

@[simp] theorem bar : True := aux

attribute [local instance] Classical.propDecidable

@[instance_reducible] def baz : ℕ := 1

#print axioms bar
"""


class PortTests(unittest.TestCase):
    def setUp(self) -> None:
        self.out = importer.port_module("Upstream.Mod", UPSTREAM)

    def test_comments_docs_and_module_system_markers_are_removed(self) -> None:
        code = self.out.code
        for gone in ("/-", "--", "docstring", "Header docs", "module\n", "@[expose]",
                     "public section", "import ", "#print"):  # fmt: skip
            with self.subTest(gone=gone):
                self.assertNotIn(gone, code)

    def test_options_are_kept_only_within_our_caps(self) -> None:
        code = self.out.code
        self.assertIn("set_option maxHeartbeats 800000 in", code)
        self.assertNotIn("autoImplicit", code)
        self.assertNotIn("linter", code)

    def test_each_module_gets_a_larger_heartbeat_budget_within_our_caps(self) -> None:
        lines = self.out.code.splitlines()
        self.assertEqual(lines[0], "section")
        for name, value in importer.IMPORT_HEARTBEATS.items():
            with self.subTest(name=name):
                self.assertIn(f"set_option {name} {value}", lines[1:4])
                self.assertLessEqual(value, safety.OPTION_CAPS[name])
        self.assertEqual(safety.attempt_errors("x", "import Mathlib\n\n" + self.out.code), [])

    def test_open_scopes_are_closed_at_the_end(self) -> None:
        lines = self.out.code.rstrip().splitlines()
        self.assertEqual(lines[-4:], ["end", "end Foo", "end", "end"])  # innermost first
        self.assertTrue(lines[0].startswith("section"))

    def test_local_attribute_commands_are_kept_as_they_are(self) -> None:
        self.assertIn("attribute [local instance] Classical.propDecidable", self.out.code)
        self.assertNotIn("attribute", " ".join(self.out.issues))

    def test_instance_reducible_becomes_reducible_and_is_listed(self) -> None:
        self.assertIn("@[reducible] def baz", self.out.code)
        self.assertNotIn("instance_reducible", self.out.code)
        self.assertEqual(self.out.issues, ())
        self.assertEqual(len(self.out.rewrites), 1)
        self.assertIn("Upstream.Mod", self.out.rewrites[0])  # names the module and line
        self.assertIn("@[reducible]", self.out.rewrites[0])

    def test_global_attribute_commands_become_local_and_are_listed(self) -> None:
        src = (
            "structure S where\n  n : Nat\n\ndef S.f (s : S) : Nat := s.n\n\n"
            "attribute [instance, simp] S.f\n  S.mk\n\nattribute [reducible] S.f in\n"
            "theorem t : True := trivial\n"
        )
        out = importer.port_module("M", src)
        self.assertIn("attribute [local simp] S.f S.mk\n", out.code)
        self.assertIn("attribute [reducible] S.f in", out.code)  # already scoped
        self.assertNotIn("\n  S.mk", out.code)  # the continuation line went with it
        self.assertEqual(out.issues, ())
        self.assertEqual(len(out.rewrites), 1)
        self.assertEqual(safety.attempt_errors("x", "import Mathlib\n\n" + out.code), [])

    def test_global_instance_attributes_stay_global_as_instance_declarations(self) -> None:
        src = (
            "structure T (K : Type) where\n  C : Type\n"
            "  [g : AddCommGroup C]\n  [m : Inhabited C]\n\n"
            "attribute [instance] T.g T.m\n  «T».«m»\n\ndef after : Nat := 1\n"
        )
        out = importer.port_module("M", src)
        self.assertIn("@[instance] abbrev instImport_T_g := @T.g\n", out.code)
        self.assertIn("@[instance] abbrev instImport_T_m := @T.m\n", out.code)
        self.assertIn("@[instance] abbrev instImport_T_m_2 := @«T».«m»\n", out.code)
        self.assertNotIn("attribute", out.code)
        self.assertIn("def after", out.code)
        self.assertEqual(out.issues, ())
        self.assertEqual(safety.attempt_errors("x", "import Mathlib\n\n" + out.code), [])

    def test_attribute_commands_it_cannot_make_safe_stay_issues(self) -> None:
        for line in ("attribute [init] f", "attribute [instance 100] f", "attribute [-simp] f"):
            with self.subTest(line=line):
                out = importer.port_module("M", f"def f : Nat := 1\n{line}\n")
                self.assertIn(line, out.code)
                self.assertTrue(any("attribute" in i for i in out.issues), out.issues)
                self.assertEqual(out.rewrites, ())

    def test_other_attributes_it_cannot_make_safe_stay_issues(self) -> None:
        out = importer.port_module("M", "@[implemented_by g] def f : Nat := 1\n")
        self.assertIn("implemented_by", " ".join(out.issues))

    def test_private_names_are_listed_for_collision_checks(self) -> None:
        self.assertEqual(self.out.privates, ("aux",))

    def test_the_module_tactic_survives_and_only_the_module_header_is_dropped(self) -> None:
        text = (
            "module\n\npublic import Mathlib.Tactic\n\n"
            "theorem t (a b : Int) (u : Int) : a • u + b • u - a • u - b • u = 0 := by\n"
            "  have h : True := by\n    trivial\n  module\n"
        )
        code = importer.port_module("M", text).code
        self.assertIn("\n  module\n", code)
        self.assertFalse(any(ln.strip() == "module" and not ln.startswith(" ")
                             for ln in code.splitlines()))  # fmt: skip

    def test_clean_upstream_ports_to_allowlisted_code(self) -> None:
        clean = UPSTREAM.split("attribute")[0]
        out = importer.port_module("M", clean)
        self.assertEqual(out.issues, ())
        self.assertEqual(safety.attempt_errors("x", "import Mathlib\n\n" + out.code), [])

    def test_other_allowlist_refusals_are_issues_too(self) -> None:
        out = importer.port_module("M", "abbrev Foo.native : Nat := 1\n")
        self.assertEqual(len(out.issues), 1)
        self.assertIn("native", out.issues[0])

    def test_dropped_options_that_can_matter_are_issues(self) -> None:
        issues = " ".join(self.out.issues)
        self.assertNotIn("autoImplicit", issues)  # style only: harmless
        self.assertNotIn("linter", issues)
        out = importer.port_module(
            "M", "set_option maxHeartbeats 0 in\ntheorem t : True := trivial\n"
        )
        self.assertIn("maxHeartbeats was dropped", " ".join(out.issues))

    def test_strings_and_quotations_are_issues(self) -> None:
        out = importer.port_module("M", 'def s : String := "x"\ndef n := `foo\n')
        self.assertEqual(len(out.issues), 2)


if __name__ == "__main__":
    unittest.main()


class SourcesTests(unittest.TestCase):
    """The sources.toml entries an import adds: origin, cited statements, external proofs."""

    def setUp(self) -> None:
        import tempfile
        from pathlib import Path

        from tools import arginf
        from tools.tests.test_sources import prove

        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.root = Path(self._tmp.name)
        self.target = arginf.new_theorem(self.root, "∀ n : Nat, n + 0 = n", ("Init",))
        self.lemma = arginf.new_theorem(self.root, "∀ n : Nat, 0 + n = n", ("Init",))
        self.a_target = prove(self.root, self.target)
        self.a_lemma = prove(self.root, self.lemma, "intro n\n  simp")
        req, _ = importer.parse_request(request(statement=self.target))
        assert req is not None
        self.req = req
        self.placed = (
            importer.Placed("Lin.lemma_one", "Lin.Basic", self.lemma, self.a_lemma, line=12),
            importer.Placed(req.target, "Lin.Main", self.target, self.a_target),
        )
        self.existing = (
            '[statements."' + self.target + '"]\n'
            'title = "Gerstenhaber problem"\n'
            'references = ["https://en.wikipedia.org/wiki/Gerstenhaber%27s_theorem"]\n'
            'solved = { note = "Yes.", references = ["https://doi.org/10.5281/zenodo.24346423"] }\n'
        )

    def render(self, existing: str) -> tuple[str, list[str], Any]:
        from tools import sources

        (self.root / sources.SOURCES_FILE).write_text(existing, encoding="utf-8")
        srcs, errors = sources.load(self.root)
        self.assertEqual(errors, [])
        text, issues = importer.render_sources(self.req, self.placed, srcs)
        (self.root / sources.SOURCES_FILE).write_text(existing + text, encoding="utf-8")
        return text, issues, sources.load(self.root)

    def test_the_rendered_entries_pass_the_sources_checks(self) -> None:
        _text, issues, (got, errors) = self.render(self.existing)
        self.assertEqual(issues, [])
        self.assertEqual(errors, [])
        o = got.origins["lin-gerstenhaber"]
        self.assertEqual((o.commit, o.lean, o.mathlib), (COMMIT, self.req.lean, MATHLIB))
        self.assertEqual(set(got.externals), {self.a_target, self.a_lemma})
        x = got.externals[self.a_lemma]
        self.assertEqual((x.statement, x.by, x.license), (self.lemma, ("Yan-cheng Lin",), "MIT"))
        self.assertEqual(
            x.references,
            (f"{self.req.repository}/blob/{COMMIT}/Lin/Basic.lean#L12",),
        )

    def test_every_new_statement_is_cited_and_marked_solved_with_upstream_versions(self) -> None:
        _text, _issues, (got, _errors) = self.render(self.existing)
        c = got.citations[self.lemma]
        assert c.origin is not None and c.solved is not None
        self.assertEqual((c.decl, c.file, c.line), ("Lin.lemma_one", "Lin/Basic.lean", 12))
        self.assertIn("Lin.lemma_one", c.solved.note)
        self.assertIn("v4.36.0-rc2", c.solved.note)
        self.assertIn(MATHLIB[:12], c.solved.note)
        self.assertEqual(c.solved.by, ("Yan-cheng Lin",))
        self.assertEqual(c.solved.date, "2026-11")

    def test_existing_entries_are_left_alone(self) -> None:
        text, _issues, (got, _errors) = self.render(self.existing)
        self.assertNotIn(f'[statements."{self.target}"]', text)
        self.assertEqual(got.citations[self.target].title, "Gerstenhaber problem")

    def test_an_existing_entry_without_solved_is_reported_for_a_person(self) -> None:
        bare = self.existing.split("solved =")[0]
        from tools import sources

        (self.root / sources.SOURCES_FILE).write_text(bare, encoding="utf-8")
        srcs, _ = sources.load(self.root)
        _text, issues = importer.render_sources(self.req, self.placed, srcs)
        self.assertTrue(any(self.target in i and "solved" in i for i in issues), issues)

    def test_a_clashing_origin_is_reported_and_not_rewritten(self) -> None:
        clash = (
            "[origins.lin-gerstenhaber]\n"
            'name = "Other"\n'
            'url = "https://github.com/someone/else"\n'
            f'commit = "{COMMIT}"\n'
            'license = "MIT"\n'
            'changes = "x"\n'
        )
        text, issues, _ = self.render(clash + self.existing)
        self.assertNotIn("[origins.", text)
        self.assertTrue(any("origin lin-gerstenhaber" in i for i in issues), issues)

    def test_text_is_escaped_so_names_cannot_inject_toml(self) -> None:
        req, errors = importer.parse_request(
            request(statement=self.target, name='Lin "x"\\ = 1', copyright='© "Lin"')
        )
        self.assertEqual(errors, [])
        assert req is not None
        self.req = req
        _text, _issues, (got, errors) = self.render(self.existing)
        self.assertEqual(errors, [])
        self.assertEqual(got.origins["lin-gerstenhaber"].name, 'Lin "x"\\ = 1')

    def test_malformed_hashes_are_refused(self) -> None:
        from tools import sources

        bad = (importer.Placed("X.y", "X", '"]\n[x', self.a_lemma),)
        with self.assertRaises(importer.ImportPlanError):
            importer.render_sources(self.req, bad, sources.Sources())

    def test_a_long_name_falls_back_to_a_short_note(self) -> None:
        req, errors = importer.parse_request(request(name="N" * 200))
        self.assertEqual(errors, [])
        assert req is not None
        note = importer.solved_note(req, "D" * 300)
        self.assertLessEqual(len(note), 500)
        self.assertIn("v4.36.0-rc2", note)


FORM = """### Origin key

lin-gerstenhaber

### Name

Gerstenhaber dimension bound (Y.-c. Lin)

### Repository

https://github.com/lin522026298/three-commuting-matrices

### Commit

{commit}

### Licence (SPDX)

MIT

### Copyright line

Copyright (c) 2026 Yan-cheng Lin

### Authors (one per line, as the source names them)

Yan-cheng Lin
Second Author

### Date of the proof

_No response_

### Lean toolchain

leanprover/lean4:v4.36.0-rc2

### Mathlib commit

{mathlib}

### Root module

Solution

### Target declaration

Gerstenhaber.finrank_adjoin_triple_le

### Statement hash

{h}
"""


class StylizedTitleTests(unittest.TestCase):
    """A stylized title upstream gives a declaration becomes the cited sources.toml title."""

    H, A = "a" * 20, "b" * 20

    def test_bold_docstring_titles_are_taken_and_others_keep_the_name(self) -> None:
        texts = {
            "Up.A": "/-- **Column volumes are minors**: more. -/\ntheorem cv : True := trivial\n",
            "Up.B": "/-- A description. -/\ntheorem pr : True := trivial\n",
        }
        placed = (
            importer.Placed("Up.cv", "Up.A", self.H, self.A, line=2),
            importer.Placed("Up.pr", "Up.B", self.H, self.A, line=2),
            importer.Placed("Up.nl", "Up.B", self.H, self.A),
            importer.Placed("Up.gone", "Up.Missing", self.H, self.A, line=2),
        )
        got = importer.with_titles(placed, texts)
        self.assertEqual([p.title for p in got], ["Column volumes are minors", None, None, None])
        self.assertEqual([p.decl for p in got], [p.decl for p in placed])

    def test_render_writes_the_stylized_title(self) -> None:
        p = importer.Placed("Up.cv", "Up.A", self.H, self.A, line=2, title="Column volumes")
        req, _ = importer.parse_request(request())
        assert req is not None
        from tools import sources

        text, _issues = importer.render_sources(req, (p,), sources.Sources())
        self.assertIn(
            'title = "Column volumes"\ndecl = "Up.cv"',
            text.replace("origin = " + importer._toml(req.origin) + "\n", ""),
        )


class IssueFormTests(unittest.TestCase):
    def body(self) -> str:
        return FORM.format(commit=COMMIT, mathlib=MATHLIB, h=H)

    def test_a_filled_form_becomes_a_valid_request(self) -> None:
        raw = importer.parse_issue_form(self.body())
        req, errors = importer.parse_request(raw)
        self.assertEqual(errors, [])
        assert req is not None
        self.assertEqual(req.by, ("Yan-cheng Lin", "Second Author"))
        self.assertIsNone(req.date)
        self.assertEqual(req.module, "Solution")

    def test_unknown_or_repeated_headings_are_refused(self) -> None:
        for body in (self.body() + "\n### Extra\n\nx\n", self.body() + "\n### Name\n\nx\n"):
            with self.subTest(body=body[-20:]):
                with self.assertRaises(importer.ImportPlanError):
                    importer.parse_issue_form(body)

    def test_a_footer_after_a_rule_is_ignored(self) -> None:
        body = self.body() + "\n\n---\n_Generated by [a tool](https://example.org)_\n"
        req, errors = importer.parse_request(importer.parse_issue_form(body))
        self.assertEqual(errors, [])
        assert req is not None
        self.assertEqual(req.statement, H)

    def test_text_before_the_first_heading_is_refused(self) -> None:
        with self.assertRaises(importer.ImportPlanError):
            importer.parse_issue_form("hello\n" + self.body())

    def test_values_still_go_through_the_strict_request_checks(self) -> None:
        body = self.body().replace(COMMIT, "main; curl evil")
        req, errors = importer.parse_request(importer.parse_issue_form(body))
        self.assertIsNone(req)
        self.assertTrue(any("commit" in e for e in errors))


class ModuleFileTests(unittest.TestCase):
    def setUp(self) -> None:
        import tempfile
        from pathlib import Path

        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.up = Path(self._tmp.name)
        (self.up / "src" / "G3").mkdir(parents=True)
        (self.up / "src" / "G3" / "Basic.lean").write_text("x", encoding="utf-8")
        (self.up / "Solution.lean").write_text("y", encoding="utf-8")

    def test_modules_are_found_at_the_root_or_one_source_folder_down(self) -> None:
        files, errors = importer.module_files(self.up, ["Solution", "G3.Basic"])
        self.assertEqual(errors, [])
        self.assertEqual(files["G3.Basic"], self.up / "src" / "G3" / "Basic.lean")
        self.assertEqual(files["Solution"], self.up / "Solution.lean")

    def test_missing_ambiguous_and_linked_files_are_errors(self) -> None:
        (self.up / "lib" / "G3").mkdir(parents=True)
        (self.up / "lib" / "G3" / "Basic.lean").write_text("z", encoding="utf-8")
        (self.up / "Link.lean").symlink_to("/etc/hostname")
        files, errors = importer.module_files(self.up, ["G3.Basic", "Missing", "Link"])
        self.assertEqual(files, {})
        self.assertEqual(len(errors), 3)


UP = {
    "A": "namespace A\ntheorem lemA : ∀ n : Nat, 0 + n = n := Nat.zero_add\nend A\n",
    "B": (
        "import A\nnamespace B\ntheorem lemB : ∀ n : Nat, n * 1 = n := Nat.mul_one\n"
        "theorem lemB2 : ∀ n : Nat, 1 * n = n := Nat.one_mul\nend B\n"
    ),
    "C": "import A\nnamespace C\ntheorem inner : True := trivial\nend C\n",
    "Solution": (
        "import B\nimport C\nnamespace T\ntheorem target : ∀ n : Nat, n + 0 = n := "
        "fun _ => rfl\nend T\n"
    ),
}


class StatementImportTests(unittest.TestCase):
    """New statements import what their upstream modules used, not all of Mathlib."""

    def test_base_imports_are_the_non_upstream_ones(self) -> None:
        text = (
            "module\n\npublic import Mathlib.Algebra.Module.Projective\n"
            "import all Mathlib.LinearAlgebra.Prod\nimport B\nmeta import Batteries.Data.List\n"
        )
        self.assertEqual(
            importer.base_imports(text, {"B"}),
            ["Mathlib.Algebra.Module.Projective", "Mathlib.LinearAlgebra.Prod",
             "Batteries.Data.List"],
        )  # fmt: skip

    def test_imports_close_over_upstream_imports(self) -> None:
        graph = {"A": [], "B": ["A"], "C": ["B"], "D": []}
        base = {"A": ["Mathlib.Logic.Basic"], "B": ["Mathlib.Data.Nat.Basic"], "C": [], "D": []}
        got = importer.statement_imports(graph, base)
        self.assertEqual(got["A"], ("Mathlib.Logic.Basic",))
        self.assertEqual(got["C"], ("Mathlib.Data.Nat.Basic", "Mathlib.Logic.Basic"))
        self.assertEqual(got["D"], ("Init",))  # nothing: Lean core only

    def test_roots_a_statement_cannot_import_widen_to_all_of_mathlib(self) -> None:
        graph: dict[str, list[str]] = {"A": [], "B": []}
        base = {"A": ["Batteries.Data.List", "Mathlib.Logic.Basic"], "B": ["Mathlib"]}
        got = importer.statement_imports(graph, base)
        self.assertEqual(got["A"], ("Mathlib",))
        self.assertEqual(got["B"], ("Mathlib",))


class MaterializeTests(unittest.TestCase):
    """Writing a planned batch: statement folders, carrier attempts and thin attempts."""

    def setUp(self) -> None:
        import tempfile
        from pathlib import Path

        from tools import arginf

        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.root = Path(self._tmp.name)
        self.arginf = arginf
        self.target = arginf.new_theorem(self.root, "∀ n : Nat, n + 0 = n")
        req, _ = importer.parse_request(request(target="T.target", statement=self.target))
        assert req is not None
        self.req = req
        rows = [r for r in EXTRACT.splitlines() if '"C.mixed"' not in r]
        self.decls, _ = importer.parse_extract("\n".join(rows))
        graph = {m: importer.module_imports(t, set(UP)) for m, t in UP.items()}
        self.plan = importer.plan(self.req, self.decls, graph, max_statements=2)
        self.ported = {m: importer.port_module(m, t) for m, t in UP.items()}

    def build(self, batch: int) -> importer.Built:
        return importer.materialize(self.root, self.req, self.plan, self.decls, self.ported, batch)

    def test_new_statements_import_their_modules_closure(self) -> None:
        imports = {"A": ("Mathlib.Logic.Basic",), "B": ("Mathlib.Data.Nat.Basic",),
                    "C": ("Init",), "Solution": ("Mathlib",)}  # fmt: skip
        built = importer.materialize(
            self.root, self.req, self.plan, self.decls, self.ported, 0, imports
        )
        from tools import layout

        texts = {
            p.decl: (layout.statement_dir(self.root, p.statement) / "Statement.lean").read_text(
                encoding="utf-8"
            )
            for p in built.placed
        }
        self.assertTrue(texts["A.lemA"].startswith("import Mathlib.Logic.Basic\n\n"))
        self.assertTrue(texts["B.lemB"].startswith("import Mathlib.Data.Nat.Basic\n\n"))

    def attempt(self, p: importer.Placed) -> str:
        from tools import layout

        f = layout.attempt_dir(self.root, p.statement, p.attempt) / "Attempt.lean"
        return f.read_text(encoding="utf-8")

    def test_the_first_batch_writes_statements_and_carrier_attempts(self) -> None:
        built = self.build(0)
        self.assertEqual(built.issues, ())
        self.assertEqual([p.decl for p in built.placed], ["A.lemA", "B.lemB"])
        a, b = built.placed
        self.assertEqual(a.line, 3)
        text = self.attempt(a)
        self.assertIn("theorem lemA", text)
        self.assertIn(f"theorem proof : Theorems.«{a.statement}».statement := @A.lemA", text)
        from tools import layout

        carrier = layout.attempt_module(a.statement, a.attempt)
        self.assertIn(f"import {carrier}", self.attempt(b))
        ns = layout.attempt_namespace(a.statement, a.attempt)
        self.assertIn(f"end {ns}\n\nsection", self.attempt(a))  # upstream code keeps its names
        self.assertIn(f"namespace {ns}\n\ntheorem proof", self.attempt(a))
        self.assertNotIn("open ", self.attempt(b))
        stmt = (layout.statement_dir(self.root, a.statement) / "Statement.lean").read_text()
        self.assertIn("∀ n : Nat, 0 + n = n", stmt)

    def test_every_written_folder_passes_our_checks(self) -> None:
        for i in range(len(self.plan.batches)):
            self.build(i)
        from tools import layout

        for d in layout.statement_dirs(self.root):
            self.assertEqual(self.arginf.check_folder(d), [], d)
            for a in layout.attempt_dirs(d):
                self.assertEqual(self.arginf.check_attempt(a), [], a)

    def test_later_batches_need_earlier_ones_and_reuse_their_carriers(self) -> None:
        with self.assertRaises(importer.ImportPlanError):
            self.build(1)
        first = self.build(0)
        built = self.build(1)
        self.assertEqual([p.decl for p in built.placed], ["B.lemB2", "T.target"])
        thin, target = built.placed
        b = first.placed[1]
        text = self.attempt(thin)
        self.assertIn("theorem proof", text)
        self.assertNotIn("theorem lemB2", text)  # its code lives in B's carrier
        from tools import layout

        self.assertIn(layout.attempt_module(b.statement, b.attempt), text)
        self.assertEqual(target.statement, self.target)  # the existing statement
        self.assertIn("theorem target", self.attempt(target))
        self.assertIn("theorem inner", self.attempt(target))  # C rides in the target's chunk

    def test_materializing_is_deterministic(self) -> None:
        first = self.build(0)
        again = self.build(0)
        self.assertEqual(first.placed, again.placed)

    def test_porter_issues_and_private_collisions_are_reported(self) -> None:
        self.ported["C"] = importer.port_module(
            "C", "private theorem dup : True := trivial\nattribute [init] Nat.add_zero\n"
        )
        self.ported["Solution"] = importer.port_module(
            "Solution", "private theorem dup : True := trivial\n" + UP["Solution"]
        )
        self.build(0)
        issues = " ".join(self.build(1).issues)
        self.assertIn("attribute", issues)
        self.assertIn("dup", issues)

    def test_porter_rewrites_are_listed_for_the_pr(self) -> None:
        self.ported["C"] = importer.port_module("C", "attribute [simp] Nat.add_zero\n")
        self.build(0)
        built = self.build(1)
        self.assertEqual(len(built.rewrites), 1)
        self.assertIn("attribute [local simp] Nat.add_zero", built.rewrites[0])

    def test_the_built_entries_render_to_valid_sources(self) -> None:
        from tools import sources

        placed = self.build(0).placed + self.build(1).placed
        existing = (
            f'[statements."{self.target}"]\ntitle = "x"\n'
            'references = ["https://example.org/x"]\n'
            'solved = { note = "Yes.", references = ["https://doi.org/10.1/x"] }\n'
        )
        (self.root / sources.SOURCES_FILE).write_text(existing, encoding="utf-8")
        srcs, _ = sources.load(self.root)
        text, issues = importer.render_sources(self.req, placed, srcs)
        self.assertEqual(issues, [])
        (self.root / sources.SOURCES_FILE).write_text(existing + text, encoding="utf-8")
        self.assertEqual(sources.load(self.root)[1], [])


class ExtractorSourceTests(unittest.TestCase):
    def test_the_extractor_reuses_the_spine_walker_and_has_one_main(self) -> None:
        from pathlib import Path

        lean = Path(__file__).resolve().parents[1] / "lean"
        src = importer.extractor_source(
            (lean / "Spine.lean").read_text(encoding="utf-8"),
            (lean / "Extract.lean").read_text(encoding="utf-8"),
        )
        self.assertTrue(src.startswith("import Lean"))
        self.assertIn("partial def walk", src)
        self.assertIn("namespace ArginfImport", src)
        self.assertEqual(src.count("def main"), 1)
        self.assertLess(src.index("end ArginfSpine"), src.index("namespace ArginfImport"))

    def test_a_spine_without_main_is_refused(self) -> None:
        with self.assertRaises(importer.ImportPlanError):
            importer.extractor_source("import Lean\n", "x")

    @unittest.skipUnless(shutil.which("lean"), "needs lean on PATH (core only)")
    def test_the_extractor_prints_deps_and_ranges(self) -> None:
        lean_dir = Path(__file__).resolve().parents[1] / "lean"
        src = importer.extractor_source(
            (lean_dir / "Spine.lean").read_text(encoding="utf-8"),
            (lean_dir / "Extract.lean").read_text(encoding="utf-8"),
        )
        up_a = "def twice (n : Nat) : Nat := n + n\n"
        up_b = (
            "import UpA\n\n"
            "private theorem aux (n : Nat) :\n    twice n = 2 * n := by\n"
            "  unfold twice\n  omega\n\n"
            "theorem target (n : Nat) : twice n = n * 2 := by\n  rw [aux]\n  omega\n"
        )
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            out = root / "out"
            out.mkdir()
            libdir = subprocess.run(
                ["lean", "--print-libdir"], capture_output=True, text=True, check=True
            ).stdout.strip()
            env = {**os.environ, "LEAN_PATH": f"{out}{os.pathsep}{libdir}"}
            for mod, text in (("UpA", up_a), ("UpB", up_b)):
                (root / f"{mod}.lean").write_text(text, encoding="utf-8")
                subprocess.run(
                    ["lean", "-o", str(out / f"{mod}.olean"), f"{mod}.lean"],
                    cwd=root, env=env, capture_output=True, check=True,
                )  # fmt: skip
            (root / "Run.lean").write_text(src, encoding="utf-8")
            run = subprocess.run(
                ["lean", "--run", "Run.lean", "UpB", "target", "mods.txt"],
                cwd=root, env=env, capture_output=True, text=True, check=False, timeout=900,
            )  # fmt: skip
            self.assertEqual(run.returncode, 0, run.stderr)
        decls, errors = importer.parse_extract(run.stdout)
        self.assertEqual(errors, [])
        by = {x.name: x for x in decls}
        aux = next(n for n in by if n.startswith("_private.") and n.endswith(".aux"))
        self.assertEqual(by["target"].range, (8, 10))
        self.assertEqual(by[aux].range, (3, 6))
        self.assertEqual((by["twice"].range, by["twice"].module), ((1, 1), "UpA"))
        self.assertEqual(by["target"].deps[:2], ("twice", aux))
        self.assertEqual(by[aux].deps[0], "twice")
        self.assertEqual(by["twice"].deps, ())
        for x in decls:
            self.assertTrue(set(x.deps) <= set(by), x.name)
            if x.internal and not x.name.endswith(".aux"):
                self.assertIsNone(x.range, x.name)


def manifest(rev: str = MATHLIB) -> str:
    return json.dumps({"packages": [{"name": "batteries", "rev": "0" * 40},
                                    {"name": "mathlib", "rev": rev}]})  # fmt: skip


class UpstreamPinTests(unittest.TestCase):
    def setUp(self) -> None:
        req, _ = importer.parse_request(request())
        assert req is not None
        self.req = req

    def test_matching_pins_pass(self) -> None:
        self.assertEqual(importer.pin_errors(self.req, self.req.lean + "\n", manifest()), [])

    def test_a_different_toolchain_or_mathlib_is_an_error(self) -> None:
        self.assertTrue(importer.pin_errors(self.req, "leanprover/lean4:v4.9.0\n", manifest()))
        self.assertTrue(importer.pin_errors(self.req, self.req.lean, manifest("1" * 40)))
        self.assertTrue(importer.pin_errors(self.req, self.req.lean, "{not json"))
        self.assertTrue(importer.pin_errors(self.req, self.req.lean, '{"packages": []}'))


NOTICE = """arginf proofs

Third-party material
--------------------
Some statements were adapted from the following projects.

- Formal Conjectures
  https://github.com/google-deepmind/formal-conjectures
  Licensed under the Apache License, Version 2.0 (Apache-2.0).

Some proofs under Theorems/ were ported from elsewhere by a maintainer. The `externals` table in
sources.toml lists them. Their copyright lines are repeated here:

(none yet)

The mathematical problems themselves are cited by link.
"""


class NoticeTests(unittest.TestCase):
    def setUp(self) -> None:
        req, _ = importer.parse_request(request())
        assert req is not None
        self.req = req

    def test_a_new_origin_and_its_copyright_line_are_added_once(self) -> None:
        once = importer.update_notice(NOTICE, self.req)
        self.assertIn(self.req.name, once)
        self.assertIn(self.req.repository, once)
        self.assertIn("(MIT)", once)
        self.assertIn(self.req.copyright, once)
        self.assertNotIn("(none yet)", once)
        self.assertLess(once.index(self.req.repository), once.index("Some proofs under"))
        self.assertEqual(importer.update_notice(once, self.req), once)

    def test_every_importable_licence_has_a_name(self) -> None:
        from tools import sources

        self.assertEqual(set(importer.LICENSE_NAMES), set(sources.IMPORTABLE_LICENSES))

    def test_an_unexpected_notice_is_refused(self) -> None:
        with self.assertRaises(importer.ImportPlanError):
            importer.update_notice("arginf proofs\n", self.req)


class CommandLineTests(unittest.TestCase):
    """`python3 -m tools.importer build`, as the workflow's last job runs it."""

    def setUp(self) -> None:
        import tempfile
        from pathlib import Path

        from tools import arginf, sources

        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        base = Path(self._tmp.name)
        self.root, self.up = base / "repo", base / "up"
        self.root.mkdir()
        self.target = arginf.new_theorem(self.root, "∀ n : Nat, n + 0 = n")
        (self.root / sources.SOURCES_FILE).write_text(
            f'[statements."{self.target}"]\ntitle = "x"\n'
            'references = ["https://example.org/x"]\n'
            'solved = { note = "Yes.", references = ["https://doi.org/10.1/x"] }\n',
            encoding="utf-8",
        )
        (self.root / "NOTICE").write_text(NOTICE, encoding="utf-8")
        (self.up / "src").mkdir(parents=True)
        for m, t in UP.items():
            (self.up / ("src" if m != "Solution" else "") / f"{m}.lean").write_text(t)
        (self.up / "lean-toolchain").write_text("leanprover/lean4:v4.36.0-rc2\n")
        (self.up / "lake-manifest.json").write_text(manifest())
        self.req = base / "request.json"
        self.req.write_text(json.dumps(request(target="T.target", statement=self.target)))
        self.extract = base / "extract.jsonl"
        self.extract.write_text(EXTRACT)
        self.mods = base / "modules.txt"
        self.mods.write_text("\n".join(UP) + "\n")
        self.summary = base / "summary.md"

    def run_build(self, batch: int, cap: str = "2") -> int:
        argv = ["build", "--request", str(self.req), "--upstream", str(self.up),
                "--extract", str(self.extract), "--modules", str(self.mods),
                "--root", str(self.root), "--batch", str(batch), "--summary", str(self.summary),
                "--max-statements", cap]  # fmt: skip
        return importer.main(argv)

    def test_build_writes_folders_sources_notice_and_a_summary(self) -> None:
        from tools import arginf, sources

        self.assertEqual(self.run_build(0), 0)
        self.assertEqual(self.run_build(1), 0)
        got, errors = sources.load(self.root)
        self.assertEqual(errors, [])
        self.assertEqual(len(got.externals), 4)
        self.assertEqual(arginf.external_errors(self.root, got), [])
        notice = (self.root / "NOTICE").read_text(encoding="utf-8")
        self.assertIn("three-commuting-matrices", notice)
        summary = self.summary.read_text(encoding="utf-8")
        self.assertIn("batch 2 of 2", summary)
        self.assertIn("`T.target`", summary)
        self.assertIn("C.mixed", summary)  # skipped theorems are listed for decompose

    def test_the_summary_lists_the_porters_rewrites(self) -> None:
        c = self.up / "src" / "C.lean"
        c.write_text(c.read_text(encoding="utf-8") + "\nattribute [simp] Nat.add_zero\n")
        self.assertEqual(self.run_build(0), 0)
        self.assertEqual(self.run_build(1), 0)
        summary = self.summary.read_text(encoding="utf-8")
        self.assertIn("Rewritten automatically", summary)
        self.assertIn("attribute [local simp] Nat.add_zero", summary)

    def test_upstream_names_the_allowlist_refuses_are_renamed(self) -> None:
        c = self.up / "src" / "C.lean"
        c.write_text(
            "import A\nnamespace C\nstructure P where\n  native : Nat\n"
            "theorem inner : True := trivial\ndef get (p : P) : Nat := p.native\nend C\n"
        )
        self.assertEqual(self.run_build(0), 0)
        self.assertEqual(self.run_build(1), 0)
        code = "".join(p.read_text(encoding="utf-8") for p in self.root.rglob("Attempt.lean"))
        self.assertIn("p.native_", code)
        self.assertNotIn("p.native\n", code)
        summary = self.summary.read_text(encoding="utf-8")
        self.assertIn("renamed 'native' to 'native_'", summary)
        self.assertNotIn("names under", summary)

    def write_repairs(self, find: str, replace: str) -> None:
        from tools import repairs

        (self.root / repairs.REPAIRS_FILE).write_text(
            "[[patch]]\n"
            f'origin = "lin-gerstenhaber"\ncommit = "{COMMIT}"\nmodule = "C"\n'
            f"find = {repairs._toml(find)}\nreplace = {repairs._toml(replace)}\n"
            'reason = "trivial is slow on our Mathlib"\n',
            encoding="utf-8",
        )

    def test_reviewed_repairs_are_applied_listed_and_recorded_as_changes(self) -> None:
        from tools import layout, sources

        self.write_repairs("theorem inner : True := trivial", "theorem inner : True := True.intro")
        self.assertEqual(self.run_build(0), 0)
        self.assertEqual(self.run_build(1), 0)
        code = "".join(p.read_text(encoding="utf-8") for p in self.root.rglob("Attempt.lean"))
        self.assertIn("theorem inner : True := True.intro", code)
        self.assertNotIn("theorem inner : True := trivial", code)
        summary = self.summary.read_text(encoding="utf-8")
        self.assertIn("🔧", summary)
        self.assertIn("C: trivial is slow on our Mathlib", summary)
        got, errors = sources.load(self.root)
        self.assertEqual(errors, [])
        repaired = [e for e in got.externals.values() if "Repaired" in e.changes]
        self.assertEqual(len(repaired), 1)
        self.assertIn("trivial is slow on our Mathlib", repaired[0].changes)
        self.assertTrue(layout.statement_dirs(self.root))

    def test_a_stale_repair_is_reported_for_a_person(self) -> None:
        self.write_repairs("theorem gone : True := trivial", "theorem gone : True := True.intro")
        self.assertEqual(self.run_build(0), 0)
        summary = self.summary.read_text(encoding="utf-8")
        self.assertIn("Needs a person", summary)
        self.assertIn("matches 0 times", summary)

    def test_an_invalid_repairs_file_stops_the_build(self) -> None:
        from tools import repairs

        (self.root / repairs.REPAIRS_FILE).write_text('tactics = ["sorry"]\n', encoding="utf-8")
        self.assertEqual(self.run_build(0), 1)

    def test_the_summary_compares_upstream_pins_with_ours(self) -> None:
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0-rc2\n")
        (self.root / "lake-manifest.json").write_text(manifest("b" * 40))
        self.assertEqual(self.run_build(0), 0)
        summary = self.summary.read_text(encoding="utf-8")
        self.assertIn(f"arginf: Lean v4.36.0-rc2, Mathlib {'b' * 12}", summary)
        self.assertIn("Versions differ", summary)
        (self.root / "lake-manifest.json").write_text(manifest())
        self.assertEqual(self.run_build(0), 0)
        self.assertNotIn("Versions differ", self.summary.read_text(encoding="utf-8"))

    def test_extra_repairs_apply_and_the_layout_lists_carriers(self) -> None:
        from tools import layout, repairs

        extra = self.summary.with_name("found.toml")
        extra.write_text(
            "[[patch]]\n"
            f'origin = "lin-gerstenhaber"\ncommit = "{COMMIT}"\nmodule = "C"\n'
            f"find = {repairs._toml('theorem inner : True := trivial')}\n"
            f"replace = {repairs._toml('theorem inner : True := True.intro')}\n"
            'reason = "found by the repair search: exact True.intro"\n',
            encoding="utf-8",
        )
        lay = self.summary.with_name("layout.json")
        self.assertEqual(self.run_build(0), 0)
        argv = ["build", "--request", str(self.req), "--upstream", str(self.up),
                "--extract", str(self.extract), "--modules", str(self.mods),
                "--root", str(self.root), "--batch", "1", "--summary", str(self.summary),
                "--max-statements", "2", "--extra-repairs", str(extra),
                "--layout", str(lay)]  # fmt: skip
        self.assertEqual(importer.main(argv), 0)
        records = json.loads(lay.read_text(encoding="utf-8"))
        self.assertTrue(records)
        for r in records:
            self.assertTrue((self.root / r["path"]).is_file())
            self.assertEqual(r["module"], layout.attempt_module(r["statement"], r["attempt"]))
        self.assertIn("C", [m for r in records for m in r["modules"]])
        self.assertIn("found by the repair search", self.summary.read_text(encoding="utf-8"))

    def test_mismatched_pins_stop_the_build(self) -> None:
        (self.up / "lake-manifest.json").write_text(manifest("1" * 40))
        self.assertEqual(self.run_build(0), 1)
        from tools import layout

        self.assertEqual(len(layout.statement_dirs(self.root)), 1)

    def test_request_turns_an_issue_body_into_checked_json_and_outputs(self) -> None:
        import contextlib
        import io

        body = self.summary.with_name("body.md")
        body.write_text(FORM.format(commit=COMMIT, mathlib=MATHLIB, h=H))
        out = self.summary.with_name("req.json")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            self.assertEqual(importer.main(["request", str(body), str(out)]), 0)
        self.assertEqual(json.loads(out.read_text())["commit"], COMMIT)
        self.assertIn("repository=lin522026298/three-commuting-matrices", buf.getvalue())
        self.assertIn("module=Solution", buf.getvalue())
        body.write_text("junk")
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(importer.main(["request", str(body), str(out)]), 1)


class IssueTemplateTests(unittest.TestCase):
    def test_the_issue_form_has_exactly_the_headings_the_parser_reads(self) -> None:
        import re
        from pathlib import Path

        root = Path(__file__).resolve().parents[2]
        text = (root / ".github" / "ISSUE_TEMPLATE" / "import.yml").read_text(encoding="utf-8")
        labels = re.findall(r"(?m)^      label: (.+)$", text)
        self.assertEqual(labels, list(importer.FORM_FIELDS))
        self.assertIn("import:approved", text)
        workflow = (root / ".github" / "workflows" / "import.yml").read_text(encoding="utf-8")
        self.assertIn("github.event.label.name == 'import:approved'", workflow)

    def test_the_workflow_writes_batch_prs_the_way_next_batch_reads_them(self) -> None:
        from pathlib import Path

        root = Path(__file__).resolve().parents[2]
        workflow = (root / ".github" / "workflows" / "import.yml").read_text(encoding="utf-8")
        self.assertIn('branch="infra/import-$ORIGIN-$((BATCH + 1))"', workflow)
        self.assertIn('-f title="Import $ORIGIN, batch $((BATCH + 1))"', workflow)
        self.assertIn('{ echo "Requested in #$ISSUE. Draft:', workflow)
        self.assertIn(f"github.event.pull_request.user.login == '{guard.IMPORT_BOT}'", workflow)
        self.assertIn("python3 -m tools.importer next", workflow)
        src = (root / "tools" / "importer.py").read_text(encoding="utf-8")
        self.assertIn('f"batch {batch + 1} of {len(p.batches)}."', src)


def merged_pr(**over: Any) -> dict[str, Any]:
    pr: dict[str, Any] = {
        "merged": True,
        "title": "Import lin-gerstenhaber, batch 1",
        "body": "Requested in #47. Draft: a maintainer reviews.\n\nImport from x (Lean v4): "
        "batch 1 of 3.\n",
        "user": {"login": "arginf-bot[bot]", "type": "Bot"},
        "head": {"ref": "infra/import-lin-gerstenhaber-1", "repo": {"full_name": "arginf/proofs"}},
        "base": {"ref": "main", "repo": {"full_name": "arginf/proofs"}},
    }
    pr.update(over)
    return {"action": "closed", "pull_request": pr}


class NextBatchTests(unittest.TestCase):
    def test_a_merged_batch_pr_names_the_next_batch(self) -> None:
        nxt = importer.next_batch(merged_pr())
        self.assertEqual(
            nxt, importer.NextBatch(issue=47, origin="lin-gerstenhaber", batch=1, total=3)
        )
        assert nxt is not None
        self.assertFalse(nxt.done)

    def test_the_last_batch_is_done(self) -> None:
        body = "Requested in #47. Draft.\n\nImport from x: batch 3 of 3.\n"
        nxt = importer.next_batch(
            merged_pr(
                title="Import lin-gerstenhaber, batch 3",
                body=body,
                head={
                    "ref": "infra/import-lin-gerstenhaber-3",
                    "repo": {"full_name": "arginf/proofs"},
                },
            )
        )
        assert nxt is not None
        self.assertEqual((nxt.batch, nxt.total), (3, 3))
        self.assertTrue(nxt.done)

    def test_anything_else_starts_nothing(self) -> None:
        cases: list[dict[str, Any]] = [
            {"merged": False},
            {"user": {"login": "someone", "type": "User"}},
            {"user": {"login": "arginf-bot[bot]", "type": "User"}},
            {"head": {"ref": "infra/import-lin-gerstenhaber-1", "repo": {"full_name": "x/proofs"}}},
            {"head": {"ref": "infra/other", "repo": {"full_name": "arginf/proofs"}}},
            {"head": {"ref": "infra/import-Bad_Origin-1", "repo": {"full_name": "arginf/proofs"}}},
            {
                "head": {
                    "ref": "infra/import-lin-gerstenhaber-0",
                    "repo": {"full_name": "arginf/proofs"},
                }
            },
            {"base": {"ref": "dev", "repo": {"full_name": "arginf/proofs"}}},
            {"title": "Import lin-gerstenhaber, batch 2"},
            {"title": "Import other, batch 1"},
            {"body": "no issue here: batch 1 of 3."},
            {"body": "Requested in #47. no total"},
            {"body": "Requested in #47. batch 2 of 3."},
            {"body": "Requested in #47. batch 1 of 0."},
            {"body": None},
        ]
        for over in cases:
            with self.subTest(over=over):
                self.assertIsNone(importer.next_batch(merged_pr(**over)))
        self.assertIsNone(importer.next_batch({**merged_pr(), "action": "opened"}))
        self.assertIsNone(importer.next_batch({}))

    def test_the_cli_prints_outputs_or_nothing(self) -> None:
        import contextlib
        import io
        import tempfile
        from pathlib import Path

        with tempfile.TemporaryDirectory() as d:
            ev = Path(d, "event.json")
            ev.write_text(json.dumps(merged_pr()), encoding="utf-8")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(importer.main(["next", str(ev)]), 0)
            self.assertEqual(
                out.getvalue().splitlines(),
                ["issue=47", "origin=lin-gerstenhaber", "batch=1", "total=3", "done=false"],
            )
            ev.write_text(json.dumps(merged_pr(merged=False)), encoding="utf-8")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(importer.main(["next", str(ev)]), 0)
            self.assertEqual(out.getvalue(), "")


class RenameForbiddenTests(unittest.TestCase):
    """Names upstream declares that our allowlist refuses (Lin batch 2: SeriesPole.native)."""

    TEXT = (
        "structure SeriesPole where\n  native : Nat\n  native_facts : True\n"
        "theorem native_nil : True := trivial\n"
        "def use (D : SeriesPole) : Nat := D.native + SeriesPole.native D\n"
        "def mk : SeriesPole := { native := 1, native_facts := trivial }\n"
        "def q (D : SeriesPole) : Nat := D.«native»\n"
        "def io : Nat := IO.x\n"
    )

    def test_declared_names_are_renamed_everywhere_and_others_left(self) -> None:
        texts, renames = importer.rename_forbidden(
            {"M": self.TEXT, "N": "def k := Foo.native\n"}, ()
        )
        self.assertEqual(renames, {"native": "native_"})
        out = texts["M"]
        self.assertIn("  native_ : Nat", out)
        self.assertIn("D.native_ + SeriesPole.native_ D", out)
        self.assertIn("{ native_ := 1, native_facts := trivial }", out)
        self.assertIn("D.«native_»", out)
        self.assertIn("native_nil", out)
        self.assertNotIn("native_nil_", out)
        self.assertIn("IO.x", out)  # not declared upstream: still refused, never hidden
        self.assertEqual(texts["N"], "def k := Foo.native_\n")
        for t in texts.values():
            self.assertFalse(
                [e for e in safety.attempt_errors("f", "import Mathlib\n" + t) if "native" in e]
            )

    def test_declaration_keywords_and_extracted_names_count(self) -> None:
        _, r = importer.rename_forbidden({"M": "theorem Foo.native : True := trivial\n"}, ())
        self.assertEqual(r, {"native": "native_"})
        decls, _ = importer.parse_extract(row("X.Elab", "M"))
        _, r = importer.rename_forbidden({"M": "theorem y : True := X.Elab\n"}, decls)
        self.assertEqual(r, {"Elab": "Elab_"})

    def test_new_name_avoids_names_already_used(self) -> None:
        texts, r = importer.rename_forbidden(
            {"M": "structure S where\n  native : Nat\n  native_ : Nat\n"}, ()
        )
        self.assertEqual(r, {"native": "native__"})
        self.assertIn("  native_ : Nat", texts["M"])

    def test_nothing_declared_changes_nothing(self) -> None:
        text = "def io : Nat := IO.x\ntheorem t : True := by decide +native\n"
        self.assertEqual(importer.rename_forbidden({"M": text}, ()), ({"M": text}, {}))

    def test_rename_name(self) -> None:
        self.assertEqual(
            importer.rename_name("SeriesPole.native", {"native": "native_"}), "SeriesPole.native_"
        )
        self.assertEqual(
            importer.rename_name("A.native_nil", {"native": "native_"}), "A.native_nil"
        )
