"""The external-proof importer's pure parts: request, extract, module graph, plan, port."""

import json
import unittest
from typing import Any

from tools import importer, safety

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


EXTRACT = "\n".join(
    [
        row("T.target", "Solution", **{"as": "direct", "class": "atomic"}),
        row("A.lemA", "A", **{"as": "direct", "class": "atomic", "crossModuleUsers": 2}),
        row("A.helper", "A"),
        row("B.lemB", "B", **{"as": "unfolded", "class": "atomic", "unfoldedSize": 900}),
        row("B.lemB2", "B", **{"as": "direct", "class": "atomic"}),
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
        self.assertEqual(len(decls), 10)
        d = decls[3]
        self.assertIsInstance(d, importer.Decl)
        self.assertEqual(
            (d.name, d.module, d.placement, d.cls), ("B.lemB", "B", "unfolded", "atomic")
        )

    def test_malformed_rows_are_reported_and_dropped(self) -> None:
        text = EXTRACT + "\nnot json\n" + row("x y", "A") + "\n" + row("X.ok", "../A")
        decls, errors = importer.parse_extract(text)
        self.assertEqual(len(decls), 10)
        self.assertEqual(len(errors), 3)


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

    def test_open_scopes_are_closed_at_the_end(self) -> None:
        lines = self.out.code.rstrip().splitlines()
        self.assertEqual(lines[-4:], ["end", "end Foo", "end", "end"])  # innermost first
        self.assertTrue(lines[0].startswith("section"))

    def test_what_the_allowlist_refuses_is_reported_not_rewritten(self) -> None:
        issues = " ".join(self.out.issues)
        self.assertIn("attribute", issues)
        self.assertIn("instance_reducible", issues)
        self.assertIn("Upstream.Mod", issues)  # names the module and line
        self.assertIn("attribute [local instance]", self.out.code)  # left for a person

    def test_private_names_are_listed_for_collision_checks(self) -> None:
        self.assertEqual(self.out.privates, ("aux",))

    def test_clean_upstream_ports_to_allowlisted_code(self) -> None:
        clean = UPSTREAM.split("attribute")[0]
        out = importer.port_module("M", clean)
        self.assertEqual(out.issues, ())
        self.assertEqual(safety.attempt_errors("x", "import Mathlib\n\n" + out.code), [])

    def test_other_allowlist_refusals_are_issues_too(self) -> None:
        out = importer.port_module("M", "abbrev Foo.native : Nat := 1\n")
        self.assertEqual(len(out.issues), 1)
        self.assertIn("native", out.issues[0])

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
