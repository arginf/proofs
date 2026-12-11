"""Promoting a proof step to a statement: the pure parts (request, extract, selection, rewrite).

No Lean and no network: the extractor's output is written by hand here, with spans computed from
the fixture text the same way Lean reports them (1-based lines, 0-based codepoint columns)."""

import json
import shutil
import tempfile
import unittest
from pathlib import Path
from typing import Any, ClassVar

from tools import arginf, compose, layout, promote, safety

P = "0123456789abcdef0123"
A = "fedcba9876543210fedc"
COMMIT = "54c3e27589c55fa18f8679ef01b1e30feb2a9915"
PATH = layout.attempt_path(P, A)
LINK = f"https://github.com/arginf/proofs/blob/{COMMIT}/{PATH}"

NS = layout.attempt_namespace(P, A)
TEXT = f"""import {layout.statement_module(P)}
import Mathlib

namespace {NS}

open Finset

theorem helper (n : ℕ) (hn : 0 < n) : 1 ≤ n := by
  have h1 : 1 ≤ n := by
    omega
  exact h1

theorem proof : Theorems.«{P}».statement := by
  intro n hn
  have key : n ≤ n * n := by
    sorry
  have two : 1 ≤ n := helper n hn
  exact le_trans two key

end {NS}
"""


def pos(text: str, needle: str, nth: int = 0, end: bool = False) -> list[int]:
    """Lean's position of the `nth` occurrence of `needle` (its end with `end`)."""
    i = -1
    for _ in range(nth + 1):
        i = text.index(needle, i + 1)
    if end:
        i += len(needle)
    line = text.count("\n", 0, i) + 1
    col = i - (text.rfind("\n", 0, i) + 1)
    return [line, col]


def span(text: str, needle: str, nth: int = 0) -> list[int]:
    return pos(text, needle, nth) + pos(text, needle, nth, end=True)


def decl_rows(text: str = TEXT) -> list[dict[str, Any]]:
    return [
        {
            "kind": "decl",
            "name": "helper",
            "decl_kind": "theorem",
            "name_span": span(text, "helper"),
            "refs": [],
        },
        {
            "kind": "decl",
            "name": "proof",
            "decl_kind": "theorem",
            "name_span": span(text, "proof", 0),
            "refs": [{"target": "helper", "span": span(text, "helper", 1), "explicit": False}],
        },
    ]


KEY_PROOF = "by\n    sorry"
H1_PROOF = "by\n    omega"


def step_rows(
    text: str = TEXT, key_proof: str = KEY_PROOF, two_proof: str = "helper n hn"
) -> list[dict[str, Any]]:
    helper_body = "by\n  have h1 : 1 ≤ n := by\n    omega\n  exact h1"
    return [
        {
            "kind": "step",
            "decl": "helper",
            "name": "helper",
            "ordinal": 0,
            "depth": 0,
            "span": pos(text, "theorem helper") + pos(text, "exact h1", end=True),
            "proof": span(text, helper_body),
            "sorry": False,
            "statement": "∀ (n : ℕ), 0 < n → 1 ≤ n",
            "binders": ["n", "hn"],
            "imports": ["Mathlib"],
            "local_refs": [],
            "refusal": None,
        },
        {
            "kind": "step",
            "decl": "helper",
            "name": "h1",
            "ordinal": 1,
            "depth": 1,
            "span": pos(text, "have h1") + pos(text, "omega", end=True),
            "proof": span(text, H1_PROOF),
            "sorry": False,
            "statement": "∀ (n : ℕ), 0 < n → 1 ≤ n",
            "binders": ["n", "hn"],
            "imports": ["Mathlib"],
            "local_refs": [],
            "refusal": None,
        },
        {
            "kind": "step",
            "decl": "proof",
            "name": "key",
            "ordinal": 1,
            "depth": 1,
            "span": pos(text, "have key") + pos(text, key_proof, end=True),
            "proof": span(text, key_proof),
            "sorry": True,
            "statement": "∀ (n : ℕ), n ≤ n * n",
            "binders": ["n"],
            "imports": ["Mathlib"],
            "local_refs": [],
            "refusal": None,
        },
        {
            "kind": "step",
            "decl": "proof",
            "name": "two",
            "ordinal": 2,
            "depth": 1,
            "span": pos(text, "have two") + pos(text, two_proof, end=True),
            "proof": span(text, two_proof),
            "sorry": False,
            "statement": "∀ (n : ℕ), 0 < n → 1 ≤ n",
            "binders": ["n", "hn"],
            "imports": ["Mathlib"],
            "local_refs": ["helper"],
            "refusal": None,
        },
    ]


def extract_text(rows: list[dict[str, Any]] | None = None) -> str:
    rows = decl_rows() + step_rows() if rows is None else rows
    return "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows)


def body(**over: str | None) -> str:
    fields = {
        "Permalink": f"{LINK}#L16",
        "Step name": None,
        "Why": "It is a nice lemma.",
        "Source": "own formalization",
    }
    fields.update(over)
    return "".join(
        f"### {k}\n\n{'_No response_' if v is None else v}\n\n" for k, v in fields.items()
    )


class PermalinkTests(unittest.TestCase):
    def test_a_line_and_a_range_parse(self) -> None:
        link = promote.parse_permalink(f"{LINK}#L16")
        self.assertEqual(link, promote.Permalink(COMMIT, P, A, 16, 16))
        self.assertEqual(promote.parse_permalink(f"{LINK}#L9-L12").last, 12)

    def test_anything_but_a_merged_attempt_line_link_is_refused(self) -> None:
        bad = [
            f"http://github.com/arginf/proofs/blob/{COMMIT}/{PATH}#L1",
            f"https://github.com/arginf/proof/blob/{COMMIT}/{PATH}#L1",
            f"https://github.com/someone/proofs/blob/{COMMIT}/{PATH}#L1",
            f"https://github.com/arginf/proofs/blob/main/{PATH}#L1",
            f"https://github.com/arginf/proofs/blob/{COMMIT[:39]}/{PATH}#L1",
            f"https://github.com/arginf/proofs/tree/{COMMIT}/{PATH}#L1",
            f"https://github.com/arginf/proofs/blob/{COMMIT}/{layout.statement_path(P)}#L1",
            LINK.replace("Attempt.lean", "attempt.toml") + "#L1",
            f"https://github.com/arginf/proofs/blob/{COMMIT}/Theorems/../{PATH}#L1",
            f"{LINK}",
            f"{LINK}#L0",
            f"{LINK}#L5-L4",
            f"{LINK}#L1-L201",
            f"{LINK}#L01",
            f"{LINK}#L1 extra",
            f"{LINK}#L1\n",
            f"{LINK}#L1?x=1",
            f"https://github.com/arginf/proofs/blob/{COMMIT}/{PATH}#L1".replace("a", "а", 1),
            f"https://github.com:443/arginf/proofs/blob/{COMMIT}/{PATH}#L1",
            f"https://user@github.com/arginf/proofs/blob/{COMMIT}/{PATH}#L1",
        ]
        for url in bad:
            with self.subTest(url=url), self.assertRaises(promote.PromoteError):
                promote.parse_permalink(url)

    def test_a_200_line_range_is_the_limit(self) -> None:
        self.assertEqual(promote.parse_permalink(f"{LINK}#L1-L200").last, 200)


class RequestTests(unittest.TestCase):
    def test_a_form_parses_into_a_request(self) -> None:
        req = promote.parse_request(body())
        self.assertEqual(req.link.first, 16)
        self.assertIsNone(req.step)
        self.assertEqual(req.source, "own formalization")

    def test_step_name_and_https_source(self) -> None:
        req = promote.parse_request(
            body(**{"Step name": "key", "Source": "https://arxiv.org/abs/2101.00001"})
        )
        self.assertEqual(req.step, "key")
        self.assertEqual(req.source, "https://arxiv.org/abs/2101.00001")

    def test_bad_forms_are_refused(self) -> None:
        bad = [
            body(Permalink=None),
            body(Source=None),
            body(Source="my head"),
            body(Source="https://exa mple.com"),
            body(Source="javascript:alert(1)"),
            body(**{"Step name": "two words"}),
            body(**{"Step name": "h✝"}),
            body(**{"Step name": "x" * 101}),
            body(Permalink=f"{LINK}#L16\n{LINK}#L17"),
            "hello\n" + body(),
            body() + "### Extra\n\nx\n",
            body() * 2,
            "x" * 30_000,
        ]
        for b in bad:
            with self.subTest(b=b[:80]), self.assertRaises(promote.PromoteError):
                promote.parse_request(b)


class ExtractTests(unittest.TestCase):
    def test_rows_parse_into_dataclasses(self) -> None:
        ex = promote.parse_extract(extract_text())
        self.assertEqual([d.name for d in ex.decls], ["helper", "proof"])
        self.assertEqual(ex.decls[1].refs[0].target, "helper")
        key = next(s for s in ex.steps if s.name == "key")
        self.assertTrue(key.sorry)
        self.assertEqual(key.binders, ("n",))
        self.assertEqual(key.proof.start, promote.Pos(*pos(TEXT, KEY_PROOF)))

    def test_any_malformed_row_fails_the_whole_extract(self) -> None:
        def mutate(i: int, **over: Any) -> str:
            rows = decl_rows() + step_rows()
            rows[i] = {**rows[i], **over}
            return extract_text(rows)

        bad = [
            "not json\n",
            "[]\n",
            mutate(0, kind="other"),
            mutate(0, extra=1),
            mutate(0, name="a b"),
            mutate(0, decl_kind="axiom"),
            mutate(0, name_span=[0, 0, 0, 1]),
            mutate(0, name_span=[3, 5, 3, 1]),
            mutate(0, name_span=[3, True, 3, 5]),
            mutate(1, refs=[{"target": "helper", "span": [1, 0, 1, 1]}]),
            mutate(2, ordinal=-1),
            mutate(2, depth="0"),
            mutate(2, sorry=None),
            mutate(2, statement="x\ny"),
            mutate(2, statement="a\u202eb"),
            mutate(2, binders=["n✝"]),
            mutate(2, imports=["not a module!"]),
            mutate(2, refusal="made-up"),
            mutate(2, statement=None),
            mutate(2, decl="nowhere"),
            mutate(5, name="key", ordinal=1),
            extract_text() + extract_text(),
            "x" * (promote.MAX_EXTRACT + 1),
        ]
        for text in bad:
            with self.subTest(text=text[:120]), self.assertRaises(promote.PromoteError):
                promote.parse_extract(text)

    def test_a_refused_step_needs_no_statement(self) -> None:
        rows = decl_rows() + step_rows()
        rows[2] = {**rows[2], "statement": None, "binders": [], "imports": [], "refusal": "let"}
        ex = promote.parse_extract(extract_text(rows))
        self.assertEqual(ex.steps[0].refusal, "let")


class SelectTests(unittest.TestCase):
    ex = promote.parse_extract(extract_text())

    def link(self, first: int, last: int | None = None) -> promote.Permalink:
        return promote.Permalink(COMMIT, P, A, first, last or first)

    def test_the_innermost_step_on_the_first_line_wins(self) -> None:
        line = pos(TEXT, "have key")[0]
        self.assertEqual(promote.select(self.ex, self.link(line + 1), None).name, "key")
        line = pos(TEXT, "omega")[0]
        self.assertEqual(promote.select(self.ex, self.link(line), None).name, "h1")
        line = pos(TEXT, "exact h1")[0]
        self.assertEqual(promote.select(self.ex, self.link(line), None).name, "helper")

    def test_two_steps_at_one_depth_need_a_name(self) -> None:
        rows = decl_rows() + step_rows()
        rows[5] = {**rows[5], "span": rows[4]["span"], "proof": rows[4]["proof"]}  # same lines
        ex = promote.parse_extract(extract_text(rows))
        line = pos(TEXT, "have key")[0]
        with self.assertRaises(promote.PromoteError) as err:
            promote.select(ex, self.link(line), None)
        self.assertIn("'key'", str(err.exception))
        self.assertIn("'two'", str(err.exception))
        self.assertEqual(promote.select(ex, self.link(line), "two").name, "two")

    def test_a_name_that_is_not_on_the_line_is_refused(self) -> None:
        line = pos(TEXT, "have key")[0]
        with self.assertRaises(promote.PromoteError):
            promote.select(self.ex, self.link(line), "h1")

    def test_a_line_with_no_step_is_refused(self) -> None:
        with self.assertRaises(promote.PromoteError):
            promote.select(self.ex, self.link(1), None)

    def test_the_proof_theorem_itself_is_never_a_step(self) -> None:
        rows = decl_rows() + step_rows()
        rows.append(
            {
                **rows[2],
                "decl": "proof",
                "name": "proof",
                "ordinal": 0,
                "depth": 0,
                "span": pos(TEXT, "theorem proof") + pos(TEXT, "key\n", end=True),
                "proof": span(TEXT, "intro n hn"),
            }
        )
        ex = promote.parse_extract(extract_text(rows))
        line = pos(TEXT, "exact le_trans")[0]
        with self.assertRaises(promote.PromoteError):
            promote.select(ex, self.link(line), None)

    def test_a_refused_step_is_refused_with_its_reason(self) -> None:
        rows = decl_rows() + step_rows()
        rows[4] = {
            **rows[4],
            "statement": None,
            "binders": [],
            "imports": [],
            "refusal": "local-def",
        }
        ex = promote.parse_extract(extract_text(rows))
        line = pos(TEXT, "have key")[0]
        with self.assertRaises(promote.PromoteError) as err:
            promote.select(ex, self.link(line), None)
        self.assertIn(promote.REFUSALS["local-def"], str(err.exception))

    def test_the_key_is_names_not_lines(self) -> None:
        line = pos(TEXT, "have key")[0]
        step = promote.select(self.ex, self.link(line), None)
        self.assertEqual(promote.key(A, step), promote.StepKey(A, "proof", 1, "key"))


class EditTests(unittest.TestCase):
    def test_edits_apply_from_the_end_and_never_overlap(self) -> None:
        text = "ab\ncdé f\n"
        e1 = promote.Edit(promote.Span(promote.Pos(2, 2), promote.Pos(2, 3)), "E")
        e2 = promote.Edit(promote.Span(promote.Pos(1, 0), promote.Pos(1, 1)), "A")
        self.assertEqual(promote.apply_edits(text, [e1, e2]), "Ab\ncdE f\n")
        ins = promote.Edit(promote.Span(promote.Pos(1, 2), promote.Pos(1, 2)), "!")
        self.assertEqual(promote.apply_edits(text, [ins]), "ab!\ncdé f\n")
        bad = promote.Edit(promote.Span(promote.Pos(2, 0), promote.Pos(2, 3)), "X")
        with self.assertRaises(promote.PromoteError):
            promote.apply_edits(text, [e1, bad])
        with self.assertRaises(promote.PromoteError):
            promote.apply_edits(
                text, [promote.Edit(promote.Span(promote.Pos(9, 0), promote.Pos(9, 0)), "")]
            )
        with self.assertRaises(promote.PromoteError):
            promote.apply_edits(
                text, [promote.Edit(promote.Span(promote.Pos(1, 0), promote.Pos(1, 9)), "")]
            )


class PromoteTests(unittest.TestCase):
    ex = promote.parse_extract(extract_text())

    def run_on(self, name: str) -> promote.Promotion:
        step = next(s for s in self.ex.steps if s.name == name)
        return promote.promote(P, A, TEXT, self.ex, step)

    def files(self, p: promote.Promotion) -> dict[str, str]:
        return dict(p.files)

    def assert_safe(self, p: promote.Promotion) -> None:
        for path, text in p.files:
            parsed = layout.parse_path(path)
            self.assertNotIsInstance(parsed, str, path)
            if path.endswith("Statement.lean"):
                assert not isinstance(parsed, str)
                self.assertEqual(safety.statement_errors(path, text, parsed.statement), [], path)
            elif path.endswith("Attempt.lean"):
                self.assertEqual(safety.attempt_errors(path, text), [], path)

    def assert_sealed(self, p: promote.Promotion) -> None:
        """Every generated attempt is exactly what `arginf.py seal` would write."""
        files = self.files(p)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for path, text in p.files:
                f = root / path
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text(text, encoding="utf-8")
            for path in files:
                if path.endswith("Attempt.lean"):
                    folder = (root / path).parent
                    self.assertEqual(arginf.seal_attempt(folder), folder.name, path)

    def test_a_proved_step_moves_its_proof_and_p_imports_it(self) -> None:
        p = self.run_on("h1")
        self.assertFalse(p.open)
        self.assertIsNone(p.reduction)
        x_h, x_text = arginf.statement_file("∀ (n : ℕ), 0 < n → 1 ≤ n", ("Mathlib",))
        self.assertEqual(p.statement, x_h)
        files = self.files(p)
        self.assertEqual(files[layout.statement_path(x_h)], x_text)
        assert p.x_attempt is not None and p.p_attempt is not None
        x_att = files[layout.attempt_path(x_h, p.x_attempt)]
        self.assertIn(
            f"theorem proof : Theorems.«{x_h}».statement := by\n  intro n hn\n  omega", x_att
        )
        self.assertIn("import Mathlib", x_att)
        self.assertIn("open Finset", x_att)
        self.assertEqual(
            files[layout.attempt_path(x_h, p.x_attempt, "attempt.toml")], 'parent = ""\n'
        )
        p_att = files[layout.attempt_path(P, p.p_attempt)]
        self.assertIn(f"import {layout.attempt_module(x_h, p.x_attempt)}", p_att)
        self.assertIn(
            f"have h1 : 1 ≤ n := {layout.attempt_namespace(x_h, p.x_attempt)}.proof n hn", p_att
        )
        self.assertNotIn("omega", p_att)
        self.assertEqual(
            files[layout.attempt_path(P, p.p_attempt, "attempt.toml")], f'parent = "{A}"\n'
        )
        self.assert_safe(p)
        self.assert_sealed(p)

    def test_a_step_using_own_declarations_imports_the_source_attempt(self) -> None:
        p = self.run_on("two")
        assert p.x_attempt is not None
        x_att = self.files(p)[layout.attempt_path(p.statement, p.x_attempt)]
        self.assertIn(f"import {layout.attempt_module(P, A)}", x_att)
        self.assertIn(f"open {NS}", x_att)
        self.assertIn("  exact helper n hn", x_att)
        self.assert_safe(p)
        self.assert_sealed(p)

    def test_a_whole_lemma_is_a_step(self) -> None:
        p = self.run_on("helper")
        assert p.x_attempt is not None and p.p_attempt is not None
        x_att = self.files(p)[layout.attempt_path(p.statement, p.x_attempt)]
        self.assertIn("  intro n hn\n  have h1 : 1 ≤ n := by\n    omega\n  exact h1", x_att)
        p_att = self.files(p)[layout.attempt_path(P, p.p_attempt)]
        self.assertIn("theorem helper (n : ℕ) (hn : 0 < n) : 1 ≤ n := Theorems.", p_att)
        self.assert_sealed(p)

    def test_an_open_step_adds_x_and_the_reduction(self) -> None:
        p = self.run_on("key")
        self.assertTrue(p.open)
        self.assertIsNone(p.x_attempt)  # a bare `sorry` is no progress
        self.assertIsNone(p.p_attempt)
        x_h = p.statement
        c = p.reduction
        assert c is not None and p.c_attempt is not None
        formula = compose.Bin("implies", compose.Ref(x_h), compose.Ref(P))
        c_h, c_text = arginf.statement_file(
            compose.render(formula),
            tuple(sorted(layout.statement_module(h) for h in (x_h, P))),
        )
        self.assertEqual(c, c_h)
        files = self.files(p)
        self.assertEqual(files[layout.statement_path(c)], c_text)
        c_att = files[layout.attempt_path(c, p.c_attempt)]
        hx = f"(hX : Theorems.«{x_h}».statement)"
        self.assertIn(f"theorem reduction {hx} : Theorems.«{P}».statement := by", c_att)
        self.assertIn("have key : n ≤ n * n := (hX n)", c_att)
        self.assertNotIn("sorry", c_att)
        self.assertIn(f"theorem proof : Theorems.«{c}».statement := reduction", c_att)
        self.assertNotIn("theorem helper (hX", c_att)  # helper doesn't depend on the step
        self.assert_safe(p)
        self.assert_sealed(p)

    def test_the_reduction_threads_the_hypothesis_through_every_user(self) -> None:
        p = self.run_on_h1_open()
        assert p.c_attempt is not None and p.reduction is not None
        c_att = self.files(p)[layout.attempt_path(p.reduction, p.c_attempt)]
        hx = f"(hX : Theorems.«{p.statement}».statement)"
        self.assertIn(f"theorem helper {hx} (n : ℕ)", c_att)
        self.assertIn("have two : 1 ≤ n := (helper hX) n hn", c_att)
        self.assertIn(f"theorem reduction {hx} :", c_att)
        self.assert_sealed(p)

    def run_on_h1_open(self) -> promote.Promotion:
        rows = decl_rows() + step_rows()
        rows[3] = {**rows[3], "sorry": True}  # h1's proof holds a `sorry` somewhere inside
        ex = promote.parse_extract(extract_text(rows))
        step = next(s for s in ex.steps if s.name == "h1")
        return promote.promote(P, A, TEXT, ex, step)

    def test_a_partly_proved_open_step_keeps_its_progress_on_x(self) -> None:
        text = TEXT.replace("by\n    sorry", "by\n    nlinarith [sorry]")
        rows = decl_rows(text) + step_rows(text, key_proof="by\n    nlinarith [sorry]")
        ex = promote.parse_extract(extract_text(rows))
        step = next(s for s in ex.steps if s.name == "key")
        p = promote.promote(P, A, text, ex, step)
        self.assertTrue(p.open)
        assert p.x_attempt is not None
        x_att = self.files(p)[layout.attempt_path(p.statement, p.x_attempt)]
        self.assertIn("  intro n\n  nlinarith [sorry]", x_att)
        self.assert_sealed(p)

    def test_a_term_proof_is_wrapped_in_exact_and_keeps_its_layout(self) -> None:
        text = TEXT.replace("helper n hn\n", "helper n\n    hn\n")
        rows = decl_rows(text) + step_rows(text, two_proof="helper n\n    hn")
        ex = promote.parse_extract(extract_text(rows))
        step = next(s for s in ex.steps if s.name == "two")
        p = promote.promote(P, A, text, ex, step)
        assert p.x_attempt is not None
        x_att = self.files(p)[layout.attempt_path(p.statement, p.x_attempt)]
        self.assertIn("  exact helper n\n", x_att)
        self.assertIn("\n      hn\n", x_att)

    def test_an_open_step_that_proof_never_uses_is_refused(self) -> None:
        rows = decl_rows() + step_rows()
        rows[1] = {**rows[1], "refs": []}
        rows[3] = {**rows[3], "sorry": True}
        ex = promote.parse_extract(extract_text(rows))
        step = next(s for s in ex.steps if s.name == "h1")
        with self.assertRaises(promote.PromoteError):
            promote.promote(P, A, TEXT, ex, step)

    def test_an_instance_on_the_path_is_refused(self) -> None:
        rows = decl_rows() + step_rows()
        rows[0] = {**rows[0], "decl_kind": "instance"}
        rows[3] = {**rows[3], "sorry": True}
        ex = promote.parse_extract(extract_text(rows))
        step = next(s for s in ex.steps if s.name == "h1")
        with self.assertRaises(promote.PromoteError):
            promote.promote(P, A, TEXT, ex, step)

    def test_a_statement_that_needs_an_attempt_module_is_refused(self) -> None:
        rows = decl_rows() + step_rows()
        rows[3] = {**rows[3], "imports": ["Mathlib", layout.attempt_module(P, A)]}
        ex = promote.parse_extract(extract_text(rows))
        step = next(s for s in ex.steps if s.name == "h1")
        with self.assertRaises(promote.PromoteError):
            promote.promote(P, A, TEXT, ex, step)

    def test_a_statement_with_a_string_literal_is_refused(self) -> None:
        rows = decl_rows() + step_rows()
        rows[3] = {**rows[3], "statement": 'String.length "a" = 1'}
        ex = promote.parse_extract(extract_text(rows))
        step = next(s for s in ex.steps if s.name == "h1")
        with self.assertRaises(promote.PromoteError):
            promote.promote(P, A, TEXT, ex, step)

    def test_promoting_x_into_its_own_source_is_refused(self) -> None:
        rows = decl_rows() + step_rows()
        x_h, _ = arginf.statement_file("∀ (n : ℕ), n ≤ n * n", ("Mathlib",))
        ex = promote.parse_extract(extract_text(rows))
        step = next(s for s in ex.steps if s.name == "key")
        with self.assertRaises(promote.PromoteError):
            promote.promote(x_h, A, TEXT, ex, step)

    def test_output_is_deterministic(self) -> None:
        self.assertEqual(self.run_on("h1"), self.run_on("h1"))
        self.assertEqual(self.run_on("key"), self.run_on("key"))


class CommentTests(unittest.TestCase):
    def test_status_lines_carry_no_input_bytes(self) -> None:
        evil = "<!-- x --> @everyone `rm -rf` ](javascript:)"
        line = promote.refusal_comment(promote.PromoteError(evil))
        self.assertNotIn("@everyone", line)
        self.assertNotIn("<!--", line.split("\n", 1)[1])
        self.assertTrue(line.startswith(promote.MARKER))


class SourceTests(unittest.TestCase):
    def test_the_program_reuses_the_importer_round_trip(self) -> None:
        src = promote.steps_source()
        self.assertIn("def roundTrips", src)
        self.assertIn("def statementText", src)
        self.assertIn("namespace ArginfSteps", src)
        self.assertEqual(src.count("def main"), 1)  # only Steps.lean's

    def test_a_missing_main_to_cut_at_is_an_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            for name in ("Spine.lean", "Extract.lean", "Steps.lean"):
                (d / name).write_text("-- nothing\n", encoding="utf-8")
            with self.assertRaises(promote.PromoteError):
                promote.steps_source(d)


LEAN = shutil.which("lean")


@unittest.skipUnless(LEAN, "needs the pinned Lean toolchain on PATH")
class LeanScriptTests(unittest.TestCase):
    """Steps.lean on a core-only attempt, then every promotion compiled and audited."""

    root: ClassVar[Path]
    p: ClassVar[str]
    a: ClassVar[str]
    text: ClassVar[str]
    ex: ClassVar[promote.Extract]

    @classmethod
    def setUpClass(cls) -> None:
        cls.root = Path(tempfile.mkdtemp())
        (cls.root / "Theorems").mkdir()
        p = cls.p = arginf.new_theorem(cls.root, "∀ n : Nat, 0 < n → 1 ≤ n * n", imports=("Init",))
        code = (
            "theorem helper (n : Nat) (hn : 0 < n) : 1 ≤ n := by\n"
            "  have h1 : 1 ≤ n := by\n    omega\n  exact h1\n\n"
            f"theorem proof : Theorems.«{p}».statement := by\n"
            "  intro n hn\n"
            "  have key : n ≤ n * n := by\n    sorry\n"
            "  have two : 1 ≤ n := helper n hn\n"
            "  have := two\n"
            "  exact Nat.le_trans this key"
        )
        draft = arginf.start_attempt(cls.root, p, None)
        folder = layout.attempt_dir(cls.root, p, draft)
        (folder / "Attempt.lean").write_text(arginf.attempt_text(p, draft, code), "utf-8")
        a = cls.a = arginf.seal_attempt(folder)
        arginf.fast_check(cls.root, p, a)  # builds it; the `sorry` fails only the audit
        cls.text = (layout.attempt_dir(cls.root, p, a) / "Attempt.lean").read_text("utf-8")
        out = promote.lean_steps(cls.root, p, a, lean_path=cls.root / ".lake" / "fast")
        cls.ex = promote.parse_extract(out)

    @classmethod
    def tearDownClass(cls) -> None:
        shutil.rmtree(cls.root)

    def step(self, name: str) -> promote.Step:
        return next(s for s in self.ex.steps if s.name == name)

    def test_declarations_steps_and_references(self) -> None:
        self.assertEqual([d.name for d in self.ex.decls], ["helper", "proof"])
        self.assertEqual([r.target for r in self.ex.decl("proof").refs], ["helper"])
        self.assertEqual(
            [(s.decl, s.ordinal, s.name) for s in self.ex.steps],
            [
                ("helper", 0, "helper"), ("helper", 1, "h1"), ("proof", 0, "proof"),
                ("proof", 1, "key"), ("proof", 2, "two"), ("proof", 3, "this"),
            ],
        )  # fmt: skip
        key = self.step("key")
        self.assertTrue(key.sorry)
        self.assertEqual(key.binders, ("n",))  # an open step needs only what its type uses
        self.assertEqual(key.statement, "∀ (n : Nat), n ≤ n * n")
        self.assertEqual(self.step("two").local_refs, ("helper",))
        self.assertEqual(self.step("h1").binders, ("n", "hn"))  # omega's proof uses hn
        line = self.text.splitlines()[key.span.start.line - 1]
        self.assertTrue(line.strip().startswith("have key"))
        self.assertEqual(promote.source_of(self.text, key.proof), "by\n    sorry")

    def promoted(self, name: str) -> tuple[Path, promote.Promotion]:
        root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, root)
        shutil.copytree(self.root / "Theorems", root / "Theorems")
        p = promote.promote(self.p, self.a, self.text, self.ex, self.step(name))
        for path, text in p.files:
            f = root / path
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text(text, encoding="utf-8")
        return root, p

    def test_a_proved_step_compiles_and_x_is_audited(self) -> None:
        for name in ("h1", "helper", "two"):
            with self.subTest(name):
                root, p = self.promoted(name)
                assert p.x_attempt is not None and p.p_attempt is not None
                self.assertEqual(arginf.fast_check(root, p.statement, p.x_attempt), [])
                self.assertEqual(
                    arginf.check_attempt(layout.attempt_dir(root, self.p, p.p_attempt)), []
                )
                # P's continuation still holds `key`'s sorry: it compiles, only the audit fails.
                errors = arginf.fast_check(root, self.p, p.p_attempt) or []
                self.assertEqual([e for e in errors if "sorryAx" not in e], [])

    def test_an_open_step_gives_a_complete_reduction(self) -> None:
        root, p = self.promoted("key")
        assert p.reduction is not None and p.c_attempt is not None
        self.assertIsNone(p.x_attempt)
        self.assertEqual(arginf.fast_check(root, p.statement), [])
        self.assertEqual(arginf.fast_check(root, p.reduction, p.c_attempt), [])


if __name__ == "__main__":
    unittest.main()
