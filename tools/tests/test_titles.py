"""Short titles: a cited title where the source has one, else one from the pinned reading model.

User stories:
- As a reader, I see a short, named title (like "Goldbach's conjecture") on every seeded and
  imported statement, instead of a bare declaration name such as DivisorG3.pow_reduce.
- As a reader, I can tell a title the original authors or a maintainer gave (cited) from one the
  model wrote (generated, unverified), and see which model and prompt wrote it.
- As an importer maintainer, a stylized title upstream already gives a declaration (Mathlib's
  `/-- **Name**: ... -/` docstring convention) becomes the cited title, never a generated one.
- As a maintainer, model output can only publish a short plain title: no markup, Lean names,
  LaTeX, control or bidi characters, whatever the model replies.
- As the project, CI spends model time only on seeded or imported statements without a cited
  title, and only when they are new or the model or prompt changed.
"""

import tempfile
import unittest
from pathlib import Path
from typing import Any

from tools import arginf, layout, readings, titles

SHA = "a" * 64
H1, H2, H3 = "a" * 20, "b" * 20, "c" * 20


def source(title: str, decl: str | None) -> dict[str, Any]:
    origin = None if decl is None else {"decl": decl, "name": "Up"}
    return {"title": title, "references": [], "origin": origin, "solved": None}


def tag(h: str, title: str | None, sha: str = SHA, prompt: str = "p" * 64) -> dict[str, Any]:
    return {
        "hash": h,
        "title": title,
        "raw": title or "",
        "model": "M",
        "modelSha256": sha,
        "runtime": "r",
        "cpu": "c",
        "promptSha256": prompt,
        "seconds": 1.0,
    }


class CitedTitleTests(unittest.TestCase):
    def test_a_maintainer_title_is_cited(self) -> None:
        s = source("Goldbach's conjecture", "GoldbachConjecture.goldbach")
        self.assertEqual(titles.cited_title(s), "Goldbach's conjecture")
        self.assertEqual(titles.cited_title(source("Antihydra", "Bmo.antihydra")), "Antihydra")

    def test_a_declaration_name_is_not_a_title(self) -> None:
        self.assertIsNone(
            titles.cited_title(source("DivisorG3.pow_reduce", "DivisorG3.pow_reduce"))
        )
        self.assertIsNone(titles.cited_title(source("pow_reduce", "DivisorG3.pow_reduce")))
        self.assertIsNone(titles.cited_title(source("GKRational.bne", None)))
        self.assertIsNone(titles.cited_title(source("columnVolume_eq_minor", None)))

    def test_no_source_or_a_malformed_one_has_no_cited_title(self) -> None:
        self.assertIsNone(titles.cited_title(None))
        self.assertIsNone(titles.cited_title({"title": 3}))
        self.assertIsNone(titles.cited_title({"title": "  "}))


class StylizedDocstringTests(unittest.TestCase):
    SRC = (
        "import Mathlib\n"
        "/-- **Cayley–Hamilton theorem**: a matrix satisfies its characteristic polynomial. -/\n"
        "theorem aeval_self_charpoly : True := trivial\n"
        "\n"
        "/-- Only the pair on the quotient has to commute. -/\n"
        "theorem adjoin_box : True := trivial\n"
        "@[simp]\n"
        "/-- **Bertrand's postulate** -/\n"
        "theorem bertrand : True := trivial\n"
        "/-- The **binomial** theorem, with a bold word mid-sentence. -/\n"
        "theorem add_pow : True := trivial\n"
        "/--\n"
        "**Fermat's little theorem.**\n"
        "Stated for primes. -/\n"
        "omit [Fintype k] in\n"
        "theorem flt : True := trivial\n"
    )

    def test_leading_bold_phrase_of_the_declarations_docstring(self) -> None:
        self.assertEqual(titles.stylized_title(self.SRC, 3), "Cayley–Hamilton theorem")
        self.assertEqual(titles.stylized_title(self.SRC, 9), "Bertrand's postulate")
        self.assertEqual(titles.stylized_title(self.SRC, 16), "Fermat's little theorem")

    def test_descriptions_without_a_leading_bold_name_give_nothing(self) -> None:
        self.assertIsNone(titles.stylized_title(self.SRC, 6))
        self.assertIsNone(titles.stylized_title(self.SRC, 11))

    def test_no_docstring_bad_lines_and_long_or_marked_up_names_give_nothing(self) -> None:
        self.assertIsNone(titles.stylized_title(self.SRC, 1))
        self.assertIsNone(titles.stylized_title(self.SRC, 0))
        self.assertIsNone(titles.stylized_title(self.SRC, 999))
        long = "/-- **" + "word " * 20 + "** -/\ntheorem t : True := trivial\n"
        self.assertIsNone(titles.stylized_title(long, 2))
        tex = "/-- **The $x^2$ bound** -/\ntheorem t : True := trivial\n"
        self.assertIsNone(titles.stylized_title(tex, 2))

    def test_a_docstring_separated_by_code_belongs_to_something_else(self) -> None:
        src = "/-- **Named** -/\ndef helper := 1\ntheorem t : True := trivial\n"
        self.assertIsNone(titles.stylized_title(src, 3))


class ParseTests(unittest.TestCase):
    def test_plain_titles_pass_and_are_capitalized(self) -> None:
        self.assertEqual(
            titles.parse_title("Column volumes are minors"), "Column volumes are minors"
        )
        self.assertEqual(
            titles.parse_title("finiteness of principal ideals"), "Finiteness of principal ideals"
        )
        self.assertEqual(
            titles.parse_title("Gerstenhaber–Taussky bound (rank 3)"),
            "Gerstenhaber–Taussky bound (rank 3)",
        )

    def test_powers_and_equations_in_plain_text_pass(self) -> None:
        # From the first run on Lin's batch 1: refused for `^`, which plain text can show.
        got = titles.parse_title("The kernel of evaluation is generated by X^N")
        self.assertEqual(got, "The kernel of evaluation is generated by X^N")
        self.assertEqual(titles.parse_title("Rank equals n = 3"), "Rank equals n = 3")

    def test_a_bare_think_tag_before_the_title_is_ignored(self) -> None:
        # Second run, with /no_think: 20 of 50 replies were "<think>\n\n<title>" (the closing
        # tag is a special token llama.cpp doesn't print).
        self.assertEqual(
            titles.parse_title("<think>\n\nUniformizer jet isomorphism"),
            "Uniformizer jet isomorphism",
        )
        self.assertEqual(
            titles.parse_title("<think>\n</think>\n\nPower reduction"), "Power reduction"
        )

    def test_an_unfinished_thinking_block_is_no_title(self) -> None:
        # Also from that run: Qwen3 sometimes thinks anyway and hits the token cap mid-thought.
        self.assertIsNone(titles.parse_title("<think>\nOkay, let's see. The user wants a short"))

    def test_formatting_noise_is_removed(self) -> None:
        self.assertEqual(titles.parse_title('**"Jet exactness."**\n'), "Jet exactness")
        self.assertEqual(
            titles.parse_title("Title: Kernel of the first coefficients"),
            "Kernel of the first coefficients",
        )
        self.assertEqual(
            titles.parse_title("# Power reduction\n\nExplanation follows."), "Power reduction"
        )
        self.assertEqual(
            titles.parse_title("<think>\nhmm\n</think>\n\nPower   reduction<|im_end|>"),
            "Power reduction",
        )

    def test_markup_lean_names_and_tex_are_refused(self) -> None:
        for bad in (
            "",
            "   ",
            "The $x^2$ bound",
            "DivisorG3.pow_reduce",
            "pow_reduce lemma",
            "<script>alert(1)</script>",
            "Title with `code`",
            "A {braced} title",
            "Back\\slash",
            "Bidi \u202etrick",
            "Zero\u200bwidth",
            "Ctrl\x07char",
        ):
            self.assertIsNone(titles.parse_title(bad), bad)

    def test_a_mixed_case_word_from_the_statement_is_kept(self) -> None:
        # Third run: "SAT in P for encCNF encoding" was refused, which left the three composed
        # statements built on it untitled too. Plain text; names with `_` or `.` stay refused.
        self.assertEqual(
            titles.parse_title("SAT in P for encCNF encoding"), "SAT in P for encCNF encoding"
        )

    def test_too_long_titles_are_refused(self) -> None:
        self.assertIsNone(titles.parse_title(" ".join(["word"] * (titles.MAX_WORDS + 1))))
        self.assertIsNone(titles.parse_title("A" + "b" * titles.MAX_CHARS))
        self.assertIsNotNone(titles.parse_title(" ".join(["word"] * titles.MAX_WORDS)))


class SentenceCaseTests(unittest.TestCase):
    """Adam (2026-12-11): the model mixes Title Case and sentence case, so Python normalizes
    generated titles to sentence case, keeping acronyms, symbols and proper names."""

    def test_title_case_words_after_the_first_are_lowercased(self) -> None:
        self.assertEqual(
            titles.sentence_case("Power Series Module Length Equals Finite Rank"),
            "Power series module length equals finite rank",
        )
        self.assertEqual(
            titles.sentence_case("Finite Dimensional Kernel Rank Equality"),
            "Finite dimensional kernel rank equality",
        )

    def test_acronyms_symbols_and_mixed_case_words_are_kept(self) -> None:
        self.assertEqual(
            titles.sentence_case("One Way Functions Imply SAT Is Not In P"),
            "One way functions imply SAT is not in P",
        )
        self.assertEqual(
            titles.sentence_case("Kernel of Eval Equals Span of X^N"),
            "Kernel of eval equals span of X^N",
        )
        self.assertEqual(
            titles.sentence_case("SAT in P for encCNF encoding"), "SAT in P for encCNF encoding"
        )
        self.assertEqual(
            titles.sentence_case("Free Evaluation Base for 3x3 Matrices"),
            "Free evaluation base for 3x3 matrices",
        )

    def test_proper_names_keep_their_capital_inside_hyphens_and_possessives(self) -> None:
        self.assertEqual(
            titles.sentence_case("Smith Normal Form Span Equality"),
            "Smith normal form span equality",
        )
        self.assertEqual(
            titles.sentence_case("Frobenius Iteration Finiteness"), "Frobenius iteration finiteness"
        )
        self.assertEqual(titles.sentence_case("Simple Lie Algebras"), "Simple Lie algebras")
        self.assertEqual(
            titles.sentence_case("The Cayley–Hamilton Theorem"), "The Cayley–Hamilton theorem"
        )
        self.assertEqual(titles.sentence_case("Fermat's Little Theorem"), "Fermat's little theorem")
        self.assertEqual(titles.sentence_case("Non-Zero Power Series"), "Non-zero power series")

    def test_the_first_word_is_capitalized_and_otherwise_kept(self) -> None:
        self.assertEqual(titles.sentence_case("trdeg of Adjoint Field"), "Trdeg of adjoint field")
        self.assertEqual(titles.sentence_case("SAT not in P"), "SAT not in P")

    def test_generated_titles_are_sentence_cased_but_cited_ones_are_not(self) -> None:
        self.assertEqual(
            titles.parse_title("Uniformizer Jet Isomorphism"), "Uniformizer jet isomorphism"
        )
        src = "/-- **The Binomial Theorem**: more. -/\ntheorem t : True := trivial\n"
        self.assertEqual(titles.stylized_title(src, 2), "The Binomial Theorem")
        cited: dict[str, object] = {"title": "Erdős Problem 203", "references": [], "origin": None}
        self.assertEqual(titles.cited_title(cited), "Erdős Problem 203")


class PromptTests(unittest.TestCase):
    def _root(self) -> tuple[Path, str]:
        root = Path(tempfile.mkdtemp())
        (root / "Theorems").mkdir()
        return root, arginf.new_theorem(root, "∀ n : Nat, n + 0 = n", imports=("Init",))

    def test_prompt_has_the_statement_and_upstream_name_but_not_the_hash(self) -> None:
        root, h = self._root()
        msg = titles.user_message(root, h, "Nat.add_zero")
        self.assertIn(readings.statement_lean(root, h), msg)
        self.assertIn("Nat.add_zero", msg)
        self.assertNotIn(h, msg)
        self.assertIn(str(titles.MAX_WORDS), msg)

    def test_prompt_turns_qwen3_thinking_off(self) -> None:
        # Qwen3's documented soft switch; the empty think block in the template alone wasn't
        # enough on 14 of 50 statements in the first run.
        root, h = self._root()
        self.assertTrue(titles.user_message(root, h, "N.a").endswith(titles.NO_THINK))
        self.assertEqual(titles.NO_THINK, "/no_think")

    def test_prompt_without_an_upstream_name_and_braces_in_lean_are_safe(self) -> None:
        root = Path(tempfile.mkdtemp())
        (root / "Theorems").mkdir()
        h = arginf.new_theorem(root, "∀ s : Set Nat, s = {x | x ∈ s}", imports=("Init",))
        msg = titles.user_message(root, h, None)
        self.assertIn("{x | x ∈ s}", msg)
        self.assertNotIn("{decl}", msg)
        self.assertNotIn("{lean}", msg)

    def test_prompt_digest_changes_with_the_upstream_name(self) -> None:
        root, h = self._root()
        a = readings.digest(titles.user_message(root, h, "A.a"))
        self.assertNotEqual(a, readings.digest(titles.user_message(root, h, "B.b")))


class TargetTests(unittest.TestCase):
    """Adam (2026-12-11): every atomic statement without an original title gets one, including
    contributor statements with no sources.toml entry, and existing ones are backfilled."""

    def test_every_atomic_statement_without_a_cited_title(self) -> None:
        root = Path(tempfile.mkdtemp())
        (root / "Theorems").mkdir()
        named = arginf.new_theorem(root, "∀ n : Nat, n + 0 = n", imports=("Init",))
        bare = arginf.new_theorem(root, "∀ n : Nat, 0 + n = n", imports=("Init",))
        plain = arginf.new_theorem(root, "∀ n : Nat, n * 1 = n", imports=("Init",))
        cited = {
            named: ("Right identity of addition", "Nat.add_zero"),
            bare: ("Nat.zero_add", "Nat.zero_add"),
        }
        self.assertEqual(titles.targets(root, cited), {bare: "Nat.zero_add", plain: None})

    def test_composed_statements_are_left_to_their_parts(self) -> None:
        root = Path(tempfile.mkdtemp())
        (root / "Theorems").mkdir()
        a = arginf.new_theorem(root, "∀ n : Nat, n + 0 = n", imports=("Init",))
        b = arginf.new_theorem(root, "∀ n : Nat, 0 + n = n", imports=("Init",))
        c = arginf.compose_statement(root, f"{a} -> {b}")
        self.assertEqual(set(titles.targets(root, {})), {a, b})
        self.assertNotIn(c, titles.targets(root, {}))

    def test_entries_without_a_statement_folder_are_skipped(self) -> None:
        root = Path(tempfile.mkdtemp())
        (root / "Theorems").mkdir()
        self.assertEqual(titles.targets(root, {H1: ("x.y", "x.y")}), {})


class CacheTests(unittest.TestCase):
    def test_only_new_or_changed_statements_are_titled(self) -> None:
        prompts = {H1: "p" * 64, H2: "q" * 64}
        old = [tag(H1, "One")]
        self.assertEqual(titles.missing([H1, H2], old, SHA, prompts), [H2])
        self.assertEqual(
            titles.missing([H1], [tag(H1, "One", prompt="z" * 64)], SHA, prompts), [H1]
        )
        self.assertEqual(titles.missing([H1], old, "d" * 64, prompts), [H1])

    def test_a_refused_reply_is_not_retried_until_something_changes(self) -> None:
        self.assertEqual(titles.missing([H1], [tag(H1, None)], SHA, {H1: "p" * 64}), [])

    def test_merge_replaces_by_hash_and_model(self) -> None:
        merged = titles.merge([tag(H1, "One"), tag(H2, "Two")], [tag(H1, "Uno")])
        self.assertEqual([t["hash"] for t in merged], [H1, H2])
        self.assertEqual(merged[0]["title"], "Uno")


class EmbedTests(unittest.TestCase):
    def _index(self) -> dict[str, Any]:
        return {
            "theorems": [
                {"hash": H1, "statement": "x", "source": source("Goldbach's conjecture", "G.g")},
                {"hash": H2, "statement": "x", "source": source("D.pow_reduce", "D.pow_reduce")},
                {"hash": H3, "statement": "x", "source": None},
            ]
        }

    def test_cited_titles_win_and_generated_ones_carry_reproduction_details(self) -> None:
        tags = [tag(H1, "Model title"), tag(H2, "Power reduction")]
        out = titles.embed(self._index(), tags, {SHA})["theorems"]
        self.assertEqual(out[0]["shortTitle"], {"text": "Goldbach's conjecture", "kind": "cited"})
        self.assertEqual(
            out[1]["shortTitle"],
            {
                "text": "Power reduction",
                "kind": "generated",
                "model": "M",
                "modelSha256": SHA,
                "runtime": "r",
                "cpu": "c",
                "promptSha256": "p" * 64,
            },
        )
        self.assertIsNone(out[2]["shortTitle"])

    def test_the_title_is_parsed_again_from_the_cached_raw_reply(self) -> None:
        # So a parser fix reaches cached replies without running the model again.
        fixed = {**tag(H2, None), "raw": "<think>\n\nPower reduction"}
        out = titles.embed(self._index(), [fixed], {SHA})["theorems"][1]["shortTitle"]
        self.assertEqual(out["text"], "Power reduction")
        forged = {**tag(H2, "Power reduction"), "raw": "<b>evil</b>"}
        self.assertIsNone(titles.embed(self._index(), [forged], {SHA})["theorems"][1]["shortTitle"])

    def test_raw_output_and_timings_are_never_published(self) -> None:
        out = titles.embed(self._index(), [tag(H2, "Power reduction")], {SHA})["theorems"][1]
        self.assertNotIn("raw", out["shortTitle"])
        self.assertNotIn("seconds", out["shortTitle"])

    def test_embed_revalidates_and_drops_unallowlisted_models(self) -> None:
        forged = [tag(H2, "<b>evil</b>")]
        self.assertIsNone(titles.embed(self._index(), forged, {SHA})["theorems"][1]["shortTitle"])
        ok = [tag(H2, "Power reduction")]
        self.assertIsNone(titles.embed(self._index(), ok, {"d" * 64})["theorems"][1]["shortTitle"])

    def test_composed_statements_get_no_generated_title(self) -> None:
        idx = {
            "theorems": [{"hash": H2, "statement": f"¬Theorems.«{H1}».statement", "source": None}]
        }
        out = titles.embed(idx, [tag(H2, "Something")], {SHA})["theorems"][0]
        self.assertIsNone(out["shortTitle"])


class DecodingTests(unittest.TestCase):
    def test_titles_use_the_deterministic_decoding_with_a_short_cap(self) -> None:
        args = readings.generation_args(Path("b"), Path("m"), Path("p"), titles.MAX_TOKENS)
        joined = " ".join(args)
        for flag in ("--temp 0", "--top-k 1", "--seed 0", f"-n {titles.MAX_TOKENS}"):
            self.assertIn(flag, joined)
        self.assertLess(titles.MAX_TOKENS, readings.MAX_TOKENS)


class LayoutTests(unittest.TestCase):
    def test_targets_use_the_sharded_layout(self) -> None:
        root = Path(tempfile.mkdtemp())
        (root / "Theorems").mkdir()
        h = arginf.new_theorem(root, "∀ n : Nat, n + 0 = n", imports=("Init",))
        self.assertTrue((layout.statement_dir(root, h) / "Statement.lean").is_file())
        self.assertEqual(titles.targets(root, {h: ("N.add_zero", "N.add_zero")}), {h: "N.add_zero"})


if __name__ == "__main__":
    unittest.main()
