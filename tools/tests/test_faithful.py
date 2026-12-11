"""The faithfulness check: seeded statements against the upstream theorems they restate."""

import json
import tempfile
import unittest
from pathlib import Path
from typing import Any

from tools import arginf, faithful

COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LIN = "54c3e27589c55fa18f8679ef01b1e30feb2a9915"


def origin(key: str, url: str, commit: str) -> str:
    return (
        f'\n[origins.{key}]\nname = "{key}"\nurl = "{url}"\ncommit = "{commit}"\n'
        'license = "Apache-2.0"\nchanges = "Restated."\n'
    )


def entry(h: str, origin_key: str, decl: str, file: str) -> str:
    return (
        f'\n[statements."{h}"]\ntitle = "T"\norigin = "{origin_key}"\ndecl = "{decl}"\n'
        f'file = "{file}"\ncopyright = "Copyright 2025 X"\n'
        'references = ["https://example.org/x"]\n'
    )


class Repo:
    def __init__(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.a = arginf.new_theorem(self.root, "∀ n : ℕ, n + 0 = n")
        self.b = arginf.new_theorem(self.root, "∀ n : ℕ, 0 + n = n")
        self.c = arginf.new_theorem(self.root, "∃ n : ℕ, n = 1")
        self.plain = arginf.new_theorem(self.root, "∃ n : ℕ, n = 2")  # cited by link only
        self.composed = arginf.new_theorem(
            self.root,
            f"Theorems.«{self.a}».statement → Theorems.«{self.b}».statement",
            ("Mathlib", f"Theorems.«{self.a[:2]}».«{self.a}».Statement",
             f"Theorems.«{self.b[:2]}».«{self.b}».Statement"),
        )  # fmt: skip
        text = (
            origin("fc", "https://github.com/google-deepmind/formal-conjectures", COMMIT)
            + origin("lin", "https://github.com/lin522026298/three-commuting-matrices", LIN)
            + entry(self.a, "fc", "Erdos68.erdos_68", "FormalConjectures/ErdosProblems/68.lean")
            + entry(self.b, "fc", "Andrica.andrica", "FormalConjectures/Wikipedia/Andrica.lean")
            + entry(self.c, "lin", "Lin.target", "Lin/Main.lean")
            + entry(self.composed, "fc", "X.y", "FormalConjectures/X.lean")
            + f'\n[statements."{self.plain}"]\ntitle = "P"\n'
            'references = ["https://example.org/p"]\n'
        )
        (self.root / "sources.toml").write_text(text, encoding="utf-8")

    def close(self) -> None:
        self._tmp.cleanup()


class PlanTests(unittest.TestCase):
    def setUp(self) -> None:
        self.repo = Repo()
        self.addCleanup(self.repo.close)

    def test_origins_with_seeded_statements_are_listed_in_order(self) -> None:
        self.assertEqual(faithful.origins(self.repo.root), ["fc", "lin"])

    def test_targets_carry_decl_module_and_statement_text(self) -> None:
        plan = faithful.plan(self.repo.root, "fc")
        self.assertEqual(plan.repository, "google-deepmind/formal-conjectures")
        self.assertEqual(plan.commit, COMMIT)
        by_hash = {t.hash: t for t in plan.targets}
        self.assertEqual(set(by_hash), {self.repo.a, self.repo.b})
        a = by_hash[self.repo.a]
        self.assertEqual(a.decl, "Erdos68.erdos_68")
        self.assertEqual(a.module, "FormalConjectures.ErdosProblems.68")
        self.assertEqual(a.text, "∀ n : ℕ, n + 0 = n")
        self.assertEqual(plan.modules, (
            "FormalConjectures.ErdosProblems.68", "FormalConjectures.Wikipedia.Andrica",
        ))  # fmt: skip

    def test_statements_that_import_other_statements_are_skipped_with_a_reason(self) -> None:
        plan = faithful.plan(self.repo.root, "fc")
        self.assertEqual(len(plan.skipped), 1)
        self.assertIn(self.repo.composed, plan.skipped[0])
        self.assertIn("imports other statements", plan.skipped[0])

    def test_unknown_origin_is_an_error(self) -> None:
        with self.assertRaises(faithful.FaithfulError):
            faithful.plan(self.repo.root, "nope")

    def test_the_request_is_one_json_line_per_target(self) -> None:
        plan = faithful.plan(self.repo.root, "fc")
        lines = faithful.request_lines(plan).splitlines()
        self.assertEqual(len(lines), 2)
        rows = [json.loads(x) for x in lines]
        self.assertEqual({r["hash"] for r in rows}, {self.repo.a, self.repo.b})
        self.assertEqual(set(rows[0]), {"hash", "decl", "text"})

    def test_bad_decl_or_file_values_are_refused(self) -> None:
        for decl, file in (
            ("Erdos68.erdos_68; x", "FormalConjectures/A.lean"),
            ("Erdos68.erdos_68", "../A.lean"),
            ("Erdos68.erdos_68", "FormalConjectures/A.txt"),
            ("Erdos68.erdos_68", "FormalConjectures/A B.lean"),
        ):
            with self.subTest(decl=decl, file=file):
                self.assertIsNotNone(faithful.target_error(decl, file))
        self.assertIsNone(faithful.target_error("Erdos68.erdos_68", "FormalConjectures/A.lean"))
        self.assertIsNone(faithful.target_error("Kourovka.«8.8».k_8b", "FormalConjectures/A.lean"))
        self.assertIsNotNone(faithful.target_error("A.«b»c", "FormalConjectures/A.lean"))
        self.assertIsNotNone(faithful.target_error('A.«b"»', "FormalConjectures/A.lean"))


class LakeTargetTests(unittest.TestCase):
    def test_parts_that_are_not_identifiers_are_quoted(self) -> None:
        self.assertEqual(faithful.lake_target("A.B.68"), "A.B.«68»")
        self.assertEqual(faithful.lake_target("A.Kourovka.20_51"), "A.Kourovka.«20_51»")
        self.assertEqual(faithful.lake_target("A.Wikipedia.Andrica"), "A.Wikipedia.Andrica")


class ResultTests(unittest.TestCase):
    def setUp(self) -> None:
        self.repo = Repo()
        self.addCleanup(self.repo.close)
        self.plan = faithful.plan(self.repo.root, "fc")

    def out(self, *rows: dict[str, Any]) -> str:
        return "".join(json.dumps(r) + "\n" for r in rows)

    def test_each_target_gets_its_result(self) -> None:
        a, b = self.repo.a, self.repo.b
        got = faithful.parse_results(
            self.plan,
            self.out(
                {"hash": a, "ok": True, "why": ""}, {"hash": b, "ok": False, "why": "not defeq"}
            ),
        )
        self.assertEqual(got, {a: None, b: "not defeq"})

    def test_missing_unknown_or_malformed_lines_never_count_as_a_match(self) -> None:
        a, b = self.repo.a, self.repo.b
        got = faithful.parse_results(
            self.plan,
            "not json\n"
            + self.out(
                {"hash": "f" * 20, "ok": True, "why": ""},
                {"hash": a, "ok": "yes", "why": ""},
                {"hash": a, "ok": True},
            ),
        )
        self.assertEqual(set(got), {a, b})
        self.assertIsNotNone(got[a])
        self.assertEqual(got[b], "no result from the checker")

    def test_a_later_failure_for_the_same_hash_wins(self) -> None:
        a = self.repo.a
        got = faithful.parse_results(
            self.plan,
            self.out({"hash": a, "ok": True, "why": ""}, {"hash": a, "ok": False, "why": "x"}),
        )
        self.assertEqual(got[a], "x")

    def test_reasons_are_one_line_and_bounded_and_safe_for_markdown(self) -> None:
        a = self.repo.a
        why = "line1\nline2 `code` " + "z" * 1000
        got = faithful.parse_results(self.plan, self.out({"hash": a, "ok": False, "why": why}))
        reason = got[a]
        assert reason is not None
        self.assertNotIn("\n", reason)
        self.assertNotIn("`", reason)
        self.assertLessEqual(len(reason), faithful.MAX_REASON)

    def test_the_report_lists_matches_mismatches_and_skips(self) -> None:
        a, b = self.repo.a, self.repo.b
        results = {a: None, b: "not defeq"}
        text = faithful.report(self.plan, results)
        self.assertIn("1 of 2", text)
        self.assertIn(b, text)
        self.assertIn("not defeq", text)
        self.assertIn("Andrica.andrica", text)
        self.assertIn(self.repo.composed, text)  # skipped, with its reason

    def test_the_cli_writes_inputs_and_fails_on_a_mismatch(self) -> None:
        import contextlib
        import io

        out = Path(self.repo.root, "out")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            code = faithful.main(["plan", "--root", str(self.repo.root), "--origin", "fc",
                                  "--out", str(out)])  # fmt: skip
        self.assertEqual(code, 0)
        self.assertIn(f"commit={COMMIT}", buf.getvalue().splitlines())
        self.assertIn("repository=google-deepmind/formal-conjectures", buf.getvalue())
        self.assertTrue((out / "request.jsonl").is_file())
        mods = (out / "modules.txt").read_text(encoding="utf-8").split()
        self.assertEqual(len(mods), 2)
        targets = (out / "targets.txt").read_text(encoding="utf-8").split()
        self.assertIn("FormalConjectures.ErdosProblems.«68»", targets)
        self.assertIn("def main", (out / "Run.lean").read_text(encoding="utf-8"))
        res = out / "results.jsonl"
        a, b = self.repo.a, self.repo.b
        res.write_text(self.out({"hash": a, "ok": True, "why": ""}), encoding="utf-8")
        summary = out / "summary.md"
        argv = ["report", "--root", str(self.repo.root), "--origin", "fc",
                "--results", str(res), "--summary", str(summary)]  # fmt: skip
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(faithful.main(argv), 1)
        self.assertIn(b, summary.read_text(encoding="utf-8"))
        res.write_text(
            self.out({"hash": a, "ok": True, "why": ""}, {"hash": b, "ok": True, "why": ""}),
            encoding="utf-8",
        )
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(faithful.main(argv), 0)


class LeanSourceTests(unittest.TestCase):
    def test_the_checker_reuses_the_importers_round_trip(self) -> None:
        root = Path(__file__).resolve().parents[1]
        src = faithful.checker_source(root / "lean")
        self.assertIn("def roundTrips", src)  # from Extract.lean
        self.assertIn("namespace ArginfFaithful", src)
        self.assertEqual(src.count("def main"), 1)  # Extract's and Spine's mains are cut


if __name__ == "__main__":
    unittest.main()
