"""Where seeded statements come from: sources.toml (maintainer-only), its checks and the index."""

import tempfile
import unittest
from pathlib import Path

from tools import arginf, incremental, layout, ledger, publish, sources

REPO = Path(__file__).resolve().parents[2]
COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"

ORIGIN = f"""
[origins.fc]
name = "Formal Conjectures"
url = "https://github.com/google-deepmind/formal-conjectures"
commit = "{COMMIT}"
license = "Apache-2.0"
changes = "Restated as `def statement : Prop`."
"""


def entry(h: str, **over: str) -> str:
    fields = {
        "title": '"Twin prime conjecture"',
        "origin": '"fc"',
        "decl": '"TwinPrimes.twin_primes"',
        "file": '"FormalConjectures/Wikipedia/TwinPrimes.lean"',
        "copyright": '"Copyright 2025 The Formal Conjectures Authors"',
        "references": '["https://en.wikipedia.org/wiki/Twin_prime"]',
    }
    fields.update(over)
    body = "".join(f"{k} = {v}\n" for k, v in fields.items() if v != "")
    return f'\n[statements."{h}"]\n{body}'


class Repo:
    """A temporary checkout with two statements."""

    def __init__(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.h1 = arginf.new_theorem(self.root, "∀ n : Nat, n + 0 = n", ("Init",))
        self.h2 = arginf.new_theorem(self.root, "∀ n : Nat, 0 + n = n", ("Init",))

    def write(self, text: str) -> None:
        (self.root / sources.SOURCES_FILE).write_text(text, encoding="utf-8")

    def load(self) -> tuple[sources.Sources, list[str]]:
        return sources.load(self.root)

    def close(self) -> None:
        self._tmp.cleanup()


class LoadTests(unittest.TestCase):
    def setUp(self) -> None:
        self.repo = Repo()
        self.addCleanup(self.repo.close)

    def assertError(self, text: str, fragment: str) -> None:
        self.repo.write(text)
        _, errors = self.repo.load()
        self.assertTrue(any(fragment in e for e in errors), f"{fragment!r} not in {errors}")

    def test_no_file_means_no_sources_and_no_errors(self) -> None:
        got, errors = self.repo.load()
        self.assertEqual(errors, [])
        self.assertEqual(got.citations, {})

    def test_a_valid_entry_parses_into_dataclasses(self) -> None:
        self.repo.write(ORIGIN + entry(self.repo.h1, line="42"))
        got, errors = self.repo.load()
        self.assertEqual(errors, [])
        c = got.citations[self.repo.h1]
        self.assertIsInstance(c, sources.Citation)
        self.assertEqual(c.title, "Twin prime conjecture")
        self.assertEqual(c.references, ("https://en.wikipedia.org/wiki/Twin_prime",))
        assert c.origin is not None
        self.assertEqual(c.origin.license, "Apache-2.0")
        self.assertEqual(c.decl, "TwinPrimes.twin_primes")
        self.assertEqual(c.line, 42)
        self.assertEqual(
            c.permalink(),
            "https://github.com/google-deepmind/formal-conjectures/blob/"
            f"{COMMIT}/FormalConjectures/Wikipedia/TwinPrimes.lean#L42",
        )

    def test_own_formalization_needs_references_but_no_license(self) -> None:
        own = (
            f'[statements."{self.repo.h1}"]\ntitle = "Folklore"\n'
            'references = ["https://oeis.org/A000045"]\n'
        )
        self.repo.write(own)
        got, errors = self.repo.load()
        self.assertEqual(errors, [])
        c = got.citations[self.repo.h1]
        self.assertIsNone(c.origin)
        self.assertIsNone(c.permalink())

    def test_own_formalization_must_not_carry_origin_fields(self) -> None:
        self.assertError(
            f'[statements."{self.repo.h1}"]\ntitle = "T"\ndecl = "X.y"\n'
            'references = ["https://oeis.org/A000045"]\n',
            "only with origin",
        )

    def test_references_are_required(self) -> None:
        self.assertError(ORIGIN + entry(self.repo.h1, references="[]"), "at least one reference")
        self.assertError(ORIGIN + entry(self.repo.h1, references=""), "missing key 'references'")

    def test_licenses_that_do_not_allow_importing_are_refused(self) -> None:
        for bad in ("CC-BY-SA-4.0", "GPL-3.0-only", "proprietary", ""):
            with self.subTest(bad=bad):
                self.assertError(
                    ORIGIN.replace('"Apache-2.0"', f'"{bad}"') + entry(self.repo.h1),
                    "license",
                )

    def test_permissive_licenses_are_accepted(self) -> None:
        for good in sorted(sources.IMPORTABLE_LICENSES):
            with self.subTest(good=good):
                self.repo.write(ORIGIN.replace('"Apache-2.0"', f'"{good}"') + entry(self.repo.h1))
                self.assertEqual(self.repo.load()[1], [])

    def test_copyright_is_required_with_an_origin(self) -> None:
        self.assertError(ORIGIN + entry(self.repo.h1, copyright=""), "missing key 'copyright'")

    def test_unknown_keys_are_refused_everywhere(self) -> None:
        self.assertError(ORIGIN + "\n[extra]\nx = 1\n", "unknown table 'extra'")
        self.assertError(ORIGIN + 'stars = "5"\n' + entry(self.repo.h1), "unknown key 'stars'")
        self.assertError(ORIGIN + entry(self.repo.h1, author='"me"'), "unknown key 'author'")

    def test_statement_must_exist_and_be_a_hash(self) -> None:
        self.assertError(ORIGIN + entry("0" * 20), "no statement folder")
        self.assertError(ORIGIN + entry("not-a-hash"), "not a statement hash")

    def test_origin_must_be_declared(self) -> None:
        self.assertError(ORIGIN + entry(self.repo.h1, origin='"nope"'), "unknown origin 'nope'")

    def test_origin_fields_are_checked(self) -> None:
        cases = {
            '"http://github.com/x/y"': "https://github.com/",
            '"https://evil.example/x/y"': "https://github.com/",
            '"https://github.com/x/y/../z"': "https://github.com/",
        }
        for url, frag in cases.items():
            with self.subTest(url=url):
                bad = ORIGIN.replace('"https://github.com/google-deepmind/formal-conjectures"', url)
                self.assertError(bad + entry(self.repo.h1), frag)
        self.assertError(ORIGIN.replace(COMMIT, "main") + entry(self.repo.h1), "commit")

    def test_changes_must_be_stated(self) -> None:
        bad = ORIGIN.replace('"Restated as `def statement : Prop`."', '""')
        self.assertError(bad + entry(self.repo.h1), "changes")

    def test_file_and_decl_are_checked(self) -> None:
        for path in ('"../etc/passwd"', '"/abs.lean"', '"A/B.txt"', '"A//B.lean"', '"A/./B.lean"'):
            with self.subTest(path=path):
                self.assertError(ORIGIN + entry(self.repo.h1, file=path), "file")
        self.assertError(ORIGIN + entry(self.repo.h1, decl='"has space"'), "decl")
        self.assertError(ORIGIN + entry(self.repo.h1, decl=""), "missing key 'decl'")

    def test_line_must_be_a_positive_integer(self) -> None:
        self.assertError(ORIGIN + entry(self.repo.h1, line="0"), "line")
        self.assertError(ORIGIN + entry(self.repo.h1, line='"7"'), "line")
        self.assertError(ORIGIN + entry(self.repo.h1, line="true"), "line")

    def test_references_must_be_https_urls(self) -> None:
        for ref in ('["http://a.example/x"]', '["javascript:alert(1)"]', "[3]", '"https://a.b"'):
            with self.subTest(ref=ref):
                self.assertError(ORIGIN + entry(self.repo.h1, references=ref), "reference")

    def test_text_fields_refuse_control_and_bidi_characters_and_overlong_values(self) -> None:
        self.assertError(ORIGIN + entry(self.repo.h1, title='"a\\u202eb"'), "title")
        self.assertError(ORIGIN + entry(self.repo.h1, title='"a\\nb"'), "title")
        self.assertError(ORIGIN + entry(self.repo.h1, title='""'), "title")
        self.assertError(ORIGIN + entry(self.repo.h1, title=f'"{"x" * 201}"'), "title")

    def test_malformed_toml_is_one_error(self) -> None:
        self.repo.write("[statements\n")
        got, errors = self.repo.load()
        self.assertEqual(len(errors), 1)
        self.assertEqual(got.citations, {})

    def test_bad_entries_are_dropped_and_good_ones_kept(self) -> None:
        self.repo.write(
            ORIGIN + entry(self.repo.h1) + entry(self.repo.h2, references='["ftp://x"]')
        )
        got, errors = self.repo.load()
        self.assertEqual(set(got.citations), {self.repo.h1})
        self.assertEqual(len(errors), 1)


class SolvedTests(unittest.TestCase):
    """Optional `solved`: an open-looking statement whose answer is known elsewhere."""

    def setUp(self) -> None:
        self.repo = Repo()
        self.addCleanup(self.repo.close)

    SOLVED = (
        'solved = { note = "Proved by Lin (2026), preprint.", '
        'references = ["https://doi.org/10.5281/zenodo.24346423"] }'
    )  # a DOI: solved references must be stable links

    def assertError(self, solved: str, fragment: str) -> None:
        self.repo.write(ORIGIN + entry(self.repo.h1) + solved + "\n")
        _, errors = self.repo.load()
        self.assertTrue(any(fragment in e for e in errors), f"{fragment!r} not in {errors}")

    def test_solved_parses_and_reaches_the_index(self) -> None:
        self.repo.write(ORIGIN + entry(self.repo.h1) + self.SOLVED + "\n")
        got, errors = self.repo.load()
        self.assertEqual(errors, [])
        c = got.citations[self.repo.h1]
        assert c.solved is not None
        self.assertEqual(c.solved.note, "Proved by Lin (2026), preprint.")
        self.assertEqual(c.solved.references, ("https://doi.org/10.5281/zenodo.24346423",))
        idx = {t["hash"]: t for t in arginf.build_index(self.repo.root)["theorems"]}
        self.assertEqual(
            idx[self.repo.h1]["source"]["solved"],
            {
                "note": "Proved by Lin (2026), preprint.",
                "by": [],
                "date": None,
                "references": ["https://doi.org/10.5281/zenodo.24346423"],
            },
        )

    def test_solved_by_and_date_are_optional_and_recorded(self) -> None:
        self.repo.write(
            ORIGIN + entry(self.repo.h1) + 'solved = { note = "n", by = ["Y.-c. Lin"], '
            'date = "2026-11", references = ["https://doi.org/10.5281/zenodo.24346423"] }\n'
        )
        got, errors = self.repo.load()
        self.assertEqual(errors, [])
        c = got.citations[self.repo.h1]
        assert c.solved is not None
        self.assertEqual(c.solved.by, ("Y.-c. Lin",))
        self.assertEqual(c.solved.date, "2026-11")
        rec = c.record()["solved"]
        self.assertEqual(rec["by"], ["Y.-c. Lin"])
        self.assertEqual(rec["date"], "2026-11")
        self.repo.write(ORIGIN + entry(self.repo.h1) + self.SOLVED + "\n")
        rec = self.repo.load()[0].citations[self.repo.h1].record()["solved"]
        self.assertEqual((rec["by"], rec["date"]), ([], None))

    def test_solved_by_and_date_are_checked(self) -> None:
        refs = 'references = ["https://doi.org/10.1/x"]'
        for date in ('"2026-13"', '"26"', '"2026-02-30"', '"1500"', "2026", '"2026-1-5"'):
            with self.subTest(date=date):
                self.assertError(f'solved = {{ note = "n", date = {date}, {refs} }}', "date")
        for by in ('"Lin"', "[]", '[""]', '["a\\u202eb"]', '["Lin", "Lin"]', "[3]"):
            with self.subTest(by=by):
                self.assertError(f'solved = {{ note = "n", by = {by}, {refs} }}', "by")
        for date in ('"2026"', '"2026-02"', '"2024-02-29"'):
            with self.subTest(good=date):
                solved = f'solved = {{ note = "n", date = {date}, {refs} }}\n'
                self.repo.write(ORIGIN + entry(self.repo.h1) + solved)
                self.assertEqual(self.repo.load()[1], [])

    def test_solved_is_optional_and_null_when_absent(self) -> None:
        self.repo.write(ORIGIN + entry(self.repo.h1))
        got, _ = self.repo.load()
        self.assertIsNone(got.citations[self.repo.h1].solved)
        self.assertIsNone(got.citations[self.repo.h1].record()["solved"])

    def test_solved_works_without_an_origin(self) -> None:
        self.repo.write(
            f'[statements."{self.repo.h1}"]\ntitle = "T"\n'
            'references = ["https://oeis.org/A000045"]\n' + self.SOLVED + "\n"
        )
        self.assertEqual(self.repo.load()[1], [])

    def test_solved_fields_are_checked(self) -> None:
        self.assertError('solved = "yes"', "solved must be a table")
        self.assertError('solved = { note = "x" }', "missing key 'references'")
        self.assertError(
            'solved = { references = ["https://doi.org/10.1/x"] }', "missing key 'note'"
        )
        self.assertError(
            'solved = { note = "x", references = ["https://doi.org/10.1/x"], who = "me" }',
            "unknown key 'who'",
        )
        self.assertError('solved = { note = "x", references = [] }', "at least one reference")
        self.assertError(
            'solved = { note = "x", references = ["javascript:alert(1)"] }', "reference"
        )
        self.assertError(
            'solved = { note = "a\\u202eb", references = ["https://doi.org/10.1/x"] }', "note"
        )


class LinkRuleTests(unittest.TestCase):
    def setUp(self) -> None:
        self.repo = Repo()
        self.addCleanup(self.repo.close)

    def errors(self, extra: str, **over: str) -> list[str]:
        self.repo.write(ORIGIN + entry(self.repo.h1, **over) + extra)
        return self.repo.load()[1]

    def test_duplicate_references_are_refused(self) -> None:
        dup = '["https://a.example/x", "https://a.example/x"]'
        self.assertTrue(any("duplicate" in e for e in self.errors("", references=dup)))
        solved = f'solved = {{ note = "n", references = {dup} }}\n'
        self.assertTrue(any("duplicate" in e for e in self.errors(solved)))

    def test_solved_references_must_be_stable_links(self) -> None:
        good = [
            "https://doi.org/10.5281/zenodo.24346423",
            "https://arxiv.org/abs/2402.16334",
            "https://arxiv.org/abs/2402.16334v2",
            "https://github.com/google-deepmind/formal-conjectures/blob/"
            "9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/X.lean#L4",
            "https://web.archive.org/web/20261209000000/https://example.org/entry",
        ]
        for url in good:
            with self.subTest(url=url):
                extra = f'solved = {{ note = "n", references = ["{url}"] }}\n'
                self.assertEqual(self.errors(extra), [])
        bad = [
            "https://palomar-registry.org/entry.html?id=X",
            "https://github.com/o/r/blob/main/X.lean",
            "https://web.archive.org/web/https://example.org/entry",
            "https://doi.org.evil.example/10.1/x",
        ]
        for url in bad:
            with self.subTest(url=url):
                extra = f'solved = {{ note = "n", references = ["{url}"] }}\n'
                self.assertTrue(any("stable link" in e for e in self.errors(extra)))

    def test_problem_references_may_be_any_https_page(self) -> None:
        self.assertEqual(self.errors("", references='["https://www.erdosproblems.com/1"]'), [])


class IndexTests(unittest.TestCase):
    def setUp(self) -> None:
        self.repo = Repo()
        self.addCleanup(self.repo.close)

    def test_record_shows_the_source_or_none(self) -> None:
        self.repo.write(ORIGIN + entry(self.repo.h1, line="7"))
        idx = {t["hash"]: t for t in arginf.build_index(self.repo.root)["theorems"]}
        self.assertIsNone(idx[self.repo.h2]["source"])
        src = idx[self.repo.h1]["source"]
        self.assertEqual(src["title"], "Twin prime conjecture")
        self.assertEqual(src["references"], ["https://en.wikipedia.org/wiki/Twin_prime"])
        self.assertEqual(src["origin"]["license"], "Apache-2.0")
        self.assertEqual(src["origin"]["decl"], "TwinPrimes.twin_primes")
        self.assertEqual(
            src["origin"]["copyright"], "Copyright 2025 The Formal Conjectures Authors"
        )
        self.assertTrue(src["origin"]["permalink"].endswith("TwinPrimes.lean#L7"))
        self.assertEqual(
            set(src["origin"]),
            {"name", "url", "commit", "license", "copyright", "changes", "file", "decl",
             "line", "permalink", "lean", "mathlib"},
        )  # fmt: skip
        self.assertEqual(set(src), {"title", "references", "origin", "solved"})

    def test_an_invalid_file_never_reaches_the_index(self) -> None:
        self.repo.write(ORIGIN.replace("Apache-2.0", "CC-BY-SA-4.0") + entry(self.repo.h1))
        idx = {t["hash"]: t for t in arginf.build_index(self.repo.root)["theorems"]}
        self.assertIsNone(idx[self.repo.h1]["source"])

    def test_citations_do_not_change_hashes(self) -> None:
        folder = layout.statement_dir(self.repo.root, self.repo.h1)
        before = (folder / "Statement.lean").read_text(encoding="utf-8")
        self.repo.write(ORIGIN + entry(self.repo.h1))
        self.assertEqual(arginf.statement_hash(before), self.repo.h1)
        self.assertEqual(arginf.check_folder(folder), [])

    def test_check_all_reports_sources_errors(self) -> None:
        self.repo.write(ORIGIN + entry("0" * 20))
        self.assertTrue(any("no statement folder" in e for e in arginf.check_all(self.repo.root)))

    def test_branch_check_validates_a_changed_sources_file(self) -> None:
        self.repo.write(ORIGIN + entry("0" * 20))
        errs = arginf.branch_errors(self.repo.root, [sources.SOURCES_FILE], "infra/x")
        self.assertTrue(any("no statement folder" in e for e in errs))

    def test_sources_file_is_maintainer_only(self) -> None:
        errs = arginf.check_scope([sources.SOURCES_FILE], f"{self.repo.h1}/x")
        self.assertTrue(errs)

    def test_a_changed_sources_file_rebuilds_every_published_record(self) -> None:
        self.assertIn(sources.SOURCES_FILE, publish.FULL_REBUILD_FILES)


def prove(root: Path, h: str, tactic: str = "intro _n\n  rfl") -> str:
    """A sealed attempt on `h` whose body is `tactic` (`sorry` makes it a checkpoint)."""
    a = arginf.start_attempt(root, h, None)
    f = layout.attempt_dir(root, h, a) / "Attempt.lean"
    f.write_text(f.read_text(encoding="utf-8").replace("sorry", tactic), encoding="utf-8")
    return arginf.seal_attempt(f.parent)


SOLVED_LINE = (
    'solved = { note = "Proved elsewhere.", '
    'references = ["https://doi.org/10.5281/zenodo.24346423"] }\n'
)


def external(a: str, h: str, **over: str) -> str:
    fields = {
        "statement": f'"{h}"',
        "by": '["Y.-c. Lin"]',
        "date": '"2026-11"',
        "license": '"Apache-2.0"',
        "copyright": '"Copyright 2026 Y.-c. Lin"',
        "references": '["https://arxiv.org/abs/2402.16334"]',
        "changes": '"Ported to Lean 4 and Mathlib; renamed lemmas."',
    }
    fields.update(over)
    body = "".join(f"{k} = {v}\n" for k, v in fields.items() if v != "")
    return f'\n[externals."{a}"]\n{body}'


class ExternalTests(unittest.TestCase):
    """A proof from elsewhere, added by a maintainer: labelled, credited, composable."""

    def setUp(self) -> None:
        self.repo = Repo()
        self.addCleanup(self.repo.close)
        self.a = prove(self.repo.root, self.repo.h1)
        self.head = ORIGIN + entry(self.repo.h1) + SOLVED_LINE

    def errors(self, text: str) -> list[str]:
        self.repo.write(text)
        return self.repo.load()[1]

    def assertError(self, text: str, fragment: str) -> None:
        errors = self.errors(text)
        self.assertTrue(any(fragment in e for e in errors), f"{fragment!r} not in {errors}")

    def test_a_valid_external_parses_into_a_dataclass(self) -> None:
        self.repo.write(self.head + external(self.a, self.repo.h1))
        got, errors = self.repo.load()
        self.assertEqual(errors, [])
        x = got.externals[self.a]
        self.assertIsInstance(x, sources.External)
        self.assertEqual(x.statement, self.repo.h1)
        self.assertEqual(x.by, ("Y.-c. Lin",))
        self.assertEqual(x.date, "2026-11")
        self.assertEqual(x.license, "Apache-2.0")
        self.assertEqual(x.references, ("https://arxiv.org/abs/2402.16334",))

    def test_the_index_labels_the_external_attempt_only(self) -> None:
        other = prove(self.repo.root, self.repo.h1, "intro n\n  exact Nat.add_zero n")
        self.repo.write(self.head + external(self.a, self.repo.h1))
        t = {t["hash"]: t for t in arginf.build_index(self.repo.root)["theorems"]}[self.repo.h1]
        by = {a["hash"]: a for a in t["attempts"]}
        self.assertIsNone(by[other]["external"])
        self.assertEqual(
            by[self.a]["external"],
            {
                "by": ["Y.-c. Lin"],
                "date": "2026-11",
                "license": "Apache-2.0",
                "copyright": "Copyright 2026 Y.-c. Lin",
                "references": ["https://arxiv.org/abs/2402.16334"],
                "changes": "Ported to Lean 4 and Mathlib; renamed lemmas.",
            },
        )
        self.assertEqual(t["status"], "proved")
        self.assertIn(self.a, t["proofs"])  # importable and continuable like any proof

    def test_date_is_optional(self) -> None:
        self.assertEqual(self.errors(self.head + external(self.a, self.repo.h1, date="")), [])

    def test_the_statement_must_be_marked_solved_elsewhere(self) -> None:
        text = ORIGIN + entry(self.repo.h1) + external(self.a, self.repo.h1)
        self.assertError(text, "not marked solved")
        self.assertError(external(self.a, self.repo.h1), "not marked solved")

    def test_the_attempt_must_exist_on_that_statement(self) -> None:
        self.assertError(self.head + external("f" * 20, self.repo.h1), "no attempt")
        self.assertError(self.head + external(self.a, self.repo.h2), "no attempt")
        self.assertError(self.head + external("draft_1", self.repo.h1), "not an attempt hash")
        self.assertError(self.head + external(self.a, '"nope"'), "statement")

    def test_the_license_must_allow_reuse(self) -> None:
        for lic in ('"CC-BY-SA-4.0"', '"GPL-3.0"', '"proprietary"', "3"):
            with self.subTest(lic=lic):
                bad = external(self.a, self.repo.h1, license=lic)
                self.assertError(self.head + bad, "does not allow importing")
        for lic in sorted(sources.IMPORTABLE_LICENSES):
            with self.subTest(good=lic):
                good = external(self.a, self.repo.h1, license=f'"{lic}"')
                self.assertEqual(self.errors(self.head + good), [])

    def test_fields_are_required_and_checked(self) -> None:
        h = self.repo.h1
        for key in ("statement", "by", "license", "copyright", "references", "changes"):
            with self.subTest(missing=key):
                self.assertError(self.head + external(self.a, h, **{key: ""}), f"'{key}'")
        self.assertError(self.head + external(self.a, h, who='"me"'), "unknown key 'who'")
        self.assertError(self.head + external(self.a, h, by="[]"), "by")
        self.assertError(self.head + external(self.a, h, by='["a", "a"]'), "by")
        self.assertError(self.head + external(self.a, h, date='"2026-13"'), "date")
        self.assertError(self.head + external(self.a, h, copyright='"a\\u202eb"'), "copyright")
        self.assertError(self.head + external(self.a, h, changes='"  "'), "changes")
        self.assertError(
            self.head + external(self.a, h, references='["https://example.org/p"]'),
            "stable link",
        )
        self.assertError(self.head + external(self.a, h) + "\n[other]\nx = 1\n", "unknown table")

    def test_check_all_requires_a_complete_external_proof(self) -> None:
        partial = prove(self.repo.root, self.repo.h1, "intro _n\n  simp\n  sorry")
        self.repo.write(self.head + external(partial, self.repo.h1))
        self.assertTrue(
            any("must be a complete proof" in e for e in arginf.check_all(self.repo.root))
        )
        self.repo.write(self.head + external(self.a, self.repo.h1))
        self.assertEqual(arginf.check_all(self.repo.root), [])

    def test_external_proofs_for_credit_and_badges(self) -> None:
        self.repo.write(self.head + external(self.a, self.repo.h1))
        size = arginf.attempt_info(layout.attempt_dir(self.repo.root, self.repo.h1, self.a))["size"]
        seen: list[tuple[str, str]] = []

        def added(h: str, a: str) -> str | None:
            seen.append((h, a))
            return "2026-11-30T10:00:00+01:00"

        got = ledger.external_proofs(self.repo.root, added)
        self.assertEqual(
            got, [ledger.ExternalProof(self.repo.h1, self.a, "2026-11-30T09:00:00Z", size)]
        )
        self.assertEqual(seen, [(self.repo.h1, self.a)])
        unknown = ledger.external_proofs(self.repo.root, lambda h, a: None)
        self.assertEqual(unknown[0].added, "")  # unknown: counts as before every proof
        self.repo.write("[statements]\nbad = 1\n")
        self.assertEqual(ledger.external_proofs(self.repo.root, added), [])

    def test_api_added_reads_the_oldest_commit_of_the_attempt_file(self) -> None:
        urls: list[str] = []
        pages = {
            1: [{"commit": {"committer": {"date": "2026-12-02T00:00:00Z"}}}] * 100,
            2: [{"commit": {"committer": {"date": "2026-12-01T00:00:00Z"}}}],
        }

        def get(url: str) -> object:
            urls.append(url)
            return pages[int(url.rsplit("page=", 1)[1])]

        added = ledger.api_added(get, "https://api.github.com/repos/o/r")
        self.assertEqual(added(self.repo.h1, self.a), "2026-12-01T00:00:00Z")
        self.assertIn(
            "path=" + layout.attempt_path(self.repo.h1, self.a).replace("/", "%2F"), urls[0]
        )
        self.assertIn("sha=main", urls[0])
        self.assertIsNone(ledger.api_added(lambda url: [], "b")(self.repo.h1, self.a))
        self.assertIsNone(ledger.api_added(lambda url: {"x": 1}, "b")(self.repo.h1, self.a))

        def fail(url: str) -> object:
            raise OSError("HTTP 502")

        self.assertIsNone(ledger.api_added(fail, "b")(self.repo.h1, self.a))

    def test_a_changed_sources_file_runs_the_full_lexical_check(self) -> None:
        self.assertIn(sources.SOURCES_FILE, incremental.LEXICAL_TRIGGERS)

    def test_branch_check_validates_externals(self) -> None:
        partial = prove(self.repo.root, self.repo.h1, "intro _n\n  simp\n  sorry")
        self.repo.write(self.head + external(partial, self.repo.h1))
        errs = arginf.branch_errors(self.repo.root, [sources.SOURCES_FILE], "infra/x")
        self.assertTrue(any("must be a complete proof" in e for e in errs))


class RepositoryTests(unittest.TestCase):
    """The checked-in sources.toml and NOTICE."""

    def test_checked_in_sources_are_valid(self) -> None:
        got, errors = sources.load(REPO)
        self.assertEqual(errors, [])
        for h, c in got.citations.items():
            with self.subTest(h=h):
                if c.origin is not None:
                    self.assertIn(c.origin.license, sources.IMPORTABLE_LICENSES)

    def test_checked_in_external_proofs_are_complete_and_credited(self) -> None:
        got, _ = sources.load(REPO)
        self.assertEqual(arginf.external_errors(REPO, got), [])
        notice = (REPO / "NOTICE").read_text(encoding="utf-8")
        for x in got.externals.values():
            with self.subTest(by=x.by):
                self.assertIn(x.copyright, notice)
        self.assertIn("externals", notice)

    def test_notice_names_every_origin_and_its_license(self) -> None:
        got, _ = sources.load(REPO)
        notice = (REPO / "NOTICE").read_text(encoding="utf-8")
        for o in got.origins.values():
            with self.subTest(origin=o.name):
                self.assertIn(o.name, notice)
                self.assertIn(o.url, notice)
                self.assertIn(o.license, notice)
        self.assertIn(sources.SOURCES_FILE, notice)


if __name__ == "__main__":
    unittest.main()


LEAN = "leanprover/lean4:v4.36.0-rc2"
MATHLIB = "07977d2921637684e9ecdf70fc1927570233637d"


class OriginVersionTests(unittest.TestCase):
    """An origin may record the Lean and Mathlib it builds on (imported proofs always do)."""

    def setUp(self) -> None:
        self.repo = Repo()
        self.addCleanup(self.repo.close)

    def load(self, extra: str) -> tuple[sources.Sources, list[str]]:
        self.repo.write(ORIGIN + extra + entry(self.repo.h1))
        return self.repo.load()

    def test_versions_parse_and_show_in_the_record(self) -> None:
        got, errors = self.load(f'lean = "{LEAN}"\nmathlib = "{MATHLIB}"\n')
        self.assertEqual(errors, [])
        o = got.origins["fc"]
        self.assertEqual((o.lean, o.mathlib), (LEAN, MATHLIB))
        rec = sources.record(got, self.repo.h1)
        assert rec is not None
        self.assertEqual(rec["origin"]["lean"], LEAN)
        self.assertEqual(rec["origin"]["mathlib"], MATHLIB)

    def test_versions_are_optional_but_come_together(self) -> None:
        got, errors = self.load("")
        self.assertEqual(errors, [])
        self.assertIsNone(got.origins["fc"].lean)
        for extra in (f'lean = "{LEAN}"\n', f'mathlib = "{MATHLIB}"\n'):
            with self.subTest(extra=extra):
                errors = self.load(extra)[1]
                self.assertTrue(any("lean and mathlib go together" in e for e in errors), errors)

    def test_versions_are_checked_strictly(self) -> None:
        for extra, key in (
            (f'lean = "nightly"\nmathlib = "{MATHLIB}"\n', "lean"),
            (f'lean = "{LEAN}"\nmathlib = "master"\n', "mathlib"),
        ):
            with self.subTest(key=key):
                errors = self.load(extra)[1]
                self.assertTrue(any(f"{key} must be" in e for e in errors), errors)


def revoked(a: str, h: str, **over: str) -> str:
    fields = {
        "statement": f'"{h}"',
        "reason": '"Copied from an earlier source."',
        "date": '"2026-12-11"',
    }
    fields.update(over)
    body = "".join(f"{k} = {v}\n" for k, v in fields.items() if v != "")
    return f'\n[revoked."{a}"]\n{body}'


class RevokedTests(unittest.TestCase):
    """A maintainer revokes a 💡 (copied work, spam) with a reason the site shows in its place."""

    def setUp(self) -> None:
        self.repo = Repo()
        self.addCleanup(self.repo.close)
        self.a = prove(self.repo.root, self.repo.h1)

    def errors(self, text: str) -> list[str]:
        self.repo.write(text)
        return self.repo.load()[1]

    def assertError(self, text: str, fragment: str) -> None:
        errors = self.errors(text)
        self.assertTrue(any(fragment in e for e in errors), f"{fragment!r} not in {errors}")

    def test_a_valid_entry_parses(self) -> None:
        self.repo.write(revoked(self.a, self.repo.h1))
        got, errors = self.repo.load()
        self.assertEqual(errors, [])
        r = got.revoked[self.a]
        self.assertIsInstance(r, sources.Revoked)
        self.assertEqual(
            (r.statement, r.reason, r.date),
            (self.repo.h1, "Copied from an earlier source.", "2026-12-11"),
        )
        self.assertEqual(
            r.record(), {"reason": "Copied from an earlier source.", "date": "2026-12-11"}
        )

    def test_the_index_marks_the_revoked_attempt_only(self) -> None:
        other = prove(self.repo.root, self.repo.h1, "intro n\n  exact Nat.add_zero n")
        self.repo.write(revoked(self.a, self.repo.h1))
        t = {t["hash"]: t for t in arginf.build_index(self.repo.root)["theorems"]}[self.repo.h1]
        by = {a["hash"]: a for a in t["attempts"]}
        self.assertIsNone(by[other]["revoked"])
        self.assertEqual(by[self.a]["revoked"]["reason"], "Copied from an earlier source.")
        self.assertIn(self.a, t["proofs"])  # still a proof: only the badge goes

    def test_bad_entries(self) -> None:
        h = self.repo.h1
        self.assertError(revoked("zz", h), "not an attempt hash")
        self.assertError(revoked(self.a, h, reason=""), "missing key 'reason'")
        self.assertError(revoked(self.a, h, reason='"   "'), "reason must not be empty")
        self.assertError(revoked(self.a, h, reason='"a\\u202eb"'), "reason must not contain")
        self.assertError(revoked(self.a, h, date='"2026-13-01"'), "date")
        self.assertError(revoked(self.a, h, date=""), "missing key 'date'")
        self.assertError(revoked(self.a, h, extra='"x"'), "unknown key 'extra'")
        self.assertError(revoked(self.a, "f" * 20), "no attempt")
        self.assertError("[revoked]\nx = 1\n", "not an attempt hash")

    def test_an_external_proof_is_never_revoked(self) -> None:
        text = ORIGIN + entry(self.repo.h1) + SOLVED_LINE + external(self.a, self.repo.h1)
        self.assertError(text + revoked(self.a, self.repo.h1), "external")
