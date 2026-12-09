"""Where seeded statements come from: sources.toml (maintainer-only), its checks and the index."""

import tempfile
import unittest
from pathlib import Path

from tools import arginf, layout, publish, sources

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
             "line", "permalink"},
        )  # fmt: skip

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


class RepositoryTests(unittest.TestCase):
    """The checked-in sources.toml and NOTICE."""

    def test_checked_in_sources_are_valid(self) -> None:
        got, errors = sources.load(REPO)
        self.assertEqual(errors, [])
        for h, c in got.citations.items():
            with self.subTest(h=h):
                if c.origin is not None:
                    self.assertIn(c.origin.license, sources.IMPORTABLE_LICENSES)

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
