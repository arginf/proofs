from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from tools import repairs

COMMIT = "54c3e27589c55fa18f8679ef01b1e30feb2a9915"
MODULE = "Gerstenhaber.DP2.LinearRow.ProjectiveSyzygy"
FIND = "map_add' v w := by ext <;> simp [add_assoc,add_left_comm,add_comm]"
REPLACE = "map_add' v w := by ext <;> simp [add_add_add_comm]"


def patch_toml(**over: str) -> str:
    fields = {
        "origin": "lin-gerstenhaber",
        "commit": COMMIT,
        "module": MODULE,
        "find": FIND,
        "replace": REPLACE,
        "reason": "simp with add_comm and add_left_comm times out on newer Mathlib",
    }
    fields.update(over)
    body = "".join(f"{k} = {repairs._toml(v)}\n" for k, v in fields.items())
    return "[[patch]]\n" + body


class ParseTests(unittest.TestCase):
    def test_empty_file_has_no_patches_or_tactics(self) -> None:
        r, errors = repairs.parse("")
        self.assertEqual(errors, [])
        assert r is not None
        self.assertEqual(r.patches, ())
        self.assertEqual(r.tactics, ())

    def test_a_patch_and_tactics_parse(self) -> None:
        text = 'tactics = ["simp [add_add_add_comm]", "abel"]\n\n' + patch_toml()
        r, errors = repairs.parse(text)
        self.assertEqual(errors, [])
        assert r is not None
        self.assertEqual(r.tactics, ("simp [add_add_add_comm]", "abel"))
        (p,) = r.patches
        self.assertEqual((p.origin, p.commit, p.module, p.find, p.replace),
                         ("lin-gerstenhaber", COMMIT, MODULE, FIND, REPLACE))  # fmt: skip

    def test_bad_toml_is_one_error(self) -> None:
        r, errors = repairs.parse("[[patch]\n")
        self.assertIsNone(r)
        self.assertEqual(len(errors), 1)

    def test_unknown_keys_are_refused(self) -> None:
        for text in ("colour = 1\n", patch_toml() + 'extra = "x"\n'):
            r, errors = repairs.parse(text)
            self.assertIsNone(r, text)
            self.assertTrue(any("unknown key" in e for e in errors), errors)

    def test_each_patch_field_is_checked(self) -> None:
        bad = {
            "origin": "Not A Key",
            "commit": "abc",
            "module": "not a module",
            "find": "",
            "replace": "x" * (repairs.MAX_TEXT + 1),
            "reason": "two\nlines",
        }
        for key, value in bad.items():
            r, errors = repairs.parse(patch_toml(**{key: value}))
            self.assertIsNone(r, key)
            self.assertTrue(any(key in e for e in errors), (key, errors))

    def test_a_missing_field_is_refused(self) -> None:
        text = "\n".join(ln for ln in patch_toml().splitlines() if not ln.startswith("reason"))
        r, errors = repairs.parse(text)
        self.assertIsNone(r)
        self.assertTrue(any("reason" in e for e in errors), errors)

    def test_a_replacement_cannot_give_up_or_escape_the_allowlist(self) -> None:
        bad = ("by sorry", "by admit", "by native_decide", "axiom bad : False", 'by exact "x"',
               "#eval 1", "set_option maxHeartbeats 0 in by simp")  # fmt: skip
        for replace in bad:
            r, errors = repairs.parse(patch_toml(replace=replace))
            self.assertIsNone(r, replace)
            self.assertTrue(errors, replace)

    def test_a_patch_must_change_something(self) -> None:
        r, errors = repairs.parse(patch_toml(replace=FIND))
        self.assertIsNone(r)
        self.assertTrue(any("changes nothing" in e for e in errors), errors)

    def test_duplicate_patches_are_refused(self) -> None:
        r, errors = repairs.parse(patch_toml() + "\n" + patch_toml())
        self.assertIsNone(r)
        self.assertTrue(any("duplicate" in e for e in errors), errors)

    def test_tactics_are_single_lines_on_the_allowlist(self) -> None:
        for tactics in ('["simp\\nexact h"]', '["sorry"]', '["admit"]', '["native_decide"]',
                        '[""]', '["abel", "abel"]', '[1]', '"abel"',
                        '["exact (by decide : True)", "#print x"]'):  # fmt: skip
            r, errors = repairs.parse(f"tactics = {tactics}\n")
            self.assertIsNone(r, tactics)
            self.assertTrue(errors, tactics)

    def test_load_reads_the_repository_file_and_tolerates_its_absence(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            r, errors = repairs.load(Path(d))
            self.assertEqual(errors, [])
            assert r is not None
            self.assertEqual(r.patches, ())
            (Path(d) / repairs.REPAIRS_FILE).write_text(patch_toml(), encoding="utf-8")
            r, errors = repairs.load(Path(d))
            assert r is not None
            self.assertEqual(len(r.patches), 1)

    def test_the_repository_file_is_valid(self) -> None:
        r, errors = repairs.load(Path(__file__).resolve().parents[2])
        self.assertEqual(errors, [])
        assert r is not None


class CheckAllTests(unittest.TestCase):
    def test_check_all_reports_an_invalid_repairs_file(self) -> None:
        from tools import arginf

        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "Theorems").mkdir()
            self.assertEqual(arginf.check_all(root), [])
            (root / repairs.REPAIRS_FILE).write_text('tactics = ["sorry"]\n', encoding="utf-8")
            self.assertTrue(any("sorry" in e for e in arginf.check_all(root)))


UPSTREAM = f"""import Mathlib.Algebra.Module.Projective

def f := 1

  {FIND}
"""


class ApplyTests(unittest.TestCase):
    def patches(self, text: str) -> tuple[repairs.Patch, ...]:
        r, errors = repairs.parse(text)
        self.assertEqual(errors, [])
        assert r is not None
        return r.patches

    def test_a_matching_patch_replaces_its_one_occurrence(self) -> None:
        out = repairs.apply(self.patches(patch_toml()), "lin-gerstenhaber", COMMIT,
                            {MODULE: UPSTREAM, "Other": "def g := 2\n"})  # fmt: skip
        self.assertIn(REPLACE, out.texts[MODULE])
        self.assertNotIn(FIND, out.texts[MODULE])
        self.assertEqual(out.texts["Other"], "def g := 2\n")
        self.assertEqual(out.applied, {MODULE: ("simp with add_comm and add_left_comm times "
                                                "out on newer Mathlib",)})  # fmt: skip
        self.assertEqual(out.issues, ())

    def test_patches_for_another_origin_or_commit_are_ignored(self) -> None:
        ps = self.patches(patch_toml())
        for origin, commit in (("other", COMMIT), ("lin-gerstenhaber", "f" * 40)):
            out = repairs.apply(ps, origin, commit, {MODULE: UPSTREAM})
            self.assertEqual(out.texts[MODULE], UPSTREAM)
            self.assertEqual(out.applied, {})
            self.assertEqual(out.issues, ())

    def test_a_stale_or_ambiguous_patch_is_an_issue_not_a_guess(self) -> None:
        ps = self.patches(patch_toml())
        for text, count in ((UPSTREAM.replace(FIND, "rfl"), 0), (UPSTREAM + FIND + "\n", 2)):
            out = repairs.apply(ps, "lin-gerstenhaber", COMMIT, {MODULE: text})
            self.assertEqual(out.texts[MODULE], text)
            self.assertEqual(out.applied, {})
            (issue,) = out.issues
            self.assertIn(MODULE, issue)
            self.assertIn(f"{count} times", issue)

    def test_a_patch_for_a_module_not_in_the_import_is_an_issue(self) -> None:
        out = repairs.apply(self.patches(patch_toml()), "lin-gerstenhaber", COMMIT, {})
        (issue,) = out.issues
        self.assertIn("not in this import", issue)

    def test_patches_on_one_module_apply_in_file_order(self) -> None:
        second = patch_toml(find=REPLACE, replace="map_add' v w := by ext <;> abel",
                            reason="second")  # fmt: skip
        out = repairs.apply(self.patches(patch_toml() + "\n" + second), "lin-gerstenhaber",
                            COMMIT, {MODULE: UPSTREAM})  # fmt: skip
        self.assertIn("map_add' v w := by ext <;> abel", out.texts[MODULE])
        self.assertEqual(len(out.applied[MODULE]), 2)


if __name__ == "__main__":
    unittest.main()
