"""Tests for budgets.toml: reviewed heartbeat budgets above the default cap, per statement."""

import tempfile
import unittest
from pathlib import Path

from tools import arginf, automerge, budgets, layout, safety

H = "0123456789abcdef0123"
DEFAULT = safety.OPTION_CAPS["maxHeartbeats"]


def entry(**kw: object) -> str:
    vals = {"statement": f'"{H}"', "max_heartbeats": 20_000_000, "reason": '"big decide"'}
    vals.update({k: v for k, v in kw.items()})
    return "[[budget]]\n" + "".join(f"{k} = {v}\n" for k, v in vals.items() if v is not None)


class ParseTests(unittest.TestCase):
    def test_valid(self) -> None:
        got, errors = budgets.parse(entry())
        self.assertEqual(errors, [])
        self.assertEqual(got, {H: 20_000_000})

    def test_empty_and_missing_file(self) -> None:
        self.assertEqual(budgets.parse(""), ({}, []))
        self.assertEqual(budgets.load(Path(tempfile.mkdtemp())), ({}, []))

    def test_refusals(self) -> None:
        bad = {
            "not toml": "[[budget",
            "unknown top key": "other = 1\n",
            "unknown key": entry(extra='"x"'),
            "bad hash": entry(statement='"xyz"'),
            "missing reason": entry(reason=None),
            "empty reason": entry(reason='""'),
            "multi-line reason": entry(reason='"a\\nb"'),
            "backtick reason": entry(reason='"`x`"'),
            "long reason": entry(reason='"' + "x" * 201 + '"'),
            "not above default": entry(max_heartbeats=DEFAULT),
            "above ceiling": entry(max_heartbeats=budgets.CEILING + 1),
            "not an int": entry(max_heartbeats='"20000000"'),
            "bool": entry(max_heartbeats="true"),
            "duplicate": entry() + entry(),
            "not a table list": "budget = 1\n",
        }
        for name, text in bad.items():
            with self.subTest(name=name):
                got, errors = budgets.parse(text)
                self.assertEqual(got, {})
                self.assertTrue(errors)

    def test_errors_never_echo_content(self) -> None:
        _, errors = budgets.parse(entry(reason='"`rm -rf`\\n"'))
        self.assertFalse(any("rm -rf" in e for e in errors))


class EnforcementTests(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp())
        (self.root / "Theorems").mkdir()
        self.h = arginf.new_theorem(self.root, "∀ n : Nat, n + 0 = n", imports=("Init",))
        self.other = arginf.new_theorem(self.root, "∀ n : Nat, 0 + n = n", imports=("Init",))

    def attempt(self, h: str, heartbeats: int) -> Path:
        a = arginf.start_attempt(self.root, h, None)
        f = self.root / layout.attempt_path(h, a)
        f.write_text(
            f.read_text()
            .replace("theorem proof", f"set_option maxHeartbeats {heartbeats} in\ntheorem proof")
            .replace("by\n  sorry", "fun n => rfl")
        )
        return self.root / layout.attempt_path(h, arginf.seal_attempt(f.parent), "")

    def write(self, text: str) -> None:
        (self.root / budgets.BUDGETS_FILE).write_text(text, encoding="utf-8")

    def test_default_cap_without_budget(self) -> None:
        errors = arginf.check_attempt(self.attempt(self.h, 10_000_000))
        self.assertTrue(any("maxHeartbeats" in e for e in errors), errors)

    def test_budget_raises_only_its_statement(self) -> None:
        self.write(entry(statement=f'"{self.h}"'))
        self.assertEqual(arginf.check_attempt(self.attempt(self.h, 20_000_000)), [])
        over = arginf.check_attempt(self.attempt(self.h, 20_000_001))
        self.assertTrue(any("maxHeartbeats" in e for e in over), over)
        other = arginf.check_attempt(self.attempt(self.other, 10_000_000))
        self.assertTrue(any("maxHeartbeats" in e for e in other), other)

    def test_invalid_file_grants_nothing_and_fails_check_all(self) -> None:
        self.write(entry(statement=f'"{self.h}"', reason='""'))
        errors = arginf.check_attempt(self.attempt(self.h, 10_000_000))
        self.assertTrue(any("maxHeartbeats" in e for e in errors), errors)
        self.assertTrue(any(budgets.BUDGETS_FILE in e for e in arginf.check_all(self.root)))

    def test_unknown_statement_fails_check_all(self) -> None:
        self.write(entry(statement='"ffffffffffffffffffff"'))
        self.assertTrue(any("ffffffffffffffffffff" in e for e in arginf.check_all(self.root)))

    def test_safety_cap_parameter(self) -> None:
        ns = "Theorems.«0123456789abcdef0123».Attempt_0123456789abcdef0123"
        text = (
            f"import Init\nnamespace {ns}\nset_option maxHeartbeats 10000000 in\n"
            f"theorem t : True := trivial\nend {ns}\n"
        )
        self.assertTrue(safety.attempt_errors("f", text))
        self.assertEqual(safety.attempt_errors("f", text, max_heartbeats=10_000_000), [])

    def test_automerge_uses_mains_budgets(self) -> None:
        folder = self.attempt(self.h, 20_000_000)
        a = folder.name
        path = layout.attempt_path(self.h, a)
        files = [
            {"filename": path, "status": "added"},
            {"filename": layout.attempt_path(self.h, a, "attempt.toml"), "status": "added"},
        ]
        text = (self.root / path).read_text(encoding="utf-8")

        def run(b: dict[str, int]) -> automerge.Decision:
            return automerge.decide(
                files, lambda _h: True, lambda _p: text, lambda: 0, lambda: 0, lambda: 0,
                len(files), lambda: 365.0, body="", budgets=b,
            )  # fmt: skip

        self.assertFalse(run({}).merge)
        self.assertTrue(run({self.h: 20_000_000}).merge, run({self.h: 20_000_000}).reason)
