"""Triviality probe: a statement one cheap tactic proves fails, unless a maintainer allows it."""

import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from tools import arginf, layout, probe

H = "0123456789abcdef0123"
G = "fedcba98765432100123"


def fake_lean(
    closes: dict[str, str], suggestion: str | None = None, sentinel: bool = True
) -> probe.Runner:
    """A stand-in for `lean`: every example errors except (goal, tactic) pairs in `closes`
    (goal matched as a substring of the example's target). exact? prints a Try this."""

    def run(path: Path, lean_path: Path | None) -> str:
        lines = path.read_text(encoding="utf-8").splitlines()
        out: list[str] = []
        i = 0
        while i < len(lines):
            m = re.match(r"example : (.*) := by$", lines[i])
            if not m:
                i += 1
                continue
            target = m.group(1)
            j = i + 1
            while j < len(lines) and lines[j].startswith("  "):
                j += 1
            tactic = lines[j - 1].strip()
            line_no = i + 1
            ok = any(g in target and closes[g] == tactic for g in closes)
            if target == probe.CANARY_FALSE and not sentinel:
                ok = True
            if ok and tactic == "exact?" and suggestion:
                out.append(f"{path}:{j}:2: info: Try this: exact {suggestion}")
            if not ok:
                out.append(f"{path}:{line_no}:0: error: unsolved goals\n⊢ {target}")
            i = j
        return "\n".join(out) + "\n"

    return run


class ProbeFileTests(unittest.TestCase):
    def test_one_example_per_goal_and_tactic_then_the_sentinel(self) -> None:
        pf = probe.probe_file([probe.statement_goal(H)], ["Init", "Foo"], ("decide", "simp"))
        self.assertTrue(pf.text.startswith("import Init\nimport Foo\n"))
        self.assertIn(f"  unfold Theorems.«{H}».statement\n  decide\n", pf.text)
        self.assertEqual([r[1] for r in pf.ranges], ["decide", "simp", "decide"])
        self.assertEqual(pf.ranges[-1][0], probe.SENTINEL)
        self.assertIn(f"set_option maxHeartbeats {probe.HEARTBEATS} in", pf.text)


class LineRangeTests(unittest.TestCase):
    """Lean reports by line: each range must cover its own example, even after a multi-line
    definition (the equivalence canary defines two Props)."""

    def test_ranges_point_at_their_examples_after_multi_line_definitions(self) -> None:
        goals = [
            probe.Goal(
                "a", "A ↔ B", unfold="A B", define="def A : Prop := True\ndef B : Prop := 1 = 1"
            ),
            probe.Goal("c", "True"),
        ]
        pf = probe.probe_file(goals, ["Init", "Aesop"], ("simp", "rfl"))
        lines = pf.text.split("\n")
        for name, tactic, first, last in pf.ranges:
            block = lines[first - 1 : last]
            if name == probe.SENTINEL:
                self.assertEqual(block, [f"example : {probe.CANARY_FALSE} := by", "  decide"])
            else:
                self.assertEqual(block[0], f"set_option maxHeartbeats {probe.HEARTBEATS} in")
                self.assertEqual(block[-1], f"  {tactic}")


class ParseTests(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp())

    def tearDown(self) -> None:
        shutil.rmtree(self.root)

    def run_probe(self, closes: dict[str, str], **kw: object) -> dict[str, probe.Finding]:
        goals = [probe.statement_goal(H), probe.statement_goal(G)]
        return probe.probe(self.root, goals, ["Init"], True, None, fake_lean(closes, **kw))  # type: ignore[arg-type]

    def test_a_goal_no_tactic_closes_is_not_trivial(self) -> None:
        self.assertEqual(self.run_probe({}), {})

    def test_the_first_tactic_that_closes_is_reported(self) -> None:
        found = self.run_probe({H: "simp"})
        self.assertEqual(found, {H: probe.Finding(H, "simp")})

    def test_exact_reports_the_library_lemma(self) -> None:
        found = self.run_probe({G: "exact?"}, suggestion="Nat.add_zero")
        self.assertEqual(found[G], probe.Finding(G, "exact?", "Nat.add_zero"))

    def test_without_the_sentinel_error_nothing_is_judged(self) -> None:
        # A broken import prints one header error and no per-example errors.
        def broken(path: Path, lean_path: Path | None) -> str:
            return f"{path}:1:0: error: unknown module prefix 'Theorems'\n"

        with self.assertRaises(probe.ProbeError):
            probe.probe(self.root, [probe.statement_goal(H)], ["Init"], False, None, broken)
        with self.assertRaises(probe.ProbeError):
            self.run_probe({H: "simp"}, sentinel=False)

    def test_the_probe_file_is_removed(self) -> None:
        self.run_probe({})
        self.assertEqual(list(self.root.iterdir()), [])


class CheckTests(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp())

    def tearDown(self) -> None:
        shutil.rmtree(self.root)

    def test_findings_name_the_statement_and_tactic(self) -> None:
        found, notes = probe.check(self.root, [H, G], False, None, fake_lean({H: "decide"}), set())
        self.assertEqual(notes, [])
        (msg,) = found
        self.assertIn(H, msg)
        self.assertIn("`decide`", msg)

    def test_allowed_statements_are_not_probed(self) -> None:
        found, notes = probe.check(self.root, [H], False, None, fake_lean({H: "decide"}), {H})
        self.assertEqual(found, [])
        self.assertIn(probe.ALLOW_KEY, notes[0])

    def test_a_probe_that_cannot_run_passes_with_a_note(self) -> None:
        def boom(path: Path, lean_path: Path | None) -> str:
            raise subprocess.TimeoutExpired("lean", 1)

        found, notes = probe.check(self.root, [H], False, None, boom, set())
        self.assertEqual(found, [])
        self.assertIn("not judged", notes[0])

    def test_canary_goes_through_a_definition_and_unfold(self) -> None:
        seen: list[str] = []

        def spy(path: Path, lean_path: Path | None) -> str:
            seen.append(path.read_text(encoding="utf-8"))
            out: str = fake_lean({})(path, lean_path)
            return out

        probe.canary_errors(False, None, spy, self.root)
        self.assertIn(f"def probeCanaryStatement : Prop := {probe.CANARY_TRIVIAL}", seen[0])
        self.assertIn("  unfold probeCanaryStatement\n", seen[0])

    def test_canary(self) -> None:
        good = fake_lean({"probeCanaryStatement": "simp"})
        self.assertEqual(probe.canary_errors(False, None, good, self.root), [])
        self.assertEqual(len(probe.canary_errors(False, None, fake_lean({}), self.root)), 1)
        liar = fake_lean({"probeCanaryStatement": "simp", "Nat) + 2 = 5": "rfl"})
        self.assertTrue(
            any("false goal" in e for e in probe.canary_errors(False, None, liar, self.root))
        )


class AllowedTests(unittest.TestCase):
    def test_read_from_the_base_commit_never_the_pr(self) -> None:
        repo = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, repo)

        def git(*args: str) -> str:
            return subprocess.run(
                ["git", "-C", str(repo), *args], check=True, capture_output=True, text=True
            ).stdout.strip()

        git("init", "-q", "-b", "main")
        git("config", "user.name", "M")
        git("config", "user.email", "m@example.com")
        (repo / "curation.toml").write_text(f'trivial_ok = ["{H}", "nothex", 3]\n')
        git("add", "curation.toml")
        git("commit", "-q", "-m", "base")
        base = git("rev-parse", "HEAD")
        (repo / "curation.toml").write_text(f'trivial_ok = ["{H}", "{G}"]\n')
        self.assertEqual(probe.allowed(repo, base), {H})
        self.assertEqual(probe.allowed(repo, None), {H, G})
        self.assertEqual(probe.allowed(repo, "0" * 40), set())


class MainTests(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp())
        (self.root / "Theorems").mkdir()
        self.h = arginf.new_theorem(self.root, "1 = 1", imports=("Init",))

    def tearDown(self) -> None:
        shutil.rmtree(self.root)

    def test_fails_on_a_trivial_statement(self) -> None:
        run = fake_lean({self.h: "rfl"})
        self.assertEqual(probe.main(["check", self.h], run=run, root=self.root), 1)

    def test_report_only_never_fails(self) -> None:
        run = fake_lean({self.h: "rfl"})
        self.assertEqual(probe.main(["check", "--report-only", self.h], run=run, root=self.root), 0)

    def test_passes_when_nothing_closes_it(self) -> None:
        self.assertEqual(probe.main(["check", self.h], run=fake_lean({}), root=self.root), 0)

    def test_refuses_non_hashes(self) -> None:
        self.assertEqual(probe.main(["check", "../x"], run=fake_lean({}), root=self.root), 2)

    def test_mathlib_tactics_only_when_the_statement_imports_mathlib(self) -> None:
        seen: list[str] = []

        def spy(path: Path, lean_path: Path | None) -> str:
            seen.append(path.read_text(encoding="utf-8"))
            out: str = fake_lean({})(path, lean_path)
            return out

        probe.main(["check", self.h], run=spy, root=self.root)
        self.assertNotIn("aesop", seen[-1])
        m = arginf.new_theorem(self.root, "2 = 2", imports=("Mathlib",))
        probe.main(["check", m], run=spy, root=self.root)
        self.assertIn("aesop", seen[-1])
        self.assertIn("import Mathlib.Tactic.NormNum", seen[-1])


class CurationTests(unittest.TestCase):
    def test_trivial_ok_may_name_statements_not_merged_yet(self) -> None:
        root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, root)
        (root / "Theorems").mkdir()
        (root / "curation.toml").write_text(f'trivial_ok = ["{H}"]\nfeatured = ["{G}"]\n')
        cur, errors = arginf.load_curation(root)
        self.assertEqual(cur["trivial_ok"], [H])
        self.assertEqual(len(errors), 1)
        self.assertIn("featured", errors[0])
        self.assertFalse(layout.statement_dir(root, H).is_dir())
