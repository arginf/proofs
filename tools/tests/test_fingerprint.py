"""Same-term duplicates (design doc "proven equivalences", phase 1).

User stories:
- As a contributor, if I add a statement that Lean elaborates to the same term as one already in
  the catalog (another variable name, a notation for `Nat`, extra parentheses, an implicit binder),
  CI fails with a link to the original, so attempts and credit don't split across copies.
- As a contributor, a statement that only looks similar (`n = n + 0` for `n + 0 = n`,
  `a ≠ b` for `¬ a = b`) is not a duplicate: nothing is guessed.
- As the project, two queued PRs adding the same term can't both merge, and statements merged
  since the last recorded fingerprints are still compared.
- As a maintainer, after a toolchain bump the catalog's fingerprints are rebuilt by full-check,
  and a PR never silently skips the comparison while they are missing.
- As the project, nobody can block someone else's statement by crafting a collision: the
  fingerprint is SHA-256 over an injective serialization, never Lean's 64-bit `Expr.hash`.
"""

from __future__ import annotations

import hashlib
import io
import os
import shutil
import subprocess
import tempfile
import unittest
from collections.abc import Sequence
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any, ClassVar

from tools import arginf, fingerprint, incremental, layout


def h(i: int) -> str:
    return f"{i:020x}"


def frame(pairs: Sequence[tuple[str, bytes]]) -> bytes:
    return b"".join(f"{x} {len(body)}\n".encode() + body for x, body in pairs)


class Fake:
    """A fingerprinter and builder that record their calls."""

    def __init__(self, terms: dict[str, str], build_errors: list[str] | None = None) -> None:
        self.terms = terms
        self.build_errors = build_errors or []
        self.fingerprinted: list[list[str]] = []
        self.built: list[list[str]] = []

    def fingerprint(self, hashes: Sequence[str]) -> dict[str, str]:
        self.fingerprinted.append(list(hashes))
        return {x: self.terms[x] for x in hashes}

    def build(self, hashes: Sequence[str]) -> list[str]:
        self.built.append(list(hashes))
        return self.build_errors


T1, T2 = "1" * 20, "2" * 20


class TermHashTests(unittest.TestCase):
    def test_sha256_of_the_serialization_cut_to_twenty_digits(self) -> None:
        self.assertEqual(fingerprint.term_hash(b"S 0\n"), hashlib.sha256(b"S 0\n").hexdigest()[:20])
        self.assertEqual(fingerprint.TERM_LEN, 20)


class ParseOutputTests(unittest.TestCase):
    def test_reads_each_framed_serialization_in_order(self) -> None:
        data = frame([(h(1), b"A\nB\n"), (h(2), b"")])
        self.assertEqual(
            fingerprint.parse_output(data, [h(1), h(2)]),
            {h(1): fingerprint.term_hash(b"A\nB\n"), h(2): fingerprint.term_hash(b"")},
        )

    def test_length_prefix_counts_bytes_not_characters(self) -> None:
        body = "C _.1:ℕ []\n".encode()
        self.assertEqual(
            fingerprint.parse_output(frame([(h(1), body)]), [h(1)]),
            {h(1): fingerprint.term_hash(body)},
        )

    def test_rejects_anything_malformed(self) -> None:
        good = frame([(h(1), b"S 0\n")])
        bad = {
            "truncated body": good[:-1],
            "trailing bytes": good + b"x",
            "missing hash": b"",
            "unexpected hash": frame([(h(2), b"S 0\n")]),
            "repeated hash": frame([(h(1), b"S 0\n"), (h(1), b"S 0\n")]),
            "bad header": b"nonsense\n",
            "negative length": f"{h(1)} -1\n".encode(),
            "no newline": h(1).encode(),
        }
        for name, data in bad.items():
            with self.subTest(name), self.assertRaises(fingerprint.FingerprintError):
                fingerprint.parse_output(data, [h(1)])


class DuplicateErrorsTests(unittest.TestCase):
    def test_no_duplicates(self) -> None:
        self.assertEqual(fingerprint.duplicate_errors([h(1)], {h(1): T1, h(2): T2}), [])

    def test_a_new_statement_with_a_catalog_term_names_and_links_the_original(self) -> None:
        errors = fingerprint.duplicate_errors([h(3)], {h(1): T1, h(2): T2, h(3): T1})
        self.assertEqual(len(errors), 1)
        self.assertIn(h(3), errors[0])
        self.assertIn(f"https://arginf.com/theorems/{h(1)}", errors[0])

    def test_a_statement_is_never_its_own_duplicate(self) -> None:
        self.assertEqual(fingerprint.duplicate_errors([h(1)], {h(1): T1}), [])

    def test_two_new_statements_with_the_same_term_both_fail(self) -> None:
        errors = fingerprint.duplicate_errors([h(2), h(1)], {h(1): T1, h(2): T1})
        self.assertEqual(len(errors), 2)
        self.assertTrue(errors[0].startswith(f"statement {h(1)}"))

    def test_lists_every_match_in_hash_order(self) -> None:
        errors = fingerprint.duplicate_errors([h(9)], {h(5): T1, h(2): T1, h(9): T1})
        self.assertIn(f"{h(2)}, {h(5)}", errors[0])
        self.assertIn(f"https://arginf.com/theorems/{h(2)}", errors[0])

    def test_a_new_statement_without_a_fingerprint_is_an_error(self) -> None:
        errors = fingerprint.duplicate_errors([h(1)], {})
        self.assertEqual(len(errors), 1)
        self.assertIn("no fingerprint", errors[0])


class CheckTests(unittest.TestCase):
    def test_compares_new_statements_with_the_recorded_catalog(self) -> None:
        fake = Fake({h(3): T1})
        out = fingerprint.check(
            [h(3)], [h(1), h(2), h(3)], {h(1): T1, h(2): T2}, fake.fingerprint, fake.build
        )
        self.assertEqual(len(out.errors), 1)
        self.assertEqual(fake.fingerprinted, [[h(3)]])
        self.assertEqual(fake.built, [])
        self.assertEqual(out.computed, {h(3): T1})

    def test_catalog_statements_without_a_fingerprint_are_built_and_compared(self) -> None:
        # Merged after the last recorded cache: the race with a just-merged duplicate.
        fake = Fake({h(2): T1, h(3): T1})
        out = fingerprint.check(
            [h(3)], [h(1), h(2), h(3)], {h(1): T2}, fake.fingerprint, fake.build
        )
        self.assertEqual(fake.built, [[h(2)]])
        self.assertEqual(fake.fingerprinted, [[h(3), h(2)]])
        self.assertEqual(len(out.errors), 1)
        self.assertIn(h(2), out.errors[0])

    def test_recorded_fingerprints_of_new_statements_are_not_trusted(self) -> None:
        fake = Fake({h(2): T2})
        out = fingerprint.check(
            [h(2)], [h(1), h(2)], {h(1): T1, h(2): T1}, fake.fingerprint, fake.build
        )
        self.assertEqual(out.errors, [])

    def test_statements_no_longer_in_the_tree_are_ignored(self) -> None:
        fake = Fake({h(2): T1})
        out = fingerprint.check([h(2)], [h(2)], {h(1): T1}, fake.fingerprint, fake.build)
        self.assertEqual(out.errors, [])

    def test_too_many_missing_fingerprints_fails_instead_of_skipping(self) -> None:
        fake = Fake({})
        out = fingerprint.check(
            [h(9)], [h(i) for i in range(1, 10)], {}, fake.fingerprint, fake.build, max_missing=3
        )
        self.assertEqual(len(out.errors), 1)
        self.assertIn("8 statements", out.errors[0])
        self.assertIn("full-check", out.errors[0])
        self.assertEqual((fake.built, fake.fingerprinted), ([], []))

    def test_without_a_builder_missing_fingerprints_mean_unavailable(self) -> None:
        # The fast path (core Lean only) can't build Mathlib statements: fall back to full.
        fake = Fake({h(2): T2})
        out = fingerprint.check([h(2)], [h(1), h(2)], {}, fake.fingerprint, None)
        self.assertTrue(out.unavailable)
        self.assertEqual(out.errors, [])
        self.assertEqual(fake.fingerprinted, [])

    def test_build_failures_are_errors(self) -> None:
        fake = Fake({h(2): T2}, build_errors=["lake build failed"])
        out = fingerprint.check([h(2)], [h(1), h(2)], {}, fake.fingerprint, fake.build)
        self.assertEqual(out.errors, ["lake build failed"])
        self.assertEqual(fake.fingerprinted, [])

    def test_fingerprint_failures_are_errors(self) -> None:
        def broken(hashes: Sequence[str]) -> dict[str, str]:
            raise fingerprint.FingerprintError("lean exited with 1")

        out = fingerprint.check([h(2)], [h(2)], {}, broken, None)
        self.assertEqual(len(out.errors), 1)
        self.assertIn("lean exited with 1", out.errors[0])

    def test_nothing_new_does_no_work(self) -> None:
        fake = Fake({})
        out = fingerprint.check([], [h(1)], {}, fake.fingerprint, fake.build)
        self.assertEqual((out.errors, fake.built, fake.fingerprinted), ([], [], []))

    def test_bad_hashes_are_refused(self) -> None:
        fake = Fake({})
        out = fingerprint.check(["../x"], [], {}, fake.fingerprint, fake.build)
        self.assertEqual(len(out.errors), 1)
        self.assertEqual(fake.fingerprinted, [])


class NewStatementsTests(unittest.TestCase):
    def test_only_statements_whose_file_is_not_at_the_base(self) -> None:
        at_base = {layout.statement_path(h(1))}
        self.assertEqual(
            fingerprint.new_statements([h(2), h(1), h(2)], at_base.__contains__), [h(2)]
        )

    def test_ignores_anything_that_is_not_a_hash(self) -> None:
        self.assertEqual(fingerprint.new_statements(["x", ""], lambda p: False), [])


class Run:
    """A fake subprocess.run."""

    def __init__(self, stdout: bytes, returncode: int = 0, stderr: bytes = b"") -> None:
        self.stdout, self.returncode, self.stderr = stdout, returncode, stderr
        self.calls: list[tuple[list[str], dict[str, Any]]] = []

    def __call__(self, cmd: list[str], **kw: Any) -> subprocess.CompletedProcess[bytes]:
        self.calls.append((cmd, kw))
        return subprocess.CompletedProcess(cmd, self.returncode, self.stdout, self.stderr)


class LeanFingerprinterTests(unittest.TestCase):
    def test_runs_the_script_through_lake_after_a_full_build(self) -> None:
        root = Path(tempfile.mkdtemp())
        run = Run(frame([(h(1), b"S 0\n")]))
        out = fingerprint.lean_fingerprinter(root, run=run)([h(1)])
        self.assertEqual(out, {h(1): fingerprint.term_hash(b"S 0\n")})
        cmd, kw = run.calls[0]
        self.assertEqual(cmd, ["lake", "env", "lean", "--run", fingerprint.LEAN_SCRIPT, h(1)])
        self.assertEqual(kw["cwd"], root)

    def test_fast_path_uses_its_own_outputs_without_lake(self) -> None:
        root = Path(tempfile.mkdtemp())
        run = Run(frame([(h(1), b"S 0\n")]))
        fingerprint.lean_fingerprinter(root, lean_path=root / ".lake" / "fast", run=run)([h(1)])
        cmd, kw = run.calls[0]
        self.assertEqual(cmd[:2], ["lean", "--run"])
        self.assertEqual(kw["env"]["LEAN_PATH"], str(root / ".lake" / "fast"))

    def test_large_requests_are_split_into_batches(self) -> None:
        root = Path(tempfile.mkdtemp())
        hashes = [h(i) for i in range(fingerprint.BATCH + 1)]
        outputs = iter(
            [
                frame([(x, b"") for x in hashes[: fingerprint.BATCH]]),
                frame([(hashes[-1], b"")]),
            ]
        )

        def run(cmd: list[str], **kw: Any) -> subprocess.CompletedProcess[bytes]:
            return subprocess.CompletedProcess(cmd, 0, next(outputs), b"")

        self.assertEqual(len(fingerprint.lean_fingerprinter(root, run=run)(hashes)), len(hashes))

    def test_a_failed_run_raises_with_its_output(self) -> None:
        root = Path(tempfile.mkdtemp())
        run = Run(b"", returncode=1, stderr=b"Theorems...: statement not found")
        with self.assertRaises(fingerprint.FingerprintError) as ctx:
            fingerprint.lean_fingerprinter(root, run=run)([h(1)])
        self.assertIn("statement not found", str(ctx.exception))


class LocalDuplicatesTests(unittest.TestCase):
    """`presubmit`'s preview: the new statement against the statements in the checkout."""

    def _root(self, n: int) -> tuple[Path, list[str]]:
        root = Path(tempfile.mkdtemp())
        (root / "Theorems").mkdir()
        return root, [arginf.new_theorem(root, f"{i} = {i}", imports=("Init",)) for i in range(n)]

    def test_fast_path_alone_in_the_checkout_is_compared(self) -> None:
        root, (x,) = self._root(1)
        run = Run(frame([(x, b"S 0\n")]))
        self.assertEqual(fingerprint.local_duplicates(root, x, fast=True, run=run), ([], None))
        self.assertEqual(run.calls[0][1]["env"]["LEAN_PATH"], str(root / ".lake" / "fast"))

    def test_fast_path_with_other_statements_is_skipped_with_a_note(self) -> None:
        root, (x, _) = self._root(2)
        run = Run(b"")
        errors, note = fingerprint.local_duplicates(root, x, fast=True, run=run)
        self.assertEqual(errors, [])
        self.assertIn("CI runs it", note or "")
        self.assertEqual(run.calls, [])

    def test_full_path_compares_every_statement_in_the_checkout(self) -> None:
        root, (x, y) = self._root(2)
        outputs = iter([b"", frame([(x, b"same"), (y, b"same")])])

        def run(cmd: list[str], **kw: Any) -> subprocess.CompletedProcess[bytes]:
            return subprocess.CompletedProcess(cmd, 0, next(outputs), b"")

        errors, note = fingerprint.local_duplicates(root, x, fast=False, run=run)
        self.assertEqual(note, None)
        self.assertEqual(len(errors), 1)
        self.assertIn(y, errors[0])


class CacheTermsTests(unittest.TestCase):
    def test_terms_round_trip_per_environment(self) -> None:
        d = Path(tempfile.mkdtemp())
        cache = incremental.AuditCache()
        cache.add_term(h(1), T1, "env1")
        cache.add_term(h(2), T2, "env2")
        cache.save(d / "c.json")
        loaded = incremental.AuditCache.load(d / "c.json")
        self.assertEqual(loaded.terms("env1"), {h(1): T1})
        self.assertEqual(loaded.terms("env2"), {h(2): T2})
        self.assertEqual(loaded.terms("other"), {})

    def test_terms_survive_sharded_save_and_merge(self) -> None:
        d = Path(tempfile.mkdtemp())
        cache = incremental.AuditCache()
        cache.add_term("ab" + "0" * 18, T1, "e")
        cache.add_term("cd" + "0" * 18, T2, "e")
        cache.save(d)
        self.assertEqual(sorted(p.name for p in d.glob("*.json")), ["ab.json", "cd.json"])
        self.assertEqual(len(incremental.AuditCache.load(d).terms("e")), 2)

    def test_old_cache_files_without_terms_still_load(self) -> None:
        d = Path(tempfile.mkdtemp())
        (d / "c.json").write_text('{"version": 1, "audited": {"e": []}, "built": {"e": []}}')
        self.assertEqual(incremental.AuditCache.load(d / "c.json").terms("e"), {})

    def test_malformed_terms_count_as_an_empty_cache(self) -> None:
        d = Path(tempfile.mkdtemp())
        for terms in ('{"e": {"x": "y"}}', f'{{"e": {{"{h(1)}": "short"}}}}', '{"e": []}', "[]"):
            with self.subTest(terms):
                audited = f'{{"e": ["{h(9)}"]}}'
                (d / "c.json").write_text(
                    f'{{"version": 1, "audited": {audited}, "built": {{}}, "terms": {terms}}}'
                )
                loaded = incremental.AuditCache.load(d / "c.json")
                self.assertEqual((loaded.terms("e"), loaded.done(h(9), "e")), ({}, False))

    def test_conflicting_terms_are_dropped_so_they_are_recomputed(self) -> None:
        a, b = incremental.AuditCache(), incremental.AuditCache()
        a.add_term(h(1), T1, "e")
        b.add_term(h(1), T2, "e")
        b.add_term(h(2), T2, "e")
        a.merge(b)
        self.assertEqual(a.terms("e"), {h(2): T2})

    def test_prune_keeps_only_the_current_environment(self) -> None:
        cache = incremental.AuditCache()
        cache.add_term(h(1), T1, "old")
        cache.add_term(h(2), T2, "new")
        cache.prune("new")
        self.assertEqual((cache.terms("old"), cache.terms("new")), ({}, {h(2): T2}))
        self.assertEqual(cache.size(), 1)

    def test_statements_without_a_fingerprint_are_pending_for_full_check(self) -> None:
        root = Path(tempfile.mkdtemp())
        (root / "Theorems").mkdir()
        (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0-rc2\n")
        x = arginf.new_theorem(root, "1 = 1", imports=("Init",))
        env = incremental.env_key(root)
        cache = incremental.AuditCache()
        cache.add_built(x, env)
        self.assertEqual(incremental.pending(root, cache, env), [x])
        cache.add_term(x, T1, env)
        self.assertEqual(incremental.pending(root, cache, env), [])


class CliTests(unittest.TestCase):
    def _main(self, *args: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            code = fingerprint.main(list(args))
        return code, out.getvalue(), err.getvalue()

    def test_refuses_bad_hashes(self) -> None:
        for cmd in ("check", "record", "canary"):
            with self.subTest(cmd):
                code, _, err = self._main(cmd, "--cache", "/dev/null", "not-a-hash")
                self.assertEqual(code, 2)
                self.assertIn("not a statement hash", err)

    def test_nothing_to_check(self) -> None:
        code, out, _ = self._main("check", "--cache", "/dev/null")
        self.assertEqual(code, 0)
        self.assertIn("no new statements", out)


LEAN = shutil.which("lean")


@unittest.skipUnless(LEAN, "needs the pinned Lean toolchain on PATH")
class LeanScriptTests(unittest.TestCase):
    """tools/lean/Fingerprint.lean on core-only statements (no Mathlib needed)."""

    VARIANTS: ClassVar[dict[str, str]] = {
        "base": "∀ n : Nat, n + 0 = n",
        "renamed": "∀ m : Nat, m + 0 = m",
        "parens": "∀ (k : Nat), (k + 0) = k",
        "implicit": "∀ {n : Nat}, n + 0 = n",
        "swapped": "∀ n : Nat, n = n + 0",
        "ne": "∀ a b : Nat, a ≠ b → b ≠ a",
        "not_eq": "∀ x y : Nat, ¬ x = y → ¬ y = x",
        "match": "∀ p : Nat × Nat, (match p with | (a, b) => a + b) = p.1 + p.2",
        "match_renamed": "∀ q : Nat × Nat, (match q with | (c, d) => c + d) = q.1 + q.2",
        "universe": "∀ (α : Type) (x : α), x = x",
        "universe_renamed": "∀ (β : Type) (y : β), y = y",
    }

    root: ClassVar[Path]
    hashes: ClassVar[dict[str, str]]
    terms: ClassVar[dict[str, str]]
    batch: ClassVar[dict[str, str]]
    notation_text: ClassVar[str]

    @classmethod
    def setUpClass(cls) -> None:
        cls.root = Path(tempfile.mkdtemp())
        (cls.root / "Theorems").mkdir()
        (cls.root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0-rc2\n")
        cls.hashes = {
            name: arginf.new_theorem(cls.root, prop, imports=("Init",))
            for name, prop in cls.VARIANTS.items()
        }
        # A notation local to one file still elaborates to the same constant.
        h_nat = arginf.new_theorem(cls.root, "∀ j : Nat, j + 0 = j", imports=("Init",))
        path = cls.root / layout.statement_path(h_nat)
        text = path.read_text(encoding="utf-8")
        cls.notation_text = text.replace("∀ j : Nat", "∀ j : ℕ").replace(
            "def statement", 'local notation "ℕ" => Nat\n\ndef statement'
        )
        path.write_text(cls.notation_text, encoding="utf-8")
        cls.hashes["notation"] = h_nat
        out = cls.root / ".lake" / "fast"
        env = {**os.environ, "LEAN_PATH": str(out)}
        for x in cls.hashes.values():
            src = cls.root / layout.statement_path(x)
            olean = out / Path(layout.statement_path(x)).with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(
                ["lean", "-R", str(cls.root), "-o", str(olean), str(src)],
                cwd=cls.root, env=env, check=True, capture_output=True,
            )  # fmt: skip
        script = cls.root / fingerprint.LEAN_SCRIPT
        script.parent.mkdir(parents=True)
        shutil.copy(Path(fingerprint.__file__).parent / "lean" / "Fingerprint.lean", script)
        run = fingerprint.lean_fingerprinter(cls.root, lean_path=out)
        cls.terms = {name: run([x])[x] for name, x in cls.hashes.items()}
        cls.batch = run(sorted(cls.hashes.values()))

    def same(self, a: str, b: str) -> bool:
        return self.terms[a] == self.terms[b]

    def test_renaming_parentheses_implicit_binders_and_notation_are_the_same_term(self) -> None:
        for other in ("renamed", "parens", "implicit", "notation"):
            with self.subTest(other):
                self.assertTrue(self.same("base", other))

    def test_auxiliary_match_definitions_compare_by_content(self) -> None:
        self.assertTrue(self.same("match", "match_renamed"))

    def test_universe_and_type_variable_names_do_not_matter(self) -> None:
        self.assertTrue(self.same("universe", "universe_renamed"))

    def test_different_terms_differ(self) -> None:
        self.assertFalse(self.same("base", "swapped"))
        self.assertFalse(self.same("ne", "not_eq"))  # `Ne` is not unfolded
        self.assertFalse(self.same("base", "match"))

    def test_one_run_for_many_statements_gives_the_same_answers(self) -> None:
        self.assertEqual(self.batch, {x: self.terms[n] for n, x in self.hashes.items()})

    def test_rejects_a_bad_hash_and_a_missing_statement(self) -> None:
        run = fingerprint.lean_fingerprinter(self.root, lean_path=self.root / ".lake" / "fast")
        for bad in ("zz", "0" * 20):
            with self.subTest(bad), self.assertRaises(fingerprint.FingerprintError):
                run([bad])


if __name__ == "__main__":
    unittest.main()
