"""Reuse check: a proof may not prove again what the catalog has already proved.

User stories (integrity plan §6, "required in CI", Adam 2026-12-10):
- As the catalog, an attempt that proves a proved catalog statement again (as its own lemma, or
  as a closed `have` inside a proof) fails, and the message names the statement, the module to
  import and the proof to use instead.
- Reusing is fine: a claim whose proof uses that statement's proof passes.
- A claim that matches an unproved catalog statement is new work: it never fails, and the
  author is told they can submit it there as a proof too.
- A claim equal to the attempt's own statement is the proof itself, never a finding.
- Claims are matched exactly, by the same elaborated-term fingerprint as duplicate statements
  (tools/fingerprint.py), or by naming `Theorems.«x».statement` itself.
- Lean's output is parsed strictly: anything unexpected is an error, never a silent pass.
- `arginf.py refactor` shows the same findings as suggestions, with the import to add.
"""

import contextlib
import io
import shutil
import subprocess
import tempfile
import unittest
from collections.abc import Callable
from pathlib import Path
from typing import ClassVar

from tools import arginf, fingerprint, incremental, layout, reuse

H = "1" * 20  # the attempt's own statement
X = "2" * 20  # a proved catalog statement
Y = "3" * 20  # an unproved catalog statement
A = "a" * 20  # the attempt under review
P = "b" * 20  # X's proof


def record(spec: str, decl: str, body: bytes, uses: str = "-", ref: str = "-") -> bytes:
    name = decl.encode()
    return f"{spec} {uses} {ref} {len(name)} {len(body)}\n".encode() + name + body


def claim(
    decl: str, term: str = "", uses: frozenset[str] = frozenset(), ref: str | None = None
) -> reuse.Claim:
    return reuse.Claim(H, A, decl, uses, term, ref)


class ParseTests(unittest.TestCase):
    def test_records_become_claims_with_the_fingerprint_of_their_term(self) -> None:
        data = record(f"{H}/{A}", "Theorems.lemma₁", b"S 0\n", uses=f"{X},{Y}") + record(
            f"{H}/{A}", "Theorems.«x y».proof", b"C 1:a []\n", ref=X
        )
        got = reuse.parse_claims(data, [(H, A)])
        self.assertEqual(len(got), 2)
        self.assertEqual(got[0].decl, "Theorems.lemma₁")
        self.assertEqual(got[0].uses, frozenset({X, Y}))
        self.assertEqual(got[0].term, fingerprint.term_hash(b"S 0\n"))
        self.assertIsNone(got[0].ref)
        self.assertEqual(got[1].decl, "Theorems.«x y».proof")
        self.assertEqual(got[1].ref, X)

    def test_anything_unexpected_is_an_error(self) -> None:
        good = record(f"{H}/{A}", "d", b"x")
        bad = [
            record(f"{H}/{P}", "d", b"x"),  # an attempt nobody asked for
            good[:-1],  # truncated
            good + b"junk",
            b"no header",
            record(f"{H}/{A}", "d", b"x", uses="zz"),
            record(f"{H}/{A}", "d", b"x", ref="nothex"),
            record(f"{H}/{A}", "d", b"x").replace(b" 1 1\n", b" 1 -1\n"),
        ]
        for data in bad:
            with self.assertRaises(reuse.ReuseError, msg=data[:60]):
                reuse.parse_claims(data, [(H, A)])
        self.assertEqual(reuse.parse_claims(b"", [(H, A)]), [])


class ReviewTests(unittest.TestCase):
    terms: ClassVar[dict[str, str]] = {H: "t-own", X: "t-x", Y: "t-y"}
    proofs: ClassVar[dict[str, list[str]]] = {X: [P]}

    def review(self, *claims: reuse.Claim) -> tuple[list[str], list[str]]:
        return reuse.review(list(claims), self.terms, self.proofs)

    def test_proving_a_proved_statement_again_fails_and_says_what_to_import(self) -> None:
        errors, notes = self.review(claim("Theorems.helper", "t-x"))
        self.assertEqual(notes, [])
        self.assertEqual(len(errors), 1)
        self.assertIn("Theorems.helper", errors[0])
        self.assertIn(X, errors[0])
        self.assertIn(layout.attempt_module(X, P), errors[0])
        self.assertIn(f"{layout.attempt_namespace(X, P)}.proof", errors[0])

    def test_naming_the_statement_itself_counts_too(self) -> None:
        errors, _ = self.review(claim("Theorems.helper", "t-other", ref=X))
        self.assertEqual(len(errors), 1)

    def test_reusing_its_proof_passes(self) -> None:
        self.assertEqual(self.review(claim("h", "t-x", uses=frozenset({X}))), ([], []))
        self.assertEqual(self.review(claim("h", "t-z", uses=frozenset({X}), ref=X)), ([], []))

    def test_an_unproved_match_is_a_note_inviting_a_proof_there(self) -> None:
        errors, notes = self.review(claim("Theorems.helper", "t-y"))
        self.assertEqual(errors, [])
        self.assertEqual(len(notes), 1)
        self.assertIn(Y, notes[0])
        self.assertIn("proof", notes[0])

    def test_the_attempts_own_statement_and_unknown_terms_are_ignored(self) -> None:
        self.assertEqual(self.review(claim("p", "t-own"), claim("q", "t-own", ref=H)), ([], []))
        self.assertEqual(self.review(claim("r", "t-unknown")), ([], []))

    def test_one_finding_per_declaration_and_statement(self) -> None:
        errors, _ = self.review(claim("d", "t-x"), claim("d", "t-x"), claim("e", "t-x"))
        self.assertEqual(len(errors), 2)

    def test_same_term_statements_are_all_named(self) -> None:
        terms = {**self.terms, "4" * 20: "t-x"}
        errors, _ = reuse.review([claim("d", "t-x")], terms, {X: [P], "4" * 20: [P]})
        self.assertEqual(len(errors), 2)


class Repo:
    def __init__(self) -> None:
        self.root = Path(tempfile.mkdtemp())
        (self.root / "Theorems").mkdir()

    def close(self) -> None:
        shutil.rmtree(self.root)


class ProofsTests(unittest.TestCase):
    def test_proved_statements_and_their_complete_attempts(self) -> None:
        repo = Repo()
        self.addCleanup(repo.close)
        x = arginf.new_theorem(repo.root, "∀ n : Nat, n + 0 = n", imports=("Init",))
        y = arginf.new_theorem(repo.root, "∀ n : Nat, 0 + n = n", imports=("Init",))
        draft = arginf.start_attempt(repo.root, x, None)
        path = layout.attempt_dir(repo.root, x, draft) / "Attempt.lean"
        path.write_text(path.read_text(encoding="utf-8").replace("sorry", "simp"), encoding="utf-8")
        done = arginf.seal_attempt(layout.attempt_dir(repo.root, x, draft))
        arginf.start_attempt(repo.root, y, None)
        self.assertEqual(reuse.proofs(repo.root), {x: [done]})


class CheckTests(unittest.TestCase):
    """`check`: the CLI's core, with Lean and the catalog's fingerprints stood in for."""

    def outcome(
        self, claims: list[reuse.Claim], known: dict[str, str], build: bool = True
    ) -> reuse.Outcome:
        def fp(hashes: object) -> dict[str, str]:
            return {h: f"t-{h[0]}" for h in hashes}  # type: ignore[attr-defined]

        return reuse.check(
            [(H, A)],
            [H, X, Y],
            known,
            fp,
            (lambda _hs: []) if build else None,
            lambda _specs: claims,
            {X: [P]},
        )

    def test_fails_on_a_proved_match_using_recorded_and_built_fingerprints(self) -> None:
        got = self.outcome([claim("d", "t-2")], {H: "t-1"})
        self.assertEqual(len(got.errors), 1)
        self.assertFalse(got.unavailable)

    def test_without_a_builder_missing_catalog_fingerprints_mean_the_full_path(self) -> None:
        got = self.outcome([claim("d", "t-2")], {H: "t-1"}, build=False)
        self.assertTrue(got.unavailable)
        self.assertEqual(got.errors, [])

    def test_lean_failure_fails_closed(self) -> None:
        def broken(_specs: object) -> list[reuse.Claim]:
            raise reuse.ReuseError("lean exited with 1")

        got = reuse.check([(H, A)], [H], {H: "t"}, lambda hs: {}, None, broken, {})
        self.assertEqual(len(got.errors), 1)
        self.assertIn("lean exited", got.errors[0])


class RefactorTests(unittest.TestCase):
    """`arginf.py refactor <hash> <attempt>`: builds the attempt, then shows what to import."""

    def setUp(self) -> None:
        self.repo = Repo()
        self.addCleanup(self.repo.close)
        self.h = arginf.new_theorem(self.repo.root, "∀ n : Nat, n + 0 = n", imports=("Init",))
        self.a = arginf.start_attempt(self.repo.root, self.h, None)
        self.calls: list[str] = []

    def fast(self, _root: Path, h: str, a: str | None) -> list[str] | None:
        self.calls.append(f"fast {a}")
        return None  # needs Mathlib

    def full(self, _root: Path, h: str) -> list[str]:
        self.calls.append("full")
        return []

    def suggest(self, findings: list[str]) -> "Callable[[Path, str, str, bool], list[str]]":
        def run(_root: Path, h: str, a: str, fast: bool) -> list[str]:
            self.calls.append(f"reuse {'fast' if fast else 'full'}")
            return findings

        return run

    def test_builds_then_lists_what_to_import_and_never_fails_on_findings(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = arginf.refactor(
                self.repo.root, self.h, self.a, self.fast, self.full, self.suggest(["use X"])
            )
        self.assertEqual(code, 0)
        self.assertEqual(self.calls, [f"fast {self.a}", "full", "reuse full"])
        self.assertIn("use X", out.getvalue())

    def test_a_build_failure_is_reported_and_nothing_is_suggested(self) -> None:
        def broken(_root: Path, h: str) -> list[str]:
            return ["does not compile"]

        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code = arginf.refactor(
                self.repo.root, self.h, self.a, self.fast, broken, self.suggest([])
            )
        self.assertEqual(code, 1)
        self.assertIn("does not compile", err.getvalue())
        self.assertNotIn("reuse full", self.calls)

    def test_an_unknown_attempt_is_refused(self) -> None:
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(
                arginf.refactor(
                    self.repo.root, self.h, "c" * 20, self.fast, self.full, self.suggest([])
                ),
                1,
            )


class CliTests(unittest.TestCase):
    def test_bad_arguments_are_refused(self) -> None:
        self.assertEqual(reuse.main(["check", "--cache", "/dev/null", "zz", A]), 2)
        self.assertEqual(reuse.main(["check", "--cache", "/dev/null", H, "zz"]), 2)

    def test_the_lean_script_is_a_canary_trigger(self) -> None:
        self.assertIn(fingerprint.LEAN_SCRIPT, incremental.CANARY_TRIGGERS)
        self.assertIn("tools/reuse.py", incremental.CANARY_TRIGGERS)

    def test_lean_runs_the_claims_mode_of_the_fingerprint_script(self) -> None:
        seen: list[list[str]] = []

        def run(cmd: list[str], **_kw: object) -> "subprocess.CompletedProcess[bytes]":
            seen.append(cmd)
            return subprocess.CompletedProcess(cmd, 0, record(f"{H}/{A}", "d", b"x"), b"")

        got = reuse.lean_claims(Path("."), run=run)([(H, A)])
        self.assertEqual(len(got), 1)
        self.assertEqual(seen[0][-3:], [fingerprint.LEAN_SCRIPT, "--claims", f"{H}/{A}"])
        self.assertEqual(seen[0][:2], ["lake", "env"])


if __name__ == "__main__":
    unittest.main()


LEAN = shutil.which("lean")


@unittest.skipUnless(LEAN, "needs the pinned Lean toolchain on PATH")
class LeanScriptTests(unittest.TestCase):
    """`Fingerprint.lean --claims` on core-only attempts (no Mathlib needed), end to end."""

    root: ClassVar[Path]
    x: ClassVar[str]
    h: ClassVar[str]
    px: ClassVar[str]
    found: ClassVar[dict[str, list[reuse.Claim]]]
    terms: ClassVar[dict[str, str]]

    @classmethod
    def attempt(cls, h: str, code: str, imports: tuple[str, ...] = ()) -> str:
        draft = arginf.start_attempt(cls.root, h, None)
        path = layout.attempt_dir(cls.root, h, draft) / "Attempt.lean"
        path.write_text(
            arginf.attempt_text(h, draft, "\n".join([*imports, "", code])), encoding="utf-8"
        )
        return arginf.seal_attempt(layout.attempt_dir(cls.root, h, draft))

    @classmethod
    def setUpClass(cls) -> None:
        cls.root = Path(tempfile.mkdtemp())
        (cls.root / "Theorems").mkdir()
        x = cls.x = arginf.new_theorem(cls.root, "∀ n : Nat, n + 0 = n", imports=("Init",))
        h = cls.h = arginf.new_theorem(
            cls.root, "∀ m : Nat, m + 0 = m ∧ 0 + m = m", imports=("Init",)
        )
        sx = f"Theorems.«{x}».statement"
        px = cls.px = cls.attempt(x, f"theorem proof : {sx} := by\n  intro n\n  rfl")
        uses_x = (f"import {layout.attempt_module(x, px)}",)
        body = "  intro m\n  exact ⟨hx m, Nat.zero_add m⟩"
        proof_x = f"Theorems.«{x}».Attempt_{px}.proof"
        own = f"theorem proof : Theorems.«{h}».statement := by\n"
        attempts = {
            "lemma": cls.attempt(
                h,
                f"theorem helper : ∀ k : Nat, k + 0 = k := fun _ => rfl\n\n"
                f"{own}  have hx := helper\n{body}",
            ),
            "named": cls.attempt(
                h,
                f"theorem named : {sx} := fun _ => rfl\n\n{own}  have hx := named\n{body}",
                uses_x,
            ),
            "have": cls.attempt(
                h, f"{own}  have hx : ∀ j : Nat, j + 0 = j := fun _ => rfl\n{body}"
            ),
            "under_binder": cls.attempt(
                h, f"{own}  intro m\n  have hm : m + 0 = m := rfl\n  exact ⟨hm, Nat.zero_add m⟩"
            ),
            "reused": cls.attempt(
                h,
                f"{own}  have hx : ∀ j : Nat, j + 0 = j := {proof_x}\n{body}",
                uses_x,
            ),
            "wrapped": cls.attempt(
                h,
                f"theorem w : ∀ k : Nat, k + 0 = k := {proof_x}\n\n"
                f"{own}  have hx : ∀ j : Nat, j + 0 = j := w\n{body}",
                uses_x,
            ),
        }
        for a in [px, *attempts.values()]:
            errors = arginf.fast_check(cls.root, x if a == px else h, a)
            assert errors == [], errors
        shutil.copytree(Path(fingerprint.__file__).parent / "lean", cls.root / "tools" / "lean")
        fast = cls.root / ".lake" / "fast"
        cls.terms = fingerprint.lean_fingerprinter(cls.root, lean_path=fast)([x, h])
        read = reuse.lean_claims(cls.root, lean_path=fast)
        cls.found = {name: read([(h, a)]) for name, a in attempts.items()}

    @classmethod
    def tearDownClass(cls) -> None:
        shutil.rmtree(cls.root)

    def errors(self, name: str) -> list[str]:
        return reuse.review(self.found[name], self.terms, reuse.proofs(self.root))[0]

    def test_a_lemma_a_named_statement_and_a_closed_have_are_each_caught(self) -> None:
        for name in ("lemma", "named", "have"):
            with self.subTest(name):
                errors = self.errors(name)
                self.assertTrue(errors)
                self.assertIn(self.x, errors[0])
                self.assertIn(layout.attempt_module(self.x, self.px), errors[0])

    def test_a_have_under_a_binder_is_not_a_claim(self) -> None:
        self.assertEqual(self.errors("under_binder"), [])

    def test_using_the_proof_directly_or_through_a_local_lemma_passes(self) -> None:
        self.assertEqual(self.errors("reused"), [])
        self.assertEqual(self.errors("wrapped"), [])

    def test_the_proof_itself_names_its_own_statement(self) -> None:
        refs = {c.ref for c in self.found["have"] if c.decl.endswith(".proof")}
        self.assertIn(self.h, refs)
        read = reuse.lean_claims(self.root, lean_path=self.root / ".lake" / "fast")
        self.assertEqual(reuse.canary_errors([(self.x, self.px)], read), [])
