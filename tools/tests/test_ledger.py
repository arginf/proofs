"""The merge ledger: who merged what, from GitHub's own records, never from commit authors."""

import json
import unittest
from typing import ClassVar

from tools import compose, layout, ledger

S1 = "1" * layout.HASH_LEN
S2 = "2" * layout.HASH_LEN
S3 = "3" * layout.HASH_LEN
A1 = "a1" + "0" * (layout.HASH_LEN - 2)
A2 = "a2" + "0" * (layout.HASH_LEN - 2)
A3 = "a3" + "0" * (layout.HASH_LEN - 2)


def attempt_files(h: str, a: str) -> list[str]:
    return [layout.attempt_path(h, a), layout.attempt_path(h, a, "attempt.toml")]


def e(pr: int, who: str, kind: str, h: str, a: str | None, t: str) -> ledger.Entry:
    return ledger.Entry(pr=pr, author=who, kind=kind, statement=h, attempt=a, merged_at=t)


class LabelTests(unittest.TestCase):
    def test_one_kind_label(self) -> None:
        self.assertEqual(ledger.label_for("proof"), "arginf:proof")
        self.assertEqual(ledger.kind_from_labels(["arginf:proof", "needs-review"]), "proof")
        self.assertIsNone(ledger.kind_from_labels([]))
        self.assertIsNone(ledger.kind_from_labels(["arginf:proof", "arginf:checkpoint"]))
        self.assertIsNone(ledger.kind_from_labels(["arginf:other"]))
        with self.assertRaises(ValueError):
            ledger.label_for("other")


class EntryFromPrTests(unittest.TestCase):
    def test_attempt_and_statement_prs(self) -> None:
        got = ledger.entry_from_pr(
            7, "Bob", ["arginf:proof"], "2026-11-27T01:00:00Z", attempt_files(S1, A1)
        )
        self.assertEqual(got, e(7, "bob", "proof", S1, A1, "2026-11-27T01:00:00Z"))
        got = ledger.entry_from_pr(
            8, "al", ["arginf:statement"], "2026-11-27T01:00:00Z", [layout.statement_path(S2)]
        )
        self.assertEqual(got, e(8, "al", "statement", S2, None, "2026-11-27T01:00:00Z"))

    def test_mismatches_are_ignored(self) -> None:
        t = "2026-11-27T01:00:00Z"
        self.assertIsNone(ledger.entry_from_pr(1, "x", [], t, attempt_files(S1, A1)))
        self.assertIsNone(
            ledger.entry_from_pr(1, "x", ["arginf:statement"], t, attempt_files(S1, A1))
        )
        self.assertIsNone(
            ledger.entry_from_pr(1, "x", ["arginf:proof"], t, [layout.statement_path(S1)])
        )
        self.assertIsNone(
            ledger.entry_from_pr(
                1, "x", ["arginf:proof"], t, attempt_files(S1, A1) + attempt_files(S1, A2)
            )
        )
        self.assertIsNone(
            ledger.entry_from_pr(1, "x", ["arginf:proof"], t, attempt_files(S1, A1) + ["README.md"])
        )
        self.assertIsNone(
            ledger.entry_from_pr(1, "x", ["arginf:proof"], None, attempt_files(S1, A1))
        )


class LegacyTitleTests(unittest.TestCase):
    def test_titles_from_before_the_queue(self) -> None:
        old_s, old_a = "b" * layout.LEGACY_HASH_LEN, "c" * layout.LEGACY_HASH_LEN
        renames = {"statements": {old_s: S1}, "attempts": {old_a: A1}, "attemptStatement": {A1: S1}}
        rows = [
            (f"Merge #3: statement {old_s} by @Alice", "2026-11-20T00:00:00Z"),
            (f"Merge #4: proof {old_a} by @bob", "2026-11-21T00:00:00Z"),
            ("Merge pull request #5 from x/y", "2026-11-22T00:00:00Z"),
            (f"Merge #6: proof {'d' * 12} by @bob", "2026-11-23T00:00:00Z"),  # unknown attempt
        ]
        self.assertEqual(
            ledger.from_titles(rows, renames),
            [
                e(3, "alice", "statement", S1, None, "2026-11-20T00:00:00Z"),
                e(4, "bob", "proof", S1, A1, "2026-11-21T00:00:00Z"),
            ],
        )


class FileTests(unittest.TestCase):
    def test_round_trip_dedup_and_order(self) -> None:
        a = e(2, "bob", "proof", S1, A1, "2026-11-27T02:00:00Z")
        b = e(1, "al", "statement", S1, None, "2026-11-27T01:00:00Z")
        merged = ledger.merge([a], [b, a])
        self.assertEqual(merged, [b, a])
        self.assertEqual(ledger.loads(ledger.dumps(merged)), merged)

    def test_invalid_files_raise(self) -> None:
        good = json.loads(ledger.dumps([e(1, "al", "statement", S1, None, "2026-11-27T01:00:00Z")]))
        bad_variants = [
            "not json",
            json.dumps({"version": 99, "entries": []}),
            json.dumps({"version": 1}),
            json.dumps({**good, "entries": [{**good["entries"][0], "kind": "other"}]}),
            json.dumps({**good, "entries": [{**good["entries"][0], "statement": "zz"}]}),
            json.dumps({**good, "entries": [{**good["entries"][0], "pr": "1"}]}),
            json.dumps({**good, "entries": [{**good["entries"][0], "author": "bad login!"}]}),
            json.dumps({**good, "entries": [{**good["entries"][0], "extra": 1}]}),
            json.dumps({**good, "entries": [{**good["entries"][0], "attempt": A1}]}),
        ]
        for text in bad_variants:
            with self.subTest(text=text), self.assertRaises(ledger.LedgerError):
                ledger.loads(text)


class EarnedAndRecentTests(unittest.TestCase):
    ENTRIES = (
        e(1, "alice", "statement", S1, None, "2026-11-26T00:00:00Z"),
        e(2, "alice", "statement", S2, None, "2026-11-26T00:00:00Z"),
        e(3, "mallory", "statement", S3, None, "2026-11-26T00:00:00Z"),
        e(4, "bob", "proof", S1, A1, "2026-11-26T01:00:00Z"),
        e(5, "carol", "proof", S1, A2, "2026-11-26T02:00:00Z"),  # second proof of S1
        e(6, "bob", "proof", S2, A3, "2026-11-27T01:00:00Z"),
        e(7, "mallory", "proof", S3, A1, "2026-11-27T01:00:00Z"),  # own statement
        e(8, "bob", "checkpoint", S3, A2, "2026-11-27T02:00:00Z"),
    )

    def test_earned(self) -> None:
        self.assertEqual(ledger.earned(list(self.ENTRIES), "Bob"), 2)
        self.assertEqual(ledger.earned(list(self.ENTRIES), "carol"), 0)
        self.assertEqual(ledger.earned(list(self.ENTRIES), "mallory"), 0)

    def test_an_external_proof_added_first_earns_nobody_credit(self) -> None:
        before = ledger.ExternalProof(S1, "e" * 20, "2026-11-26T00:30:00Z", 10)
        after = ledger.ExternalProof(S1, "e" * 20, "2026-11-26T01:00:01Z", 10)
        same = ledger.ExternalProof(S1, "e" * 20, "2026-11-26T01:00:00Z", 10)
        unknown = ledger.ExternalProof(S1, "e" * 20, "", 10)
        entries = list(self.ENTRIES)
        self.assertEqual(ledger.earned(entries, "bob", [before]), 1)  # S2 only
        self.assertEqual(ledger.earned(entries, "bob", [same]), 1)
        self.assertEqual(ledger.earned(entries, "bob", [unknown]), 1)
        self.assertEqual(ledger.earned(entries, "bob", [after]), 2)  # never taken back
        self.assertEqual(ledger.earned(entries, "carol", [before]), 0)  # second proofs earn nothing

    def test_utc_normalizes_git_and_api_times(self) -> None:
        self.assertEqual(ledger.utc("2026-11-30T10:00:00+01:00"), "2026-11-30T09:00:00Z")
        self.assertEqual(ledger.utc("2026-11-30T09:00:00Z"), "2026-11-30T09:00:00Z")
        for bad in ("", "yesterday", "2026-11-30"):
            with self.subTest(bad=bad):
                self.assertEqual(ledger.utc(bad), "")

    def test_recent(self) -> None:
        since = "2026-11-27T00:00:00Z"
        self.assertEqual(ledger.recent(list(self.ENTRIES), "bob", "proof", since), 1)
        self.assertEqual(ledger.recent(list(self.ENTRIES), "BOB", "checkpoint", since), 1)
        self.assertEqual(ledger.recent(list(self.ENTRIES), "bob", "statement", since), 0)
        self.assertEqual(
            ledger.recent(list(self.ENTRIES), "alice", "statement", "2026-11-25T00:00:00Z"), 2
        )


if __name__ == "__main__":
    unittest.main()


class SettledCreditTests(unittest.TestCase):
    """A composed statement already decided by its parts' proofs when its first proof merges earns
    no 💡 and no proof-cap credit (integrity plan §3.3)."""

    C = "c" * layout.HASH_LEN  # S1 ∨ S2
    FORMULAS: ClassVar[dict[str, compose.Formula]] = {
        C: compose.Bin("or", compose.Ref(S1), compose.Ref(S2))
    }

    def entries(self, part_at: str, whole_at: str) -> list[ledger.Entry]:
        return [
            e(1, "alice", "statement", S1, None, "2026-11-26T00:00:00Z"),
            e(2, "alice", "statement", S2, None, "2026-11-26T00:00:00Z"),
            e(3, "alice", "statement", self.C, None, "2026-11-26T00:00:00Z"),
            e(4, "bob", "proof", S1, A1, part_at),
            e(5, "bob", "proof", self.C, A2, whole_at),
        ]

    def test_a_whole_proved_after_its_part_is_settled(self) -> None:
        en = self.entries("2026-11-27T00:00:00Z", "2026-11-28T00:00:00Z")
        self.assertEqual(ledger.settled_statements(en, (), self.FORMULAS), frozenset({self.C}))
        self.assertEqual(ledger.earned(en, "bob", settled=frozenset({self.C})), 1)  # S1 only
        self.assertEqual(ledger.earned(en, "bob"), 2)  # without the set: old behaviour

    def test_a_whole_proved_first_is_not_settled(self) -> None:
        en = self.entries("2026-11-28T00:00:00Z", "2026-11-27T00:00:00Z")
        self.assertEqual(ledger.settled_statements(en, (), self.FORMULAS), frozenset())
        # A later proof of the part never takes the credit back.
        same = self.entries("2026-11-27T00:00:00Z", "2026-11-27T00:00:00Z")
        self.assertEqual(ledger.settled_statements(same, (), self.FORMULAS), frozenset())

    def test_external_proofs_of_parts_settle_too(self) -> None:
        en = self.entries("2026-11-29T00:00:00Z", "2026-11-28T00:00:00Z")
        before = ledger.ExternalProof(S2, "e" * 20, "2026-11-27T00:00:00Z", 10)
        undated = ledger.ExternalProof(S2, "e" * 20, "", 10)
        after = ledger.ExternalProof(S2, "e" * 20, "2026-11-28T00:00:01Z", 10)
        for x, want in ((before, {self.C}), (undated, {self.C}), (after, set())):
            with self.subTest(x=x):
                self.assertEqual(ledger.settled_statements(en, [x], self.FORMULAS), want)

    def test_unproved_and_atomic_statements_are_never_settled(self) -> None:
        en = self.entries("2026-11-27T00:00:00Z", "2026-11-28T00:00:00Z")[:4]
        self.assertEqual(ledger.settled_statements(en, (), self.FORMULAS), frozenset())
        self.assertEqual(ledger.settled_statements(en, (), {}), frozenset())

    def test_checkpoints_settle_nothing(self) -> None:
        en = self.entries("2026-11-27T00:00:00Z", "2026-11-28T00:00:00Z")
        en[3] = e(4, "bob", "checkpoint", S1, A1, "2026-11-27T00:00:00Z")
        self.assertEqual(ledger.settled_statements(en, (), self.FORMULAS), frozenset())


class BundleLedgerTests(unittest.TestCase):
    """A bundle PR is one ledger entry (one of the 5 a day) that records every statement it adds,
    so proving a part of your own bundle never counts as someone else's statement."""

    def bundle_files(self) -> list[str]:
        return [layout.statement_path(h) for h in (S1, S2, S3)]

    def test_entry_from_a_bundle_pr(self) -> None:
        labels = [ledger.label_for("statement")]
        en = ledger.entry_from_pr(9, "Alice", labels, "2026-11-26T00:00:00Z", self.bundle_files())
        assert en is not None
        self.assertEqual(en.statement, S1)  # without the branch, the smallest hash stands in
        self.assertEqual(set(en.statements()), {S1, S2, S3})

    def test_the_root_is_the_entry_statement_when_known(self) -> None:
        labels = [ledger.label_for("statement")]
        en = ledger.entry_from_pr(
            9, "alice", labels, "2026-11-26T00:00:00Z", self.bundle_files(), root=S3
        )
        assert en is not None
        self.assertEqual((en.statement, en.parts), (S3, (S1, S2)))
        # A branch that names no member (a maintainer's branch) falls back: never drop an entry.
        other = ledger.entry_from_pr(
            9, "alice", labels, "2026-11-26T00:00:00Z", self.bundle_files(), root="f" * 20
        )
        assert other is not None
        self.assertEqual(other.statement, S1)

    def test_attempts_never_bundle(self) -> None:
        labels = [ledger.label_for("proof")]
        fs = [layout.attempt_path(S1, A1), layout.attempt_path(S2, A2)]
        self.assertIsNone(ledger.entry_from_pr(9, "al", labels, "2026-11-26T00:00:00Z", fs))
        mixed = [layout.statement_path(S1), layout.attempt_path(S2, A2)]
        labels = [ledger.label_for("statement")]
        self.assertIsNone(ledger.entry_from_pr(9, "al", labels, "2026-11-26T00:00:00Z", mixed))

    def test_parts_count_as_the_authors_own(self) -> None:
        bundle = ledger.Entry(1, "alice", "statement", S1, None, "2026-11-26T00:00:00Z", (S2,))
        entries = [
            bundle,
            e(2, "alice", "proof", S2, A1, "2026-11-27T00:00:00Z"),
            e(3, "bob", "proof", S1, A2, "2026-11-27T00:00:00Z"),
        ]
        self.assertEqual(ledger.earned(entries, "alice"), 0)
        self.assertEqual(ledger.earned(entries, "bob"), 1)
        self.assertEqual(ledger.recent(entries, "alice", "statement", "2026-11-25T00:00:00Z"), 1)

    def test_round_trip_and_old_files(self) -> None:
        bundle = ledger.Entry(1, "alice", "statement", S1, None, "2026-11-26T00:00:00Z", (S2, S3))
        self.assertEqual(ledger.loads(ledger.dumps([bundle])), [bundle])
        old = json.dumps(
            {
                "version": 1,
                "entries": [
                    {
                        "pr": 1,
                        "author": "al",
                        "kind": "statement",
                        "statement": S1,
                        "attempt": None,
                        "merged_at": "2026-11-26T00:00:00Z",
                    }
                ],
            }
        )
        self.assertEqual(ledger.loads(old)[0].parts, ())

    def test_bad_parts_are_refused(self) -> None:
        good = json.loads(
            ledger.dumps(
                [ledger.Entry(1, "al", "statement", S1, None, "2026-11-26T00:00:00Z", (S2,))]
            )
        )
        raw = good["entries"][0]
        for parts in (["zz"], [S1], [S2, S2], "x", [1]):
            with self.subTest(parts=parts), self.assertRaises(ledger.LedgerError):
                ledger.loads(json.dumps({**good, "entries": [{**raw, "parts": parts}]}))
        proof = {**raw, "kind": "proof", "attempt": A1, "parts": [S2]}
        with self.assertRaises(ledger.LedgerError):
            ledger.loads(json.dumps({**good, "entries": [proof]}))


class RevokedCreditTests(unittest.TestCase):
    ENTRIES = (
        e(1, "alice", "statement", S1, None, "2026-11-26T00:00:00Z"),
        e(2, "mallory", "proof", S1, A1, "2026-11-27T00:00:00Z"),
        e(3, "bob", "proof", S1, A2, "2026-11-28T00:00:00Z"),
    )

    def test_a_revoked_first_proof_earns_nothing_and_the_next_one_counts(self) -> None:
        entries = list(self.ENTRIES)
        self.assertEqual(ledger.earned(entries, "mallory"), 1)
        self.assertEqual(ledger.earned(entries, "bob"), 0)
        gone = frozenset({A1})
        self.assertEqual(ledger.earned(entries, "mallory", revoked=gone), 0)
        self.assertEqual(ledger.earned(entries, "bob", revoked=gone), 1)


class CollusionTests(unittest.TestCase):
    """Pairs where one account's first proofs are mostly of one other account's statements."""

    @staticmethod
    def h(i: int) -> str:
        return f"{i:020x}"

    def entries(self, mine: int, others: int) -> list[ledger.Entry]:
        out: list[ledger.Entry] = []
        pr = 1
        for i in range(mine + others):
            who = "sock" if i < mine else f"other{i}"
            out.append(e(pr, who, "statement", self.h(i), None, "2026-11-26T00:00:00Z"))
            out.append(e(pr + 1, "puppet", "proof", self.h(i), A1, "2026-11-27T00:00:00Z"))
            pr += 2
        return out

    def test_a_pair_is_flagged_past_both_thresholds(self) -> None:
        flags = ledger.collusion(self.entries(5, 1))
        self.assertEqual(len(flags), 1)
        f = flags[0]
        self.assertEqual((f.prover, f.author, f.count, f.total), ("puppet", "sock", 5, 6))
        self.assertIn("@puppet", f.describe())

    def test_below_either_threshold_nothing_is_flagged(self) -> None:
        self.assertEqual(ledger.collusion(self.entries(4, 0)), [])  # too few
        self.assertEqual(ledger.collusion(self.entries(5, 3)), [])  # 5 of 8 < 75%

    def test_proving_your_own_statements_is_not_collusion(self) -> None:
        en = [
            e(i * 2 + 1, "solo", "statement", self.h(i), None, "2026-11-26T00:00:00Z")
            for i in range(6)
        ] + [e(i * 2 + 2, "solo", "proof", self.h(i), A1, "2026-11-27T00:00:00Z") for i in range(6)]
        self.assertEqual(ledger.collusion(en), [])

    def test_second_proofs_and_bundle_parts_count_by_who_added_them(self) -> None:
        bundle = ledger.Entry(
            1,
            "sock",
            "statement",
            self.h(0),
            None,
            "2026-11-26T00:00:00Z",
            tuple(self.h(i) for i in range(1, 6)),
        )
        proofs = [
            e(10 + i, "puppet", "proof", self.h(i), A1, "2026-11-27T00:00:00Z") for i in range(6)
        ]
        late = e(30, "late", "proof", self.h(0), A2, "2026-11-28T00:00:00Z")
        flags = ledger.collusion([bundle, *proofs, late])
        self.assertEqual([(f.prover, f.author, f.count) for f in flags], [("puppet", "sock", 6)])
