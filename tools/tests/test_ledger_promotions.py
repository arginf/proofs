"""Credit for promoted proof steps (the promotion design, decision 3, and stress test finding 7).

User stories: the person whose proof held the step is the new statement's author; whoever asked
for the promotion is recorded as having promoted it; promotions never earn first-proof credit,
for the step's author, the requester or anyone else, and they do not use up anyone's daily caps.
Only the promotion bot's own PRs are read, and every line is checked against the PR's files.
"""

import json
import tempfile
import unittest
from pathlib import Path
from typing import Any

from tools import guard, ledger, promote
from tools.tests.test_promote import LINK, TEXT, A, P, body, extract_text
from tools.tests.test_promote_flow import Repo, run

T0 = "2026-12-01T00:00:00Z"
T1 = "2026-12-02T00:00:00Z"
T2 = "2026-12-03T00:00:00Z"


def built(line: int) -> tuple[promote.Promotion, str]:
    """A real promotion of the fixture's step on `line`: its files and PR body."""
    with tempfile.TemporaryDirectory() as tmp:
        repo = Repo(tmp)
        req = promote.request_json(promote.parse_request(body(Permalink=f"{LINK}#L{line}")))
        r = repo.write("request.json", json.dumps(req))
        e = repo.write("steps.jsonl", extract_text())
        code, _ = run(
            "build", "--request", str(r), "--extract", str(e), "--root", str(repo.root),
            "--issue", "12", "--opener", "Bob", "--body", str(repo.root / "work" / "body.md"),
            "--refusal", str(repo.root / "work" / "refusal.json"),
        )  # fmt: skip
        assert code == 0
        text = (repo.root / "work" / "body.md").read_text(encoding="utf-8")
    ex = promote.parse_extract(extract_text())
    step = promote.select(ex, promote.parse_permalink(f"{LINK}#L{line}"), None)
    return promote.promote(P, A, TEXT, ex, step), text


PROVED, PROVED_BODY = built(9)  # `h1`: proved
OPEN, OPEN_BODY = built(16)  # `key`: still sorry


def pr(p: promote.Promotion, text: str, **over: Any) -> dict[str, Any]:
    args: dict[str, Any] = {
        "number": 40,
        "login": guard.IMPORT_BOT,
        "user_type": "Bot",
        "head_ref": promote.branch(p.key),
        "same_repo": True,
        "labels": [ledger.PROMOTION_LABEL],
        "merged_at": T1,
        "body": text,
        "filenames": [path for path, _ in p.files],
    }
    args.update(over)
    return args


def read(p: promote.Promotion, text: str, **over: Any) -> ledger.Promotion | None:
    return ledger.promotion_from_pr(**pr(p, text, **over))


SOURCE = ledger.Entry(7, "amy", "proof", P, A, T0)  # amy's proof holds both steps
BASE = {"amy": ledger.earned([SOURCE], "amy"), "bob": 0, "carol": 0}  # amy's credit for P


class FromPrTests(unittest.TestCase):
    def test_a_proved_step(self) -> None:
        got = read(PROVED, PROVED_BODY)
        assert got is not None
        self.assertEqual(
            got,
            ledger.Promotion(
                pr=40,
                by="bob",
                source=A,
                statement=PROVED.statement,
                attempt=PROVED.x_attempt,
                reduction=None,
                reduction_attempt=None,
                added=(PROVED.statement,),
                merged_at=T1,
            ),
        )

    def test_an_open_step(self) -> None:
        got = read(OPEN, OPEN_BODY)
        assert got is not None and OPEN.reduction is not None
        self.assertEqual((got.statement, got.attempt), (OPEN.statement, OPEN.x_attempt))
        self.assertEqual((got.reduction, got.reduction_attempt), (OPEN.reduction, OPEN.c_attempt))
        self.assertEqual(got.added, tuple(sorted((OPEN.statement, OPEN.reduction))))

    def test_a_statement_already_in_the_catalog_is_not_added(self) -> None:
        files = [f for f, _ in PROVED.files if not f.endswith("Statement.lean")]
        got = read(PROVED, PROVED_BODY, filenames=files)
        assert got is not None
        self.assertEqual(got.added, ())

    def test_only_the_bots_own_promotion_prs_are_read(self) -> None:
        over: dict[str, Any]
        for over in (
            {"login": "mallory"},
            {"user_type": "User"},
            {"same_repo": False},
            {"head_ref": "infra/import-x-1"},
            {"head_ref": promote.branch(promote.StepKey(A, "other", 1, "x"))},
            {"labels": []},
            {"labels": [ledger.PROMOTION_LABEL, "arginf:proof"]},
            {"merged_at": None},
        ):
            with self.subTest(over=over):
                self.assertIsNone(read(PROVED, PROVED_BODY, **over))

    def test_every_line_is_checked_against_the_files(self) -> None:
        def edit(old: str, new: str) -> str:
            self.assertIn(old, PROVED_BODY)
            return PROVED_BODY.replace(old, new)

        x, xa = PROVED.statement, str(PROVED.x_attempt)
        for text in (
            edit("Promoted-by: bob", "Promoted-by: @bob"),
            edit("Promoted-by: bob\n", "Promoted-by: bob\nPromoted-by: eve\n"),
            edit("Promoted-by: bob\n", ""),
            edit(f"Promoted-statement: {x}", f"Promoted-statement: {'0' * 20}"),
            edit(f"Promoted-attempt: {xa}", f"Promoted-attempt: {'0' * 20}"),
            edit("Reduction: none", f"Reduction: {x} {xa}"),
            PROVED_BODY + "Promoted-by: eve\n",
        ):
            with self.subTest(text=text):
                self.assertIsNone(read(PROVED, text))
        foreign = [*[f for f, _ in PROVED.files], "Theorems/00/" + "0" * 20 + "/Statement.lean"]
        self.assertIsNone(read(PROVED, PROVED_BODY, filenames=foreign))


class CreditTests(unittest.TestCase):
    def test_the_step_author_is_the_author_and_nobody_earns(self) -> None:
        p = read(OPEN, OPEN_BODY)
        assert p is not None and OPEN.reduction is not None
        got = ledger.promotion_entries([SOURCE], [p])
        self.assertEqual({e.author for e in got}, {"amy"})
        kinds = sorted((e.kind, e.statement) for e in got)
        self.assertIn(("statement", OPEN.statement), kinds)
        self.assertIn(("proof", OPEN.reduction), kinds)  # blocks a later "first proof"
        self.assertNotIn(("proof", OPEN.statement), kinds)  # still open
        credit = [SOURCE, *got]
        for who in ("amy", "bob"):
            self.assertEqual(ledger.earned(credit, who), BASE[who], who)

    def test_proving_an_open_promoted_step_later_earns_credit(self) -> None:
        p = read(OPEN, OPEN_BODY)
        assert p is not None
        later = ledger.Entry(50, "carol", "proof", OPEN.statement, "1" * 20, T2)
        credit = [SOURCE, later, *ledger.promotion_entries([SOURCE, later], [p])]
        self.assertEqual(ledger.earned(credit, "carol"), 1)
        self.assertEqual(ledger.earned(credit, "amy"), BASE["amy"])

    def test_a_proved_step_is_already_proved(self) -> None:
        p = read(PROVED, PROVED_BODY)
        assert p is not None
        later = ledger.Entry(50, "carol", "proof", PROVED.statement, "1" * 20, T2)
        credit = [SOURCE, later, *ledger.promotion_entries([SOURCE, later], [p])]
        self.assertEqual(ledger.earned(credit, "carol"), 0)

    def test_an_unknown_step_author_gives_no_entries(self) -> None:
        p = read(PROVED, PROVED_BODY)
        assert p is not None
        self.assertEqual(ledger.promotion_entries([], [p]), [])
        checkpoint = ledger.Entry(7, "amy", "checkpoint", P, A, T0)
        self.assertEqual({e.author for e in ledger.promotion_entries([checkpoint], [p])}, {"amy"})


class FileTests(unittest.TestCase):
    def test_promotions_round_trip_and_older_files_still_load(self) -> None:
        p = read(OPEN, OPEN_BODY)
        assert p is not None
        text = ledger.dumps([SOURCE], [p])
        self.assertEqual(ledger.loads(text), [SOURCE])
        self.assertEqual(ledger.loads_promotions(text), [p])
        old = json.dumps({"version": 2, "entries": json.loads(text)["entries"]})
        self.assertEqual(ledger.loads(old), [SOURCE])
        self.assertEqual(ledger.loads_promotions(old), [])

    def test_a_malformed_promotion_fails_the_file(self) -> None:
        p = read(OPEN, OPEN_BODY)
        assert p is not None
        data = json.loads(ledger.dumps([SOURCE], [p]))
        for key, value in (("by", "@bob"), ("source", "x"), ("added", ["z"]), ("pr", 0)):
            bad = json.loads(json.dumps(data))
            bad["promotions"][0][key] = value
            with self.subTest(key=key), self.assertRaises(ledger.LedgerError):
                ledger.loads_promotions(json.dumps(bad))

    def test_merge_keeps_one_promotion_per_pr(self) -> None:
        p = read(PROVED, PROVED_BODY)
        assert p is not None
        self.assertEqual(ledger.merge_promotions([p], [p]), [p])


class ApiTests(unittest.TestCase):
    def test_merged_promotions_reads_each_pr_and_its_files(self) -> None:
        from unittest import mock

        a = pr(PROVED, PROVED_BODY)
        api: dict[str, Any] = {
            "/repos/o/r/pulls/40": {
                "user": {"login": a["login"], "type": "Bot"},
                "head": {"ref": a["head_ref"], "repo": {"full_name": "o/r"}},
                "labels": [{"name": ledger.PROMOTION_LABEL}],
                "merged_at": T1,
                "body": PROVED_BODY,
                "changed_files": len(a["filenames"]),
            },
            "/repos/o/r/pulls/40/files?per_page=100": [{"filename": f} for f in a["filenames"]],
        }

        def get(url: str, token: str) -> Any:
            if "search/issues" in url:
                return {"items": [{"number": 40}]}
            return api[url.removeprefix("https://api.github.com")]

        with mock.patch.object(ledger, "_api", side_effect=get):
            got = ledger.merged_promotions("o/r", "t", T0)
        self.assertEqual(got, [read(PROVED, PROVED_BODY)])
        api["/repos/o/r/pulls/40"]["changed_files"] = 99
        with mock.patch.object(ledger, "_api", side_effect=get):
            self.assertEqual(ledger.merged_promotions("o/r", "t", T0), [])


class WorkflowTests(unittest.TestCase):
    def test_the_workflow_labels_the_draft_pr(self) -> None:
        root = Path(__file__).resolve().parents[2]
        text = (root / ".github" / "workflows" / "promote.yml").read_text(encoding="utf-8")
        self.assertIn(ledger.PROMOTION_LABEL, text)


if __name__ == "__main__":
    unittest.main()
