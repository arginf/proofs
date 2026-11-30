"""tools/https.py: every network call in tools/ goes through one https-only opener."""

from __future__ import annotations

import re
import unittest
import urllib.request
from pathlib import Path

from tools import https


class HttpsTests(unittest.TestCase):
    def test_refuses_anything_but_https(self) -> None:
        for url in ("http://api.github.com/x", "file:///etc/passwd", "ftp://x", "HTTPS//x", ""):
            with self.subTest(url=url), self.assertRaises(ValueError):
                https.urlopen(url, timeout=1)
            with self.subTest(req=url), self.assertRaises(ValueError):
                https.urlopen(urllib.request.Request(url or "http://x"), timeout=1)

    def test_request_refuses_anything_but_https(self) -> None:
        with self.assertRaises(ValueError):
            https.request("file:///etc/passwd", {})
        req = https.request("https://api.github.com/x", {"A": "b"}, b"{}", "POST")
        self.assertEqual(
            (req.full_url, req.get_method(), req.data), ("https://api.github.com/x", "POST", b"{}")
        )

    def test_no_other_urlopen_in_tools(self) -> None:
        tools = Path(__file__).resolve().parents[1]
        offenders = [
            p.name
            for p in tools.glob("*.py")
            if p.name != "https.py"
            and re.search(r"(?<!https\.)urlopen\(|urllib\.request\.Request\(", p.read_text("utf-8"))
        ]
        self.assertEqual(offenders, [])


if __name__ == "__main__":
    unittest.main()
