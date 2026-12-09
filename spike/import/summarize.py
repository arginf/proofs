"""Summarize Extract.lean's JSON lines (spike only)."""

import json
import sys
from collections import Counter
from pathlib import Path

if __name__ == "__main__":
    rows = [json.loads(ln) for ln in Path(sys.argv[1]).read_text().splitlines() if ln.strip()]
    print("constants in closure:", len(rows))
    print("by kind:", dict(Counter(r["kind"] for r in rows)))
    thms = [r for r in rows if r["kind"] == "theorem" and not r["internal"]]
    print("named theorems:", len(thms))
    print("as statement:", dict(Counter(r.get("as") for r in thms)))
    print("class (direct/unfolded):", dict(Counter((r.get("as"), r.get("class")) for r in thms)))
    print("cross-module theorems:", sum(1 for r in thms if r["crossModuleUsers"] > 0))
    sizes = sorted(r.get("unfoldedSize", r["typeSize"]) for r in thms if r.get("as") != "inside")
    if sizes:
        print("statement size min/median/max:", sizes[0], sizes[len(sizes) // 2], sizes[-1])
    left = Counter(c for r in thms if r.get("as") == "inside" for c in r.get("unfoldedLeftover", []))
    print("most common leftover upstream constants:", left.most_common(15))
