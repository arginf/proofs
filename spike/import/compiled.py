"""Which upstream modules compiled against our pins: an .olean exists (spike only)."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from add_lib import roots  # noqa: E402

if __name__ == "__main__":
    names = roots(Path(sys.argv[1]))
    out = Path(".lake/build/lib/lean")
    ok = [n for n in names if (out / (n.replace(".", "/") + ".olean")).is_file()]
    bad = [n for n in names if n not in ok]
    print(f"compiled {len(ok)}/{len(names)} modules against our Lean and Mathlib")
    print("failed or blocked:", " ".join(bad) if bad else "none")
