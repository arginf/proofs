"""Print a lakefile.toml [[lean_lib]] for upstream's library roots plus Solution (spike only)."""

import re
import sys
from pathlib import Path


def roots(lakefile: Path) -> list[str]:
    text = lakefile.read_text(encoding="utf-8")
    block = text[text.index("roots := #[") :]
    block = block[: block.index("]")]
    return re.findall(r"`([A-Za-z0-9_.]+)", block) + ["Solution"]


if __name__ == "__main__":
    names = roots(Path(sys.argv[1]))
    if "--list" in sys.argv:
        print("\n".join(names))
        sys.exit(0)
    print('\n[[lean_lib]]\nname = "Imported"\nsrcDir = "Imported"')
    print("roots = [" + ", ".join(f'"{n}"' for n in names) + "]")
