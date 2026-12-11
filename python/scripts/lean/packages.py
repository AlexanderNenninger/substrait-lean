"""The Lean packages: the directories the root lakefile requires, in its order.

`lakefile.lean`'s `require ... from "<dir>"` lines are the one list of the
packages. CI's Lean cache, the `.lake` copies, the standalone package builds
and the build budget read it from here:

    python3 python/scripts/lean/packages.py              # core, analysis, ...
    python3 python/scripts/lean/packages.py --lake-dirs  # .lake, core/.lake, ...

The script reads only the standard library, so CI runs it with the runner's
own Python.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]

_REQUIRE = re.compile(r'^require\s+\S+\s+from\s+"([^"]+)"', re.M)


def packages(root: Path = ROOT) -> list[str]:
    """The directories of the packages the root package requires."""
    return _REQUIRE.findall((root / "lakefile.lean").read_text(encoding="utf-8"))


def lake_dirs(root: Path = ROOT) -> list[str]:
    """Each package's build directory, the root's first."""
    return [".lake", *(f"{d}/.lake" for d in packages(root))]


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--lake-dirs", action="store_true", help=lake_dirs.__doc__)
    args = parser.parse_args(argv)
    print("\n".join(lake_dirs() if args.lake_dirs else packages()))


if __name__ == "__main__":
    main()
