"""Write `sverify/_lean_tables.json`, the snapshot of Lean's tables that Python and
the docs read (#3381).

Maintainer tooling (`sverify_dev`): not in the wheel, and not part of sverify's
API.

Lean's tables are written once, in Lean: the options and the profiles' choices
(`substrait-check --options`), the function rows (`--functions`) and the black
boxes (`--black-boxes`). The snapshot holds each export as the checker prints it,
under the export's flag, so a module of the wheel reads them without a checker
call.

`python -m sverify_dev.lean_tables` (or `--check`) compares the snapshot with the
checker's exports and exits 1 when it is stale; `--write` rewrites it. Rewrite it
after a change to one of the tables. `tests/test_functions.py` runs the same
comparison against the checker the tests use.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

from sverify._checker import checker_path

SNAPSHOT = Path(__file__).resolve().parents[2] / "src" / "sverify" / "_lean_tables.json"
EXPORTS = ("options", "functions", "black-boxes")


def export(flag: str, checker: Path | None = None) -> Any:
    """The checker's `--<flag>` export, parsed."""
    out = subprocess.run(
        [str(checker or checker_path()), f"--{flag}"],
        capture_output=True,
        text=True,
        check=True,
        timeout=60,
    )
    return json.loads(out.stdout)


def generate(checker: Path | None = None) -> dict[str, Any]:
    return {flag: export(flag, checker) for flag in EXPORTS}


def render(tables: dict[str, Any]) -> str:
    return json.dumps(tables, indent=1, sort_keys=True, ensure_ascii=False) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="rewrite the snapshot")
    mode.add_argument("--check", action="store_true", help="exit 1 when it is stale (the default)")
    args = parser.parse_args(argv)
    text = render(generate())
    if args.write:
        SNAPSHOT.write_text(text, encoding="utf-8")
        print(f"wrote {SNAPSHOT}")
        return 0
    if not SNAPSHOT.exists() or SNAPSHOT.read_text(encoding="utf-8") != text:
        print(f"{SNAPSHOT} is stale: python -m sverify_dev.lean_tables --write")
        return 1
    print("up to date")
    return 0


if __name__ == "__main__":
    sys.exit(main())
