"""Write `sverify/_lean_tables/`, the snapshot of Lean's tables that Python and
the docs read (#3381).

Maintainer tooling (`sverify_dev`): not in the wheel, and not part of sverify's
API.

Lean's tables are written once, in Lean: the options and the profiles' choices
(`substrait-check --options`), the function rows (`--functions`), the black
boxes (`--black-boxes`) and the issue kinds (`--issues`). The snapshot holds
each export as the checker prints it, in a file named after the export's flag
(`options.json`, …), so a module of the wheel reads the export it needs without
a checker call (`sverify._lean_tables`).

`python -m sverify_dev.lean_tables` (or `--check`) compares the snapshot with the
checker's exports and exits 1 when it is stale; `--write` rewrites it. Rewrite it
after a change to one of the tables. `tests/test_functions.py` runs the same
comparison against the checker the tests use.

`--tracking` rewrites `engines/tracking-issues.json` from GitHub: each issue an
engine's row names as tracking its proof, with its state, so
`tests/test_realizability.py` fails offline on a row whose issue has closed
(#3607).
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

from sverify._checker import checker_path
from sverify._lean_tables import EXPORTS

SNAPSHOT = Path(__file__).resolve().parents[2] / "src" / "sverify" / "_lean_tables"
TRACKING = Path(__file__).resolve().parents[3] / "engines" / "tracking-issues.json"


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


def render(table: Any) -> str:
    return json.dumps(table, indent=1, sort_keys=True, ensure_ascii=False) + "\n"


def files(checker: Path | None = None) -> dict[Path, str]:
    """The snapshot's files and their text, from the checker's exports."""
    return {SNAPSHOT / f"{flag}.json": render(export(flag, checker)) for flag in EXPORTS}


def cited_issues() -> set[int]:
    """The issues the engines' rows name as tracking the proof of their evidence
    (`issue`) or of their reruns (`rerun_issue`), from the snapshot."""

    def walk(x: Any) -> set[int]:
        if isinstance(x, dict):
            own = {v for k, v in x.items() if k in ("issue", "rerun_issue") and isinstance(v, int)}
            return own.union(*map(walk, x.values()))
        if isinstance(x, list):
            return set().union(*map(walk, x))
        return set()

    return walk(json.loads((SNAPSHOT / "options.json").read_text("utf-8")))


def tracking(issues: set[int]) -> dict[str, dict[str, str]]:
    """Each issue's state (`open`, `closed`) and title, from GitHub through `gh`."""
    out = {}
    for n in sorted(issues):
        view = subprocess.run(
            ["gh", "issue", "view", str(n), "--json", "state,title"],
            capture_output=True,
            text=True,
            check=True,
            timeout=60,
        )
        d = json.loads(view.stdout)
        out[str(n)] = {"state": d["state"].lower(), "title": d["title"]}
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="rewrite the snapshot")
    mode.add_argument("--check", action="store_true", help="exit 1 when it is stale (the default)")
    mode.add_argument(
        "--tracking", action="store_true", help=f"rewrite {TRACKING.name} from GitHub"
    )
    args = parser.parse_args(argv)
    if args.tracking:
        TRACKING.write_text(render(tracking(cited_issues())), encoding="utf-8")
        print(f"wrote {TRACKING}")
        return 0
    want = files()
    if args.write:
        for path, text in want.items():
            path.write_text(text, encoding="utf-8")
        print(f"wrote {SNAPSHOT}")
        return 0
    stale = [p.name for p, t in want.items() if not p.exists() or p.read_text("utf-8") != t]
    if stale:
        print(f"{', '.join(stale)} in {SNAPSHOT} stale: python -m sverify_dev.lean_tables --write")
        return 1
    print("up to date")
    return 0


if __name__ == "__main__":
    sys.exit(main())
