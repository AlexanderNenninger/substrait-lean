"""The axioms columns of `docs/trusted-base.md` (#1088) and
`docs/review-guide.md` (#1090).

`SubstraitLean/Examples.lean` prints `#print axioms` of the main theorems.
This fills each row of each page's theorem table (between
`<!-- axioms:start -->` and `<!-- axioms:end -->`) with what Lean prints for
its theorem, from a build that checks the generated proofs
(`lake -R -Kcheck_generated=true build`): with them unchecked, the theorems
over the generated entries show `sorryAx`.

    python -m sverify_dev.trusted_base --write   # rewrite the columns
    python -m sverify_dev.trusted_base --check   # fail where one drifted, naming its rows

`--from FILE` reads Lean's output from a file instead of running
`lake lean SubstraitLean/Examples.lean`. (`lake lean`, which hands Lean each
module's file: under `lake env lean` the search path finds `Sverify.Engines.*`
in `core/`'s build, the first one with a `Sverify` directory, #1189.)
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

from sverify_dev import generated

ROOT = Path(__file__).resolve().parents[3]
#: The pages whose theorem tables carry Lean's axioms.
PAGES = (ROOT / "docs" / "trusted-base.md", ROOT / "docs" / "review-guide.md")
EXAMPLES = "SubstraitLean/Examples.lean"
#: Lean's output for one theorem: its name and its axioms, over several lines.
PRINTED = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
#: A row of the table: its theorem, between backticks, in the first cell.
ROW = re.compile(r"^\| `([^`]+)` \|(.*)\| ([^|]*) \|$")


def printed(text: str) -> dict[str, str]:
    """Each theorem Lean printed, with its axioms as the page writes them."""
    return {m[1]: ", ".join(m[2].split()).replace(",,", ",") for m in PRINTED.finditer(text)}


def lean_output() -> str:
    out = subprocess.run(
        ["lake", "lean", EXAMPLES], cwd=ROOT, capture_output=True, text=True, check=False
    )
    if out.returncode != 0:
        sys.exit(f"lake lean {EXAMPLES} failed:\n{out.stderr or out.stdout}")
    return out.stdout


def filled(page: str, axioms: dict[str, str]) -> str:
    """`page` with each table row's axioms cell from `axioms`."""
    table = generated.block(page, "axioms")
    if table is None:
        sys.exit("no <!-- axioms:start --> … <!-- axioms:end --> block")
    rows = []
    for line in table.split("\n"):
        m = ROW.match(line)
        if m and m[1] != "Theorem":
            name = f"Substrait.{m[1]}"
            if name not in axioms:
                sys.exit(f"{EXAMPLES} prints no `#print axioms {name}`")
            line = f"| `{m[1]}` |{m[2]}| {axioms[name]} |"
        rows.append(line)
    return generated.splice(page, "axioms", "\n".join(rows))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    ap.add_argument("--from", dest="source", type=Path)
    args = ap.parse_args(argv)
    text = args.source.read_text() if args.source else lean_output()
    axioms = printed(text)
    drifted = 0
    for path in PAGES:
        page = path.read_text()
        new = filled(page, axioms)
        if args.write:
            path.write_text(new)
            continue
        rows = [line for line in new.split("\n") if line not in page.split("\n")]
        if rows:
            drifted = 1
            print(
                f"{path.relative_to(ROOT)}'s axioms column differs from what Lean prints: "
                "run `poe regen-trusted-base` after `lake -R -Kcheck_generated=true build`. "
                "Lean's rows:\n" + "\n".join(rows),
                file=sys.stderr,
            )
    return drifted


if __name__ == "__main__":
    sys.exit(main())
