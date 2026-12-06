"""The T-SQL census (#3016, F370): the constructs T-SQL items use, counted,
so the Fabric Warehouse's facts and the T-SQL lift's slices follow use.

Maintainer tooling (`sverify_dev`): not in the wheel. It only parses, with
SQLGlot's `tsql` reader, and runs no query, engine or checker.

Sources:

- a folder of a Weaverstack project (or any tree): every `.sql` file under a
  `Warehouse` folder is a T-SQL item, as Weaverstack places them;
- SQLGlot's own T-SQL tests, `tests/dialects/test_tsql.py` at the installed
  SQLGlot's tag, cloned into a cache on first use. The file is read with
  `ast` for the first argument of each `validate_identity` and `validate_all`
  call, never run.

A construct is a node of SQLGlot's tree: its class name (`Select`, `Join`,
`Declare`), or `NAME()` for a function SQLGlot doesn't know (`Anonymous`).
`--write` keeps the counts in `engines/fabric/census.json`.

```bash
python -m sverify_dev.tsql_census --source example=PATH/TO/project --sqlglot
python -m sverify_dev.tsql_census --source stress=PATH/TO/estate --write
```
"""

from __future__ import annotations

import argparse
import ast
import json
import logging
import os
from collections import Counter
from collections.abc import Iterator
from importlib.metadata import version
from pathlib import Path
from typing import Any

import sqlglot
from sqlglot import expressions as exp
from sqlglot.errors import ParseError, TokenError

from sverify_dev import _git

REPO = Path(__file__).resolve().parents[3]
OUT = REPO / "engines" / "fabric" / "census.json"
CACHE = Path(
    os.environ.get("SVERIFY_SQLGLOT_TESTS", Path.home() / ".cache" / "sverify" / "sqlglot-tests")
)
TESTS = "tests/dialects/test_tsql.py"
_CALLS = {"validate_identity", "validate_all"}


def construct(node: exp.Expr) -> str:
    """The construct a node is: a function SQLGlot doesn't know by its name."""
    if isinstance(node, exp.Anonymous):
        return f"{str(node.this).upper()}()"
    return type(node).__name__


def items(root: Path) -> Iterator[tuple[str, str]]:
    """Each T-SQL item under `root`, by its path from `root`: the `.sql`
    files under a `Warehouse` folder."""
    for path in sorted(root.rglob("*.sql")):
        if "Warehouse" in path.relative_to(root).parts[:-1]:
            yield str(path.relative_to(root)), path.read_text(encoding="utf-8")


def sqlglot_tests(cache: Path = CACHE) -> tuple[str, list[tuple[str, str]]]:
    """SQLGlot's T-SQL test queries at the installed version's tag, each named
    by its line in `test_tsql.py`, and where they come from."""
    tag = f"v{version('sqlglot')}"
    root = cache / tag
    if not (root / TESTS).is_file():
        _git.sparse_clone("https://github.com/tobymao/sqlglot", tag, root, "tests/dialects")
    tree = ast.parse((root / TESTS).read_text(encoding="utf-8"))
    queries = [
        (f"{TESTS}:{call.lineno}", call.args[0].value)
        for call in ast.walk(tree)
        if isinstance(call, ast.Call)
        and isinstance(call.func, ast.Attribute)
        and call.func.attr in _CALLS
        and call.args
        and isinstance(call.args[0], ast.Constant)
        and isinstance(call.args[0].value, str)
    ]
    return f"tobymao/sqlglot@{tag} ({_git.head(root)})", sorted(queries)


def census(named: list[tuple[str, str]]) -> dict[str, Any]:
    """The constructs of the items' statements, counted, and the items
    SQLGlot's `tsql` reader can't parse, with its error's first line."""
    counts: Counter[str] = Counter()
    unparsed: dict[str, str] = {}
    statements = 0
    for name, sql in named:
        try:
            parsed = [s for s in sqlglot.parse(sql, read="tsql") if s is not None]
        except (ParseError, TokenError) as e:
            unparsed[name] = str(e).splitlines()[0]
            continue
        statements += len(parsed)
        counts.update(construct(n) for s in parsed for n in s.walk())
    return {
        "items": len(named),
        "statements": statements,
        "unparsed": unparsed,
        "constructs": dict(sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))),
    }


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument(
        "--source",
        action="append",
        default=[],
        metavar="NAME=PATH",
        help="a folder whose Warehouse .sql files are T-SQL items; NAME says where it came from",
    )
    parser.add_argument("--sqlglot", action="store_true", help="SQLGlot's T-SQL tests too")
    parser.add_argument("--write", action="store_true", help=f"write {OUT.relative_to(REPO)}")
    args = parser.parse_args(argv)
    # A statement SQLGlot can't read in full becomes a `Command`, counted as one.
    logging.getLogger("sqlglot").setLevel(logging.ERROR)
    result: dict[str, Any] = {"sqlglot": version("sqlglot"), "sources": {}}
    for spec in args.source:
        name, _, path = spec.partition("=")
        result["sources"][name] = census(list(items(Path(path))))
    if args.sqlglot:
        origin, queries = sqlglot_tests()
        result["sources"]["sqlglot"] = {"from": origin, **census(queries)}
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.write:
        OUT.write_text(text, encoding="utf-8")
    for name, s in result["sources"].items():
        top = ", ".join(f"{c} {n}" for c, n in list(s["constructs"].items())[:12])
        print(f"{name}: {s['items']} items, {len(s['unparsed'])} unparsed; {top}")


if __name__ == "__main__":
    main()
