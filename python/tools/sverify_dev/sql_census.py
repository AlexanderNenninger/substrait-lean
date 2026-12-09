"""The SQL census: the catalogue's queries as DuckDB SQL through `sv.sql`.

Maintainer tooling (`sverify_dev`): not in the wheel, and not part of
sverify's API.

Each query of `catalogue/queries/*.toml` is read as SQL, its own where it has
one, else Ibis's DuckDB SQL for its expression, and lifted by `sv.sql` twice:
with `semantics="portable"` (the default) and `semantics="duckdb"` (#3086).
Each is verified with the query's contract, where it has one, and routed to
DuckDB. `catalogue/sql.json` holds, per query and semantics, where it stops
(the lift's or the checker's refusal) or its verdict, the postconditions left
unproved, the options DuckDB's own profile leaves open, and the route. Rewrite
it with

    uv run python -m sverify_dev.sql_census --write

and print the outcomes and the ranked refusals with `--table`.
`tests/test_sql_census.py` checks that the results still hold.
"""

from __future__ import annotations

import json
import re
import sys
import warnings
from collections import Counter
from typing import Any, NamedTuple

from sverify_dev import catalogue as cat
from sverify_dev.contract_census import FACTS

RESULTS = cat.ROOT / "sql.json"
SEMANTICS = ("portable", "duckdb")


def sql_of(q: cat.Query, schemas: dict[str, Any]) -> tuple[str, str]:
    """The query's DuckDB SQL, and where it comes from: `"own"` (the
    catalogue's `sql`) or `"ibis"` (Ibis's compilation of its expression)."""
    import ibis

    built = cat.build(q, schemas, "native")
    if isinstance(built, str):
        return built, "own"
    return str(ibis.to_sql(built, dialect="duckdb")), "ibis"


def _first_line(e: BaseException) -> str:
    """An error's first line, without the engine facts' ids, which change
    with every characterization PR when the outcome does not."""
    text = str(e).strip().splitlines()[0] if str(e).strip() else type(e).__name__
    return FACTS.sub("", text)[:300]


class Prepared(NamedTuple):
    """A query ready for `sverify.sql`: its SQL and where that comes from,
    its input tables and its contract. Built once and used under each
    semantics."""

    sql: str
    source: str
    inputs: dict[str, Any]
    requires: Any
    ensures: list[Any]


def prepare(q: cat.Query, schemas: dict[str, Any]) -> Prepared:
    sql, source = sql_of(q, schemas)
    requires, ensures = (
        cat.contract(q, schemas, "native") if q.requires and q.ensures else (None, [])
    )
    return Prepared(sql, source, cat.tables(schemas, q.dataset, "native"), requires, ensures)


def case(p: Prepared, semantics: str) -> dict[str, Any]:
    """One query under one semantics: `{"stage": "lift" | "verify", "error":
    …}` where it stops, else its verdict, its unproved postconditions, the
    open options and the route to DuckDB."""
    import sverify
    from sverify import routes

    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        try:
            table = sverify.sql(p.sql, semantics=semantics, **p.inputs)  # type: ignore[arg-type]
        except Exception as e:  # noqa: BLE001 - recorded as the outcome
            return {"stage": "lift", "error": f"{type(e).__name__}: {_first_line(e)}"}
        try:
            report = sverify.verify(
                table, requires=p.requires, ensures=p.ensures, counterexamples=0
            )
        except Exception as e:  # noqa: BLE001 - recorded as the outcome
            return {"stage": "verify", "error": f"{type(e).__name__}: {_first_line(e)}"}
    out: dict[str, Any] = {"verdict": str(report.verdict)}
    if unproved := [x.label for x in report.unproved]:
        out["unproved"] = unproved
    if (m := report.meaning) is not None and m.open:
        out["open"] = sorted(m.open)
    prof = routes.profiles().get("duckdb")
    version = prof.versions[0] if prof is not None and prof.versions else None
    try:
        r = routes.choose(report, "duckdb", version=version)
    except Exception as e:  # noqa: BLE001 - recorded as the outcome
        out["route"] = {"outcome": "error", "reason": f"{type(e).__name__}: {_first_line(e)}"}
        return out
    if r.refused:
        out["route"] = {"outcome": "refused", "kinds": route_kinds(FACTS.sub("", r.why))}
    else:
        out["route"] = {"outcome": r.evidence or r.taken, "taken": r.taken, "class": r.cls}
    return out


def route_kinds(why: str) -> list[str]:
    """The kinds of a route's refusal, without the expressions it quotes: the
    failures it may raise, a precondition it needs, or its first clause."""
    kinds = set(re.findall(r"may fail: ([a-z_ ]+):", why))
    if re.search(r"\bneeds \(", why):
        kinds.add("needs a precondition")
    if "is not proved" in why:
        kinds.add("an ensures not proved")
    return sorted(kinds) or [why.split(",")[0].split(";")[0][:120]]


def queries() -> list[cat.Query]:
    """The catalogue's queries that have a form: every one but those it marks
    `not_expressible`."""
    return [q for q in cat.load_queries() if not q.not_expressible]


def census_query(q: cat.Query, schemas: dict[str, Any]) -> dict[str, Any]:
    p = prepare(q, schemas)
    return {"sql": p.source, **{s: case(p, s) for s in SEMANTICS}}


def census(qs: list[cat.Query] | None = None) -> dict[str, dict[str, Any]]:
    schemas = cat.load_schemas()
    out = {}
    for q in qs or queries():
        out[q.id] = census_query(q, schemas)
        print(q.id, *(_outcome(out[q.id][s]) for s in SEMANTICS), file=sys.stderr, flush=True)
    return out


def _outcome(r: dict[str, Any]) -> str:
    return f"refused ({r['stage']})" if "stage" in r else r["verdict"]


#: A refusal's text with what is particular to one query taken out: quoted
#: names and literals, and numbers.
_PARTS = re.compile(r"'[^']*'|\"[^\"]*\"|`[^`]*`|\b\d+(?:\.\d+)?\b")


def refusal(r: dict[str, Any]) -> str | None:
    """The refusal's kind: its stage and its text with what is particular to
    the query replaced by `…`; None where nothing was refused."""
    if "stage" not in r:
        return None
    text = _PARTS.sub("…", r["error"].split(": ", 1)[-1])
    return f"{r['stage']}: {text[:160]}"


def ranked(results: dict[str, dict[str, Any]], semantics: str) -> list[tuple[str, int]]:
    """The refusals under `semantics` by kind, most queries first."""
    counts = Counter(k for res in results.values() if (k := refusal(res[semantics])) is not None)
    return sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))


def table(results: dict[str, dict[str, Any]]) -> str:
    """The outcomes per semantics, and the ranked refusals, as Markdown."""
    lines = ["| Outcome | " + " | ".join(SEMANTICS) + " |", "|---|" + "---:|" * len(SEMANTICS)]
    counts = Counter((_outcome(res[s]), s) for res in results.values() for s in SEMANTICS)
    for o in sorted({o for o, _ in counts}):
        lines.append(f"| {o} | " + " | ".join(str(counts[o, s]) for s in SEMANTICS) + " |")
    routes_ = Counter(
        (res[s]["route"]["outcome"], s)
        for res in results.values()
        for s in SEMANTICS
        if "route" in res[s]
    )
    for o in sorted({o for o, _ in routes_}):
        lines.append(
            f"| route to DuckDB: {o} | " + " | ".join(str(routes_[o, s]) for s in SEMANTICS) + " |"
        )
    for s in SEMANTICS:
        lines += ["", f'Refusals under `semantics="{s}"`, by kind:', ""]
        lines += [f"- {n}: {k}" for k, n in ranked(results, s)]
        kinds = Counter(
            k
            for res in results.values()
            if res[s].get("route", {}).get("outcome") == "refused"
            for k in res[s]["route"]["kinds"]
        )
        lines += ["", f'Routes to DuckDB refused under `semantics="{s}"`, by kind:', ""]
        lines += [f"- {n}: {k}" for k, n in sorted(kinds.items(), key=lambda kv: (-kv[1], kv[0]))]
    return "\n".join(lines)


def main() -> None:
    if "--write" in sys.argv:
        RESULTS.write_text(json.dumps(census(), indent=2, sort_keys=True) + "\n")
    if "--table" in sys.argv:
        print(table(json.loads(RESULTS.read_text())))


if __name__ == "__main__":
    main()
