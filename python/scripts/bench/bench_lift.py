"""The SQL lift's time over the catalogue (#3205, #1787).

    python scripts/bench/bench_lift.py CORPUS.json

Lifts each catalogue query with `lift_duckdb` over its dataset's tables: the
queries written in DuckDB's SQL as written, the others as Ibis writes them
(`ibis.to_sql`). Prints the total of each query's median of 7, in ms, with
the SQLGlot build that ran: `compiled` with `sqlglotc` (the `sqlglot[c]`
extra), `pure` without. A query the lift refuses is timed up to its refusal.

The SQL goes to `CORPUS.json` on the first run and is read from it after,
so a run under the compiled build lifts the SQL a pure run wrote: Ibis 12
cannot write an interval under the compiled build (`sge.Interval` takes no
string unit there).
"""

import contextlib
import json
import statistics
import sys
import time
from importlib.metadata import PackageNotFoundError, version
from pathlib import Path

from sverify.plan_json import Unsupported
from sverify_dev import catalogue
from sverify_duckdb.sql import lift_duckdb


def corpus(path: Path, spec: dict) -> list[dict[str, str]]:
    """Each query's id, dataset and SQL, from `path`, or written to it."""
    if path.exists():
        return json.loads(path.read_text(encoding="utf-8"))
    import ibis

    cases = []
    for q in catalogue.load_queries():
        if q.sql is None and q.ibis is None:
            continue
        query = catalogue.build(q, spec, "native")
        sql = query if isinstance(query, str) else ibis.to_sql(query, dialect="duckdb")
        cases.append({"id": q.id, "dataset": q.dataset, "sql": str(sql)})
    path.write_text(json.dumps(cases, indent=1), encoding="utf-8")
    return cases


def median_ms(sql: str, schemas: dict) -> float:
    def once() -> None:
        with contextlib.suppress(Unsupported):
            lift_duckdb(sql, schemas)

    once()
    times = []
    for _ in range(7):
        start = time.perf_counter()
        once()
        times.append(time.perf_counter() - start)
    return 1000 * statistics.median(times)


def compiled() -> bool:
    try:
        version("sqlglotc")
    except PackageNotFoundError:
        return False
    return True


def main() -> None:
    spec = catalogue.load_schemas()
    cases = corpus(Path(sys.argv[1]), spec)
    total = 0.0
    for c in cases:
        tables = catalogue.tables(spec, c["dataset"], "native")
        total += median_ms(c["sql"], {n: t.schema() for n, t in tables.items()})
    build = "compiled" if compiled() else "pure"
    print(f"{build}: {len(cases)} queries, {total:.1f} ms in all, {total / len(cases):.2f} ms each")


if __name__ == "__main__":
    main()
