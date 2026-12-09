"""What sverify adds to a checked run of the catalogue's contract queries (#1787).

    python scripts/bench/measure_written_costs.py [ROWS] [--json] [--limit=N]

For each catalogue query with a contract that verifies, it measures:

* the written SQL on DuckDB and Spark, as written and as a checked run writes it
  (`to_sql(optimize=True)`): characters, `isnan(` and `IS NULL OR` counts;
* the plan the report carries, in bytes, and how much of it is the extension
  declarations (the report holds the plan three times: written, rewritten and
  the assumed check's);
* the constants in the written plan: scalar calls whose arguments are all
  literals, and `NOT IN` lists;
* with `ROWS`, the time of `Report.run` on DuckDB over synthetic tables of that
  many rows, with the precondition checks and without (`check_requires`).
"""

from __future__ import annotations

import json
import statistics
import sys
import time
from typing import Any


def walk(node: Any):
    """Every dict and list of a JSON value."""
    yield node
    if isinstance(node, dict):
        for v in node.values():
            yield from walk(v)
    elif isinstance(node, list):
        for v in node:
            yield from walk(v)


def is_const(e: Any) -> bool:
    """An expression of literals only: a literal, or a call or cast of such."""
    if not isinstance(e, dict):
        return False
    if "literal" in e:
        return True
    f = e.get("scalarFunction")
    if f is not None:
        args = [a.get("value") for a in f.get("arguments", [])]
        return bool(args) and all(is_const(a) for a in args)
    c = e.get("cast")
    return c is not None and is_const(c.get("input"))


def plan_stats(plan: dict) -> dict[str, int]:
    decls = sum(
        len(json.dumps(plan.get(k, []))) for k in ("extensionUris", "extensions", "extensionUrns")
    )
    declared = {}
    for e in plan.get("extensions", []):
        for kind, d in e.items():
            if isinstance(d, dict) and "functionAnchor" in d:
                declared[("function", d["functionAnchor"])] = len(json.dumps(e))
            elif isinstance(d, dict) and "typeAnchor" in d:
                declared[("type", d["typeAnchor"])] = len(json.dumps(e))
    used = {
        ("function", n["functionReference"])
        for n in walk(plan)
        if isinstance(n, dict) and "functionReference" in n
    }
    used |= {
        ("type", n["typeReference"])
        for n in walk(plan)
        if isinstance(n, dict) and "typeReference" in n
    }
    unused = [k for k in declared if k not in used]
    calls = [
        n["scalarFunction"] for n in walk(plan) if isinstance(n, dict) and "scalarFunction" in n
    ]
    const_calls = [
        n for n in walk(plan) if isinstance(n, dict) and "scalarFunction" in n and is_const(n)
    ]
    # Constant calls that are not inside another constant call: what a fold removes.
    inner = 0
    for n in const_calls:
        for a in n["scalarFunction"].get("arguments", []):
            v = a.get("value")
            if isinstance(v, dict) and "scalarFunction" in v and is_const(v):
                inner += 1
    return {
        "plan_bytes": len(json.dumps(plan)),
        "decl_bytes": decls,
        "unused_decls": len(unused),
        "unused_bytes": sum(declared[k] for k in unused),
        "declared": len(declared),
        "calls": len(calls),
        "const_calls": len(const_calls) - inner,
        "or_lists": sum(1 for n in walk(plan) if isinstance(n, dict) and "singularOrList" in n),
    }


def timed(f, n: int = 3) -> float:
    f()
    ts = []
    for _ in range(n):
        t = time.perf_counter()
        f()
        ts.append(time.perf_counter() - t)
    return statistics.median(ts)


def main() -> None:
    import sverify
    from sverify.engine import connect, put_table
    from sverify_dev import catalogue as cat

    rows = int(next((a for a in sys.argv[1:] if a.isdigit()), 0))
    schemas = cat.load_schemas()
    status = json.loads((cat.ROOT / "status.json").read_text())
    out: list[dict[str, Any]] = []
    limit = int(next((a[8:] for a in sys.argv if a.startswith("--limit=")), 0)) or None
    queries = [q for q in cat.load_queries() if q.requires is not None]
    for q in queries[:limit]:
        if q.requires is None or status.get(q.id, {}).get("checker") != "verified":
            continue
        row: dict[str, Any] = {"id": q.id}
        print(q.id, file=sys.stderr, flush=True)
        try:
            con = connect()
            for name, t in cat.synthetic(schemas, q.dataset, "native", rows=rows or 30).items():
                put_table(con, name, t)
            requires, ensures = cat.contract(q, schemas, "native")
            query = cat.build(q, schemas, "native")
            inputs = cat.tables(schemas, q.dataset, "native") if isinstance(query, str) else None
            report = sverify.verify(query, requires=requires, ensures=ensures, tables=inputs)
        except Exception as e:  # noqa: BLE001 - recorded, the census is of what verifies
            row["error"] = f"{type(e).__name__}: {str(e)[:80]}"
            out.append(row)
            continue
        row["proved"] = report._proved
        row["rewrites"] = list(report._rewrites)
        row["run_gate"] = report._run_gate
        for d in ("duckdb", "spark"):
            for opt in (False, True):
                try:
                    sql = report.to_sql(d, optimize=opt)
                except Exception as e:  # noqa: BLE001
                    row[f"{d}{'_opt' if opt else ''}_error"] = type(e).__name__
                    continue
                k = f"{d}{'_opt' if opt else ''}"
                row[f"{k}_chars"] = len(sql)
                row[f"{k}_isnan"] = sql.count("isnan(")
                row[f"{k}_null_or"] = sql.count("IS NULL OR")
        if report.internal_plan is not None:
            row["written"] = plan_stats(json.loads(report.internal_plan))
        if report._optimized is not None:
            row["optimized"] = plan_stats(report._optimized)
        if report._assumed_check is not None:
            row["assumed"] = plan_stats(report._assumed_check[0])
        # The synthetic keys repeat (0..5), so a join explodes at scale: only joinless plans are timed.
        plan_text = report.internal_plan or ""
        joinless = '"join"' not in plan_text and '"cross"' not in plan_text
        if rows and row.get("proved") and joinless:
            try:
                row["run_s"] = timed(lambda: report.run(con))
                row["run_nocheck_s"] = timed(lambda: report.run(con, check_requires=False))
            except Exception as e:  # noqa: BLE001
                row["run_error"] = f"{type(e).__name__}: {str(e)[:80]}"
        out.append(row)
    if "--json" in sys.argv:
        print(json.dumps(out, indent=1))
        return
    done = [r for r in out if "written" in r]
    print(f"{len(out)} contract queries, {len(done)} measured, {len(out) - len(done)} not")

    def total(f) -> int:
        return sum(v for r in done if (v := f(r)) is not None)

    print("written plan bytes:", total(lambda r: r["written"]["plan_bytes"]))
    print("  declarations:", total(lambda r: r["written"]["decl_bytes"]))
    print("  optimized plan bytes:", total(lambda r: r.get("optimized", {}).get("plan_bytes")))
    print("  of which declarations:", total(lambda r: r.get("optimized", {}).get("decl_bytes")))
    print("  assumed check plan bytes:", total(lambda r: r.get("assumed", {}).get("plan_bytes")))
    print("  of which declarations:", total(lambda r: r.get("assumed", {}).get("decl_bytes")))
    for k, label in (
        ("written", "written"),
        ("optimized", "optimized"),
        ("assumed", "assumed check"),
    ):
        print(
            f"unused declarations in the {label} plans:",
            total(lambda r, k=k: r.get(k, {}).get("unused_decls")),
            "of",
            total(lambda r, k=k: r.get(k, {}).get("declared")),
            "declared, bytes",
            total(lambda r, k=k: r.get(k, {}).get("unused_bytes")),
        )
    print("constant calls (maximal):", total(lambda r: r["written"]["const_calls"]))
    print(
        "  in queries:",
        sum(1 for r in done if r["written"]["const_calls"]),
        "of",
        len(done),
    )
    print("or-lists:", total(lambda r: r["written"]["or_lists"]))
    for d in ("duckdb", "spark"):
        print(
            f"{d} SQL chars as written / as a checked run writes it:",
            total(lambda r, d=d: r.get(f"{d}_chars")),
            "/",
            total(lambda r, d=d: r.get(f"{d}_opt_chars")),
        )
        print(f"  isnan( count: {total(lambda r, d=d: r.get(f'{d}_isnan'))}")
        print(f"  'IS NULL OR' count: {total(lambda r, d=d: r.get(f'{d}_null_or'))}")
    if rows:
        timed_rows = [r for r in out if "run_s" in r]
        print(f"run on DuckDB, {rows:,} rows, {len(timed_rows)} queries: checks / total")
        for r in sorted(timed_rows, key=lambda r: -(r["run_s"] - r["run_nocheck_s"]))[:15]:
            c = r["run_s"] - r["run_nocheck_s"]
            print(
                f"  {r['id']:28} total {r['run_s'] * 1000:8.1f} ms, plan {r['run_nocheck_s'] * 1000:8.1f} ms, checks {c * 1000:8.1f} ms"
            )
        tot = sum(r["run_s"] for r in timed_rows)
        pl = sum(r["run_nocheck_s"] for r in timed_rows)
        print(f"  sum: total {tot:.2f} s, plan only {pl:.2f} s, checks {tot - pl:.2f} s")


if __name__ == "__main__":
    main()
