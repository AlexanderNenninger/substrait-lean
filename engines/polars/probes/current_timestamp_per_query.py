"""polars-current-timestamp-per-query (#1098 step 1, ruling 386 K4): how many
values "now" and "today" take within one Polars query, on the streaming engine.

Three spellings: a Python literal (`pl.lit(datetime.now())`), Polars SQL
(`NOW()`, `CURRENT_TIMESTAMP`, `CURRENT_DATE` through `pl.SQLContext`), and
Ibis's Polars backend (`ibis.now()`, `ibis.today()`). Each query reads a frame
of `ROWS` rows through a slow Python UDF (`SLEEP` seconds per batch), so a
value taken per batch, morsel or row would differ. Each morsel size runs in a
process of its own, since Polars reads `POLARS_IDEAL_MORSEL_SIZE` at import.

Run: `python engines/polars/probes/current_timestamp_per_query.py` with
Polars 2.2 and `ibis-framework[polars]` installed. It prints one JSON line per
morsel size and time zone.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys

ROWS = 2_000_000
SLEEP = 0.002
MORSELS = ("1000", "100000", "default")
ZONES = ("UTC", "Pacific/Kiritimati")


def child() -> None:
    import time
    from datetime import date, datetime

    import ibis
    import polars as pl

    def slow(s: pl.Series) -> pl.Series:
        time.sleep(SLEEP)
        return s

    base = pl.LazyFrame({"x": range(ROWS)}).with_columns(
        y=pl.col("x").map_batches(slow, return_dtype=pl.Int64)
    )

    def collect(lf: pl.LazyFrame) -> pl.DataFrame:
        return lf.collect(engine="streaming")

    def distinct(df: pl.DataFrame, *cols: str) -> dict[str, int]:
        return {c: df[c].n_unique() for c in cols}

    out: dict = {
        "polars": pl.__version__,
        "ibis": ibis.__version__,
        "morsel": os.environ.get("POLARS_IDEAL_MORSEL_SIZE", "default"),
        "TZ": os.environ.get("TZ"),
        "python_now": str(datetime.now()),
        "python_today": str(date.today()),
    }

    # A Python literal: evaluated once, when the expression is built.
    lit = collect(base.with_columns(n=pl.lit(datetime.now())))
    out["literal"] = distinct(lit, "n")

    # Polars SQL: NOW() in the select list, in a filter, in a scalar subquery and
    # beside CURRENT_TIMESTAMP and CURRENT_DATE.
    ctx = pl.SQLContext(t=base)
    sql = """
        SELECT y, NOW() AS n, CURRENT_TIMESTAMP AS c, CURRENT_DATE AS d,
               (SELECT NOW()) AS s
        FROM t WHERE NOW() >= CURRENT_TIMESTAMP
    """
    lf = ctx.execute(sql)
    first = collect(lf)
    time.sleep(0.05)
    again = collect(lf)  # the same LazyFrame collected twice
    time.sleep(0.05)
    fresh = collect(ctx.execute(sql))  # the statement planned again
    out["sql"] = {
        "rows": first.height,
        "schema": {k: str(v) for k, v in first.schema.items()},
        "distinct": distinct(first, "n", "c", "d", "s"),
        "n_eq_c_eq_s": bool(((first["n"] == first["c"]) & (first["n"] == first["s"])).all()),
        "now": str(first["n"][0]),
        "today": str(first["d"][0]),
        "recollect_same": first["n"][0] == again["n"][0],
        "replan_same": first["n"][0] == fresh["n"][0],
    }

    # Ibis's Polars backend: two `ibis.now()` reads in one expression, and one
    # in a filter.
    con = ibis.polars.connect()
    t = con.create_table("t", base.collect(engine="streaming").lazy())
    expr = t.mutate(a=ibis.now(), b=ibis.now(), d=ibis.today()).filter(
        lambda r: r.a <= ibis.now()
    )
    res = con.to_polars(expr, engine="streaming") if _takes_engine(con) else con.to_polars(expr)
    out["ibis"] = {
        "rows": res.height,
        "schema": {k: str(res.schema[k]) for k in ("a", "b", "d")},
        "distinct": distinct(res, "a", "b", "d"),
        "a_eq_b": bool((res["a"] == res["b"]).all()),
        "b_minus_a_us": (res["b"][0] - res["a"][0]).total_seconds() * 1e6,
        "compiled": str(con.compile(expr))[:600],
    }
    print(json.dumps(out, default=str))


def _takes_engine(con: object) -> bool:
    import inspect

    return "engine" in inspect.signature(con.to_polars).parameters  # type: ignore[attr-defined]


def main() -> None:
    for zone in ZONES:
        for morsel in MORSELS:
            env = {**os.environ, "TZ": zone}
            env.pop("POLARS_IDEAL_MORSEL_SIZE", None)
            if morsel != "default":
                env["POLARS_IDEAL_MORSEL_SIZE"] = morsel
            if zone != "UTC" and morsel != "default":
                continue  # the zone changes the value, not how many there are
            subprocess.run([sys.executable, __file__, "--child"], env=env, check=True)


if __name__ == "__main__":
    child() if "--child" in sys.argv else main()
