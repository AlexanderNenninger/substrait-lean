"""Probe how each engine compares double keys at its relational boundaries (ruling 289, I1).

Maintainer tooling (`sverify_dev`): not in the wheel, and not part of sverify's
API. The facts `duckdb-float-keys`, `polars-join-float-keys` and
`spark-float-keys` cite it.

Each pair `(a, b)` of `KEYS` (both zeros, and NaNs of either sign, with a
payload and signalling) is put at each boundary: an inner, left, semi and anti
join of `[a]` with `[b]` on `k = k`, a `GROUP BY`, a `DISTINCT` and a window
`PARTITION BY` over `[a, b]`. `True` means the two are one key there. A
`GROUP BY`'s and `DISTINCT`'s keys are also read back as bits, to show which
member an engine keeps, and each engine's input is read back to show that it
got the bits it was given.

    python -m sverify_dev.probe_float_keys [--spark]

prints one JSON object: per engine (Polars in memory and streaming), per
boundary, the pairs that are one key. `--spark` adds Spark's local session (a
JVM, Java 17 or 21; about half a minute).
"""

from __future__ import annotations

import argparse
import itertools
import json
import struct
import sys
from typing import Any

#: The keys, by their bits: both zeros, a quiet NaN of each sign, a quiet NaN
#: with a payload and a signalling one.
KEYS: dict[str, int] = {
    "0.0": 0x0000000000000000,
    "-0.0": 0x8000000000000000,
    "nan": 0x7FF8000000000000,
    "-nan": 0xFFF8000000000000,
    "nan_payload": 0x7FF8000000000001,
    "snan": 0x7FF0000000000001,
}
BOUNDARIES = ("inner", "left", "semi", "anti", "group_by", "distinct", "partition_by")
PAIRS = list(itertools.combinations_with_replacement(KEYS, 2))


def as_float(bits: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", bits))[0]


def as_bits(x: float) -> str:
    return f"0x{struct.unpack('<Q', struct.pack('<d', x))[0]:016X}"


def arrow_keys(names: list[str]) -> Any:
    """The keys as a `float64` Arrow array with exactly their bits."""
    import numpy as np
    import pyarrow as pa

    return pa.array(np.array([KEYS[n] for n in names], dtype=np.uint64).view(np.float64))


def summary(one: dict[str, dict[tuple[str, str], bool]], keys: dict[str, list[str]],
            seen: list[str]) -> dict[str, Any]:  # fmt: skip
    """Per boundary, the pairs of distinct names that are one key, and whether
    each name is one key with itself; the kept keys' bits; the input's bits."""
    out: dict[str, Any] = {}
    for b, pairs in one.items():
        out[b] = {
            "one_key": sorted(f"{x} ~ {y}" for (x, y), same in pairs.items() if same and x != y),
            "self_unequal": sorted(x for (x, y), same in pairs.items() if x == y and not same),
        }
    out["kept_bits"] = keys
    out["input_bits"] = seen
    return out


# --- DuckDB and Spark: SQL ---------------------------------------------------------------

SQL = {
    "inner": "SELECT count(*) FROM l JOIN r ON l.k = r.k",
    "left": "SELECT count(r.id) FROM l LEFT JOIN r ON l.k = r.k",
    "semi": "SELECT count(*) FROM l {semi} r ON l.k = r.k",
    "anti": "SELECT count(*) FROM l {anti} r ON l.k = r.k",
    "group_by": "SELECT count(*) FROM (SELECT k FROM t GROUP BY k)",
    "distinct": "SELECT count(*) FROM (SELECT DISTINCT k FROM t)",
    "partition_by": "SELECT max(c) FROM (SELECT count(*) OVER (PARTITION BY k) AS c FROM t)",
}


def one_key(boundary: str, n: int) -> bool:
    """Do the two keys meet as one, from the query's count?"""
    if boundary in ("inner", "left", "semi"):
        return n == 1
    if boundary == "anti":
        return n == 0
    if boundary in ("group_by", "distinct"):
        return n == 1
    return n == 2  # partition_by: the window counts both rows


def duckdb_keys() -> dict[str, Any]:
    import duckdb
    import pyarrow as pa

    con = duckdb.connect()
    one: dict[str, dict[tuple[str, str], bool]] = {b: {} for b in BOUNDARIES}
    kept: dict[str, list[str]] = {}
    for a, b in PAIRS:
        con.register("l", pa.table({"id": [1], "k": arrow_keys([a])}))
        con.register("r", pa.table({"id": [2], "k": arrow_keys([b])}))
        con.register("t", pa.table({"id": [1, 2], "k": arrow_keys([a, b])}))
        for bd in BOUNDARIES:
            q = SQL[bd].format(semi="SEMI JOIN", anti="ANTI JOIN")
            one[bd][(a, b)] = one_key(bd, con.execute(q).fetchall()[0][0])
        if a != b:
            got = con.sql("SELECT k FROM t GROUP BY k").to_arrow_table().column("k").to_pylist()
            kept[f"group_by {a}, {b}"] = sorted(as_bits(x) for x in got)
    seen = con.sql("SELECT k FROM t").to_arrow_table().column("k").to_pylist()
    return summary(one, kept, [as_bits(x) for x in seen])


def spark_keys() -> dict[str, Any]:
    from pyspark.sql import SparkSession
    from pyspark.sql.types import LongType, StructField, StructType

    spark = SparkSession.builder.master("local[1]").getOrCreate()
    schema = StructType([StructField("id", LongType()), StructField("bits", LongType())])

    def table(name: str, ids: list[int], names: list[str]) -> None:
        # The bits go in as integers and become doubles in the JVM, so no
        # Python float is pickled on the way.
        rows = [
            (i, struct.unpack("<q", struct.pack("<Q", KEYS[n]))[0])
            for i, n in zip(ids, names, strict=True)
        ]
        df = spark.createDataFrame(rows, schema)
        df.selectExpr(
            "id", "reflect('java.lang.Double', 'longBitsToDouble', bits) AS k"
        ).selectExpr("id", "CAST(k AS DOUBLE) AS k").createOrReplaceTempView(name)

    bits = "hex(reflect('java.lang.Double', 'doubleToRawLongBits', k))"
    one: dict[str, dict[tuple[str, str], bool]] = {b: {} for b in BOUNDARIES}
    kept: dict[str, list[str]] = {}
    for a, b in PAIRS:
        table("l", [1], [a])
        table("r", [2], [b])
        table("t", [1, 2], [a, b])
        for bd in BOUNDARIES:
            q = SQL[bd].format(semi="LEFT SEMI JOIN", anti="LEFT ANTI JOIN")
            one[bd][(a, b)] = one_key(bd, spark.sql(q).collect()[0][0])
        if a != b:
            got = spark.sql(f"SELECT {bits} AS b FROM t GROUP BY k").collect()
            kept[f"group_by {a}, {b}"] = sorted(r["b"] for r in got)
    seen = [r["b"] for r in spark.sql(f"SELECT {bits} AS b FROM t").collect()]
    spark.stop()
    return summary(one, kept, seen)


# --- Polars --------------------------------------------------------------------------------


def polars_keys(streaming: bool) -> dict[str, Any]:
    import polars as pl

    def frame(ids: list[int], names: list[str]) -> pl.LazyFrame:
        import pyarrow as pa

        return pl.DataFrame(pa.table({"id": ids, "k": arrow_keys(names)})).lazy()

    def run(lf: pl.LazyFrame) -> pl.DataFrame:
        return lf.collect(engine="streaming") if streaming else lf.collect()

    one: dict[str, dict[tuple[str, str], bool]] = {b: {} for b in BOUNDARIES}
    kept: dict[str, list[str]] = {}
    for a, b in PAIRS:
        lf, rf, tf = frame([1], [a]), frame([2], [b]), frame([1, 2], [a, b])
        one["inner"][(a, b)] = run(lf.join(rf, on="k", how="inner")).height == 1
        left = run(lf.join(rf, on="k", how="left"))
        one["left"][(a, b)] = left["id_right"].null_count() == 0
        one["semi"][(a, b)] = run(lf.join(rf, on="k", how="semi")).height == 1
        one["anti"][(a, b)] = run(lf.join(rf, on="k", how="anti")).height == 0
        groups = run(tf.group_by("k").agg(pl.len()))
        one["group_by"][(a, b)] = groups.height == 1
        one["distinct"][(a, b)] = run(tf.unique("k")).height == 1
        part = run(tf.with_columns(c=pl.len().over("k")))
        one["partition_by"][(a, b)] = part["c"].max() == 2
        if a != b:
            kept[f"group_by {a}, {b}"] = sorted(as_bits(x) for x in groups["k"].to_list())
    seen = [as_bits(x) for x in run(frame([1, 2], ["nan_payload", "snan"]))["k"].to_list()]
    return summary(one, kept, seen)


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--spark", action="store_true", help="also probe a local Spark session")
    parser.add_argument("--only-spark", action="store_true", help="probe Spark alone")
    args = parser.parse_args(argv)
    found: dict[str, Any] = {"keys": {n: f"0x{b:016X}" for n, b in KEYS.items()}}
    if not args.only_spark:
        import duckdb
        import polars

        versions = found.setdefault("versions", {})
        for module in (duckdb, polars):
            versions[module.__name__] = module.__version__
        found["duckdb"] = duckdb_keys()
        found["polars"] = polars_keys(streaming=False)
        found["polars_streaming"] = polars_keys(streaming=True)
    if args.spark or args.only_spark:
        import pyspark

        found.setdefault("versions", {})["spark"] = pyspark.__version__
        found["spark"] = spark_keys()
    json.dump(found, sys.stdout, indent=2)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
