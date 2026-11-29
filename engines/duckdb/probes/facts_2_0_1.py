"""DuckDB 2.0.1 checks of the facts whose evidence held no SQL (#2824's 2.0.1 sweep).

Run: python facts_2_0_1.py

Each check runs its SQL on an in-process DuckDB, prints what it gave and whether that is
what the fact states. The facts cite these SQL texts with their results.
"""

import math
import random

import duckdb

con = duckdb.connect()


def run(sql: str):
    try:
        return con.sql(sql).fetchall()
    except duckdb.Error as e:
        return f"{type(e).__name__}: {str(e).splitlines()[0]}"


CHECKS = {
    "duckdb-F1": [
        (
            "SELECT 7 / 2, -7 / 2, 7 // 2, -7 // 2, typeof(7 / 2), typeof(7 // 2)",
            [(3.5, -3.5, 3, -3, "DOUBLE", "INTEGER")],
        ),
    ],
    "duckdb-F3": [
        (
            "SELECT typeof(1), typeof(2147483647), typeof(2147483648), "
            "typeof(9223372036854775807), typeof(9223372036854775808)",
            [("INTEGER", "INTEGER", "BIGINT", "BIGINT", "HUGEINT")],
        ),
    ],
    "duckdb-R1-min": [
        ("SELECT abs((-9223372036854775808)::BIGINT)", "OutOfRangeException"),
        ("SELECT (-9223372036854775808)::BIGINT // -1", "OutOfRangeException"),
    ],
    "duckdb-R12": [
        ("SELECT typeof(1.5::FLOAT), 'inf'::FLOAT, 3.4028234663852886e38::FLOAT", None),
        ("SELECT 1e308::FLOAT", "ConversionException"),
    ],
    "duckdb-R8": [
        ("SELECT 300::INTEGER::TINYINT", "ConversionException"),
        (
            "SELECT TRY_CAST(300 AS TINYINT), TRY_CAST(-129 AS TINYINT), TRY_CAST(127 AS TINYINT)",
            [(None, None, 127)],
        ),
    ],
    "duckdb-float-math-double": [
        (
            "SELECT typeof(sqrt(2::FLOAT)), typeof(sin(1::FLOAT)), typeof(ln(2::FLOAT)), "
            "typeof(round(2.5::FLOAT)), sqrt(2::FLOAT) = sqrt(2::DOUBLE)",
            [("DOUBLE", "DOUBLE", "DOUBLE", "FLOAT", True)],
        ),
    ],
}


def ieee() -> tuple[str, str, bool]:
    """`+`, `-`, `*`, `/` of doubles are IEEE's, rounded to nearest, ties to even."""
    rng = random.Random(7)
    pairs = [(rng.uniform(-1e6, 1e6), rng.uniform(-1e6, 1e6)) for _ in range(3000)]
    pairs += [(0.1, 0.2), (1e308, 1e308), (-0.0, 1.0), (1.0, 3.0), (2.0**53, 1.0)]
    con.execute("CREATE OR REPLACE TABLE p(a DOUBLE, b DOUBLE)")
    con.executemany("INSERT INTO p VALUES (?, ?)", pairs)
    sql = "SELECT a, b, a + b, a - b, a * b, a / b FROM p"
    got = con.sql(sql).fetchall()
    off = 0
    for a, b, s, d, m, q in got:
        want = (a + b, a - b, a * b, a / b)
        off += any(
            not (x == y or (math.isnan(x) and math.isnan(y)))
            for x, y in zip((s, d, m, q), want, strict=True)
        )
    return sql, f"{len(got)} pairs, {off} off Python's IEEE doubles", off == 0


def kahan() -> tuple[str, str, bool]:
    """`fsum` at 2.0.1: Neumaier's summation (classic Kahan gives 0.0 here)."""
    sql = "SELECT fsum(x), sum(x) FROM (VALUES (1e100), (1.0), (-1e100)) t(x)"
    got = run(sql)
    return sql, repr(got), got == [(1.0, 0.0)]


def hugeint_to_double() -> tuple[str, str, bool]:
    """HUGEINT and DECIMAL(38, 0) to DOUBLE: correctly rounded at 2.0.1."""
    rng = random.Random(3)
    xs = [rng.randint(-(10**30), 10**30) for _ in range(2000)]
    xs += [rng.randint(-(2**70), 2**70) for _ in range(2000)]
    xs += [-55927220547740261, -9223372036854776833]
    con.execute("CREATE OR REPLACE TABLE h(x HUGEINT, s VARCHAR)")
    con.executemany("INSERT INTO h VALUES (?::HUGEINT, ?)", [(str(x), str(x)) for x in xs])
    sql = "SELECT s, CAST(x AS DOUBLE), CAST(CAST(x AS DECIMAL(38, 0)) AS DOUBLE) FROM h"
    got = con.sql(sql).fetchall()
    off = sum(1 for s, a, b in got if a != float(int(s)) or b != float(int(s)))
    return sql, f"{len(got)} values, {off} off the correctly rounded double", off == 0


def main() -> None:
    print("duckdb", duckdb.__version__)
    for fact, checks in CHECKS.items():
        for sql, want in checks:
            got = run(sql)
            if want is None:
                ok = not isinstance(got, str)
            elif isinstance(want, str):
                ok = isinstance(got, str) and got.startswith(want)
            else:
                ok = got == want
            print(f"{fact}\t{'ok' if ok else 'DIFFERS'}\t{sql}\t{got}")
    for fact, check in (
        ("duckdb-float-ieee", ieee),
        ("duckdb-kahan-sum", kahan),
        ("duckdb-ulp-casts", hugeint_to_double),
    ):
        sql, got, ok = check()
        print(f"{fact}\t{'ok' if ok else 'DIFFERS'}\t{sql}\t{got}")


if __name__ == "__main__":
    main()
