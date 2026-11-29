"""DuckDB 2.0.1: the zero sign of its own `round(x, d)` and of sverify's rendering
of it (ruling 292, G1 and G3).

Run: python round_digits_zero_sign.py

At ruling 292's inputs (-0.0, 2), (-0.004, 2), (-4.0, -1) and (0.0, 2), and at the
edges: a negative value with an infinite `10^|d|` (d = -1000), -0.0 there, values past
the double range at d = -308, NaN and ±inf. The sign is read with `math.copysign`, and
the native value is compared with a zero template over it, `0.0` where a negative value
rounds to zero (`Lowering.froundToTemplate`), and with `FloatCode.roundTo` as ruled."""

import math

import duckdb

from sverify_duckdb.dialect import DuckDBDialect

CASES = [
    (-0.0, 2),
    (-0.004, 2),
    (-4.0, -1),
    (0.0, 2),
    (0.004, 2),
    (-0.4, 0),
    (-42.0, -1000),
    (-0.0, -1000),
    (42.0, -1000),
    (-1.5e308, -308),
    (1.5e308, -309),
    (-1.5e308, -309),
    (math.nan, 2),
    (math.inf, -1),
    (-math.inf, 2),
    (-5e-324, 300),
]


def show(v: object) -> str:
    if isinstance(v, float):
        return f"{v!r} ({'-' if math.copysign(1.0, v) < 0 else '+'})"
    return repr(v)


def lit(x: float) -> str:
    return f"CAST('{x!r}' AS DOUBLE)"


def main() -> None:
    d = DuckDBDialect(name="DuckDB")
    con = duckdb.connect()
    print("duckdb", duckdb.__version__)
    for x, k in CASES:
        native = con.execute(f"SELECT round({lit(x)}, {k})").fetchone()[0]
        zero = con.execute(
            f"SELECT CASE WHEN {lit(x)} < 0 AND round({lit(x)}, {k}) = 0 THEN 0.0::DOUBLE "
            f"ELSE round({lit(x)}, {k}) END"
        ).fetchone()[0]
        written = con.execute(f"SELECT {d.float_round_to(lit(x), k)}").fetchone()[0]
        seen = f"native {show(native)}, zero template {show(zero)}, written {show(written)}"
        print(f"round({x!r}, {k}): {seen}")


if __name__ == "__main__":
    main()
