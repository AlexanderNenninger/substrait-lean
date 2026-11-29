"""How many digits DuckDB counts an integer literal at next to a decimal (ruling 296)."""

import duckdb

EXPRS = ["1 - d", "d * (1 - d)", "100 * d", "d - 1.5", "1 - e", "e * 100", "e - 1.5",
         "d * 1", "e * e", "d + 2147483648", "1::INTEGER - d", "1::BIGINT - d"]  # fmt: skip
print("duckdb", duckdb.__version__)
con = duckdb.connect()
con.execute(
    "CREATE TABLE t AS SELECT * FROM (VALUES (12.34::DECIMAL(15,2), 1.50::DECIMAL(5,2)),"
    " ((-9999999999999.99)::DECIMAL(15,2), NULL)) v(d, e)"
)
for e in EXPRS:
    try:
        rows = con.execute(f"SELECT typeof({e}), {e} FROM t").fetchall()
        print(f"{e}: {rows[0][0]} {[r[1] for r in rows]}")
    except duckdb.Error as err:
        print(f"{e}: {type(err).__name__}: {str(err).splitlines()[0][:110]}")
