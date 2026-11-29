"""DuckDB's named renderings (ruling 314, #2824): each writer hook that composes
DuckDB's functions for one model function, run on DuckDB against the reference
over that function's edge classes. `Lowering.duckdbRenderings` names them and
`docs/trusted-base.md` lists them; a failure here is a bug in the rendering."""

from __future__ import annotations

import json
import math

import ibis
import pyarrow as pa
import pytest

from sverify._lean_eval import inline_tables, lean_values
from sverify.engine import connect, put_table, run_plan, written_plan
from sverify.ibis_substrait import to_substrait

T = ibis.table({"g": "int64", "x": "float64", "y": "float64"}, name="t")

#: `BinFn.pair`'s edge classes, one group each: complete pairs only; a NULL in `x`, in
#: `y` and in both beside complete pairs; one complete pair; no complete pair. The values
#: are small integers, so every covariance and correlation is exact.
PAIR_ROWS = [
    (0, 1.0, 2.0), (0, 2.0, 4.0), (0, 3.0, 7.0),
    (1, 1.0, 2.0), (1, None, 5.0), (1, 2.0, 4.0), (1, 3.0, 7.0),
    (2, 1.0, 2.0), (2, 4.0, None), (2, 2.0, 4.0), (2, 3.0, 7.0),
    (3, None, None), (3, 1.0, 2.0), (3, 2.0, 4.0), (3, 3.0, 7.0),
    (4, 5.0, 1.0), (4, None, 3.0),
    (5, None, 1.0), (5, 2.0, None), (5, None, None),
]  # fmt: skip


def _same(a: object, b: object) -> bool:
    if isinstance(a, float) and isinstance(b, float):
        return a == b or (math.isnan(a) and math.isnan(b)) or abs(a - b) <= 5e-7
    return a == b


def _agree(expr: ibis.Table) -> None:
    """DuckDB's rows of `expr` over `PAIR_ROWS` are the reference's (`Rel.eval`)."""
    con = connect()
    put_table(con, "t", pa.table(dict(zip("gxy", zip(*PAIR_ROWS, strict=True), strict=True)),
                                 schema=pa.schema([("g", pa.int64()), ("x", pa.float64()),
                                                   ("y", pa.float64())])))  # fmt: skip
    plan = written_plan(json.dumps(to_substrait(expr)))
    got = sorted(tuple(r.values()) for r in run_plan(con, plan, "duckdb").to_pylist())
    want = sorted(lean_values(json.dumps(inline_tables(json.loads(plan), {"t": PAIR_ROWS}))))
    assert len(got) == len(want)
    for r, w in zip(got, want, strict=True):
        assert all(_same(a, b) for a, b in zip(r, w, strict=True)), (r, w)


@pytest.mark.parametrize(
    "agg",
    [lambda t: t.x.cov(t.y, how="sample"), lambda t: t.x.cov(t.y, how="pop"),
     lambda t: t.x.corr(t.y)],
    ids=["covar_samp", "covar_pop", "corr"],
)  # fmt: skip
def test_pair_skips_a_row_with_a_null_on_either_side(agg):
    """`pair` (`Dialect.pair`) is NULL where either double is, so the covariance and the
    correlation read the complete pairs only: a group of one complete pair has no sample
    covariance, a group of none no value at all."""
    _agree(T.group_by("g").aggregate(v=agg(T)))


def _pair(a: float | None, b: float | None) -> list[float] | None:
    """`BinFn.pair`, as `core/Sverify/Core/Expr.lean` states it: NULL if either is."""
    return None if a is None or b is None else [a, b]


@pytest.mark.parametrize("a", [None, 1.5, -0.0, math.inf, math.nan])
@pytest.mark.parametrize("b", [None, 2.0, 0.0, -math.inf])
def test_pair_is_the_models_pair(a, b):
    """The rendering of `pair` alone is the model's: NULL when either double is, else
    the two. DuckDB's own covariances skip a row with a NULL on either side too, so
    the aggregate test above holds without the guard; this one does not."""
    import duckdb

    from sverify_duckdb.dialect import DUCKDB

    sql = f"SELECT {DUCKDB.pair('a', 'b')} FROM (SELECT ?::DOUBLE AS a, ?::DOUBLE AS b)"
    got = duckdb.connect().execute(sql, [a, b]).fetchall()[0][0]
    want = _pair(a, b)
    if want is None:
        assert got is None
    else:
        assert got is not None and all(_same(x, y) for x, y in zip(got, want, strict=True))
