"""DuckDB's `first` and `last` without NULLs (`AggFn.pick`, the writer's
`pick`): `first(v ORDER BY …) FILTER (WHERE v IS NOT NULL)`, against the
reference, which skips NULLs (`Measure.inputs`, D78). DuckDB's own `first`
and `last` keep them (duckdb-list-functions-nulls). The checker's plan skips them
(`AggShimKind.nulls`), but the writer renders that filter as a NULL mask, so its
own filter is what skips them until #2902 (ruling 348)."""

from __future__ import annotations

import json

import ibis
import pyarrow as pa
import pytest

from sverify.engine import connect, plan_json, put_table, run_plan, written_plan
from sverify.testing import inline_tables, lean_rows

T = ibis.table({"k": "int64", "x": "string", "o": "int64"}, name="t")
#: Group 1: NULLs before and after the first value in `o`'s order; 2: only
#: NULLs; 3: one value among NULLs; 4: no NULL.
ROWS = [
    (1, None, 1), (1, "b", 2), (1, None, 3), (1, "c", 4), (1, None, 5),
    (2, None, 1), (2, None, 2),
    (3, None, 1), (3, "z", 2), (3, None, 3),
    (4, "p", 1), (4, "q", 2),
]  # fmt: skip


def lean_and_duckdb(expr: ibis.Expr) -> tuple[list, list]:
    con = connect("duckdb")
    put_table(con, "t", pa.table({c: [r[i] for r in ROWS] for i, c in enumerate("kxo")}))
    plan = written_plan(plan_json(con, expr))
    lean = lean_rows(json.dumps(inline_tables(json.loads(plan), {"t": ROWS})))
    duck = [tuple(r.values()) for r in run_plan(con, plan, "duckdb").to_pylist()]
    return sorted(lean, key=repr), sorted(duck, key=repr)


@pytest.mark.parametrize(
    "build",
    [
        lambda: T.group_by("k").aggregate(f=T.x.first(order_by=T.o), l=T.x.last(order_by=T.o)),
        lambda: T.group_by("k").aggregate(
            f=T.x.first(order_by=T.o.desc()), l=T.x.last(order_by=T.o.desc())
        ),
    ],
    ids=["ascending", "descending"],
)
def test_first_and_last_skip_nulls(build) -> None:
    lean, duck = lean_and_duckdb(build())
    assert duck == lean
    got = {r[0]: r[1:] for r in duck}
    assert got[2] == (None, None)  # only NULLs: NULL, as for no values
    assert got[1] in (("b", "c"), ("c", "b"))  # never a NULL before or after


def test_one_value_among_nulls_without_an_order() -> None:
    lean, duck = lean_and_duckdb(
        T.filter(T.k == 3).group_by("k").aggregate(f=T.x.first(), l=T.x.last())
    )
    assert duck == lean == [(3, "z", "z")]


def test_no_rows_give_null() -> None:
    lean, duck = lean_and_duckdb(T.filter(T.k < 0).aggregate(f=T.x.first(order_by=T.o)))
    assert duck == lean == [(None,)]
