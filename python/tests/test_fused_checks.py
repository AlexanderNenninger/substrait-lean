"""A table's row conditions run as one plan that counts the rows breaking each
(ruling 379, #3263). The count is the one the condition gets alone, a raise
falls back to one check per condition, and a writer that refuses refuses the
check."""

from __future__ import annotations

import pyarrow as pa
import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st
from ibis import _

import sverify as sv
from sverify import report as report_module
from sverify.conditions import MaxRows, Unique
from sverify.errors import UnsupportedError
from sverify.report import violation_counts

#: Conditions of one table `t(x, y)`: Ibis and SQL, with NULL results, and
#: `10 // x`, which raises on `x = 0`.
POOL = [
    _.x > 0,
    _.x.isnull() | (_.x < 5),
    (_.y + _.x) >= 0,
    _.y.isnull(),
    "x > 1",
    "x <> 0 AND 10 // x > 1",
    "10 // x > 1",
    "y IS NULL OR y < 3",
    Unique(("x",)),
    MaxRows(3),
]
INTS = st.one_of(st.none(), st.integers(-3, 6))


@pytest.fixture(params=["duckdb", "polars", "spark"])
def engine(request: pytest.FixtureRequest) -> str:
    if request.param != "duckdb":
        pytest.importorskip("pyspark" if request.param == "spark" else request.param)
    return request.param


def _table(engine: str, xs: list[int | None], ys: list[int | None]):
    con = sv.connect("polars" if engine == "polars" else None)
    con.put("t", pa.table({"x": pa.array(xs, pa.int64()), "y": pa.array(ys, pa.int64())}))
    return con.table("t")


@settings(
    max_examples=25,
    deadline=None,
    suppress_health_check=[HealthCheck.function_scoped_fixture, HealthCheck.too_slow],
)
@given(
    rows=st.lists(st.tuples(INTS, INTS), max_size=8),
    pick=st.lists(st.integers(0, len(POOL) - 1), min_size=1, max_size=5, unique=True),
)
def test_the_fused_count_is_the_separate_one(engine, rows, pick):
    """Per condition, the fused and the separate check give the same count and
    both raise or neither does, on empty tables and NULL results too."""
    table = _table(engine, [r[0] for r in rows], [r[1] for r in rows])
    conds = [POOL[i] for i in pick]
    fused = violation_counts(table, conds, engine)
    for c, (got_c, n, error) in zip(conds, fused, strict=True):
        ((_c, n1, error1),) = violation_counts(table, [c], engine)
        assert got_c is c
        assert (n, error is None) == (n1, error1 is None)


def test_a_raising_condition_does_not_hide_the_others(engine):
    """The fused plan raises, so each condition runs alone: the one that raises
    names its error, the others keep their counts."""
    table = _table(engine, [0, 2, 5], [1, 1, 1])
    out = violation_counts(table, ["x > 1", "10 // x > 1", _.x > 2], engine)
    assert (out[0][1], out[2][1]) == (1, 2)
    assert out[1][2] is not None


def test_one_plan_serves_all_the_row_conditions(engine, monkeypatch):
    runs: list[int] = []
    real = report_module._run_conditions

    def spy(con, table, conds, on):
        runs.append(len(conds))
        out = real(con, table, conds, on)
        assert out.num_rows == 1
        return out

    monkeypatch.setattr(report_module, "_run_conditions", spy)
    violation_counts(_table(engine, [1, 2], [3, 4]), ["x > 1", "y > 1", "x < 9"], engine)
    assert runs == [3]


def test_a_condition_the_writer_refuses_refuses_the_check_not_the_fusion():
    """`%` of doubles is refused on Polars (#1270): the check is refused with
    the writer's message, not run without the condition."""
    con = sv.connect("polars")
    con.put("f", pa.table({"x": [1.0, 3.0]}))
    with pytest.raises(UnsupportedError) as e:
        violation_counts(con.table("f"), [(_.x % 2.0) >= 0.0], "polars")
    print("REFUSAL:", e.value)
