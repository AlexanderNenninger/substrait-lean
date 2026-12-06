"""`QUANTILE_DISC` and `MODE` on Spark (#2540): the value at `⌈n·q⌉` of the
sorted values, taken in integers (`percentile_disc` reads them as doubles,
spark-quantile), and `mode(v, true)`, of the most frequent values the
smallest (spark-first-last), against DuckDB's."""

import datetime as dt
import random

import ibis
import pyarrow as pa
import pytest

from sverify._unsupported import Unsupported
from sverify.engine import canonical, connect, plan_json, put_table, run_plan, written_plan

pytestmark = pytest.mark.backend("spark")

SPECIAL = [float("nan"), 0.0, -0.0, float("inf"), -float("inf"), 1.0, -1.0, 2.5, 1e308, -1e308]


def _rows(seed: int = 2540) -> pa.Table:
    rng = random.Random(seed)
    k, i, x, s, d = [], [], [], [], []
    for g in range(60):
        for _ in range(rng.choice([0, 1, 2, 3, 5, 8, 13])):
            k.append(g)
            null = rng.random() < 0.1
            i.append(None if null else rng.choice([2**62 + 1, 2**62 + 3, -4, 0, 3, 3]))
            x.append(None if null else rng.choice(SPECIAL))
            s.append(None if null else rng.choice(["a", "b", "B", "", "é", "ab"]))
            d.append(None if null else dt.date(2020, 1, rng.randint(1, 4)))
    k += [60]  # a group without values
    i, x, s, d = i + [None], x + [None], s + [None], d + [None]
    return pa.table({"k": pa.array(k, pa.int64()), "i": pa.array(i, pa.int64()),
                     "x": pa.array(x, pa.float64()), "s": pa.array(s, pa.string()),
                     "d": pa.array(d, pa.date32())})  # fmt: skip


ROWS = _rows()
T = ibis.table({"k": "int64", "i": "int64", "x": "float64", "s": "string", "d": "date"}, name="t")


@pytest.fixture(scope="module")
def spark():
    from spark_session import session

    return session()


def both(spark, query) -> tuple[list, list]:
    """DuckDB's rows and Spark's, each value as the model compares it: one
    zero (`canonical`), and one NaN, equal to itself."""
    con = connect()
    put_table(con, "t", ROWS)
    plan = written_plan(plan_json(con, query))
    return tuple(  # pyrefly: ignore
        [tuple("NaN" if v != v else v for v in r.values())
         for r in canonical(run_plan(con, plan, e)).to_pylist()]
        for e in ("duckdb", spark)
    )  # fmt: skip


@pytest.mark.parametrize("c", ["i", "x", "s", "d"])
def test_mode_is_the_smallest_most_frequent_value(spark, c):
    duck, got = both(spark, T.group_by("k").aggregate(m=T[c].mode()).order_by("k"))
    assert got == duck


def test_mode_of_an_expression(spark):
    duck, got = both(spark, T.group_by("k").aggregate(m=(T.i % 3).mode()).order_by("k"))
    assert got == duck


@pytest.mark.parametrize("q", ["0", "0.001", "0.25", "0.333", "0.5", "0.75", "0.999", "1"])
def test_quantile_disc_is_the_value_at_n_q(spark, q):
    sql = (
        f"SELECT k, quantile_disc(i, {q}) AS qi, quantile_disc(x, {q}) AS qx, "
        f"quantile_disc(s, {q}) AS qs, quantile_disc(d, {q}) AS qd FROM t GROUP BY k ORDER BY k"
    )
    duck, got = both(spark, sql)
    assert got == duck


def test_integers_past_two_to_the_53_stay_exact(spark):
    # `percentile_disc` would read 2^62 + 1 as a double, 2^62.
    _, got = both(spark, "SELECT quantile_disc(i, 1) AS q FROM t WHERE i > 0")
    assert got == [(2**62 + 3,)]


def test_mode_sorted_by_another_column_is_refused(spark):
    con = connect()
    put_table(con, "t", ROWS)
    plan = written_plan(plan_json(con, "SELECT mode(i ORDER BY x) AS m FROM t"))
    with pytest.raises(Unsupported, match="sorted by anything but its own value"):
        run_plan(con, plan, spark)


@pytest.mark.parametrize("q", ["0", "0.5", "1"])
def test_quantile_disc_of_a_group_a_filter_empties_is_null(spark, q):
    """A group with values, none of which the `FILTER` keeps, has none (#2824, ruling 369)."""
    sql = (
        f"SELECT k, quantile_disc(i, {q}) FILTER (WHERE k % 2 = 0 AND i > 0) AS qi, "
        f"quantile_disc(x, {q}) FILTER (WHERE k % 2 = 0 AND i > 0) AS qx "
        "FROM t GROUP BY k ORDER BY k"
    )
    duck, got = both(spark, sql)
    assert got == duck
    assert any(r[1] is None and r[2] is None for r in got)
    assert any(r[1] is not None for r in got)


def test_mode_sorted_descending_is_refused(spark):
    con = connect()
    put_table(con, "t", ROWS)
    plan = written_plan(plan_json(con, "SELECT mode(i ORDER BY i DESC) AS m FROM t"))
    with pytest.raises(Unsupported, match="sorted by anything but its own value"):
        run_plan(con, plan, spark)
