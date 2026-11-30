"""Variances and `STRING_AGG` over a window on Polars (#2540): each distinct
frame's own values, grouped (`Windows.framewise`). A variance is the grouped
`var` of the frame, the algorithm `stat_algo` states (Polars's `rolling_var`
and `var().over` are others: polars-rolling-var, polars-var-over), so it is
compared with DuckDB's within the plan's bound; `STRING_AGG` exactly."""

import math
import random

import ibis
import pyarrow as pa
import pytest

from sverify._unsupported import Unsupported
from sverify.engine import canonical, connect, plan_json, put_table, run_plan, written_plan

pytestmark = pytest.mark.backend("polars")

T = ibis.table({"k": "int64", "i": "int64", "x": "float64", "n": "int64", "s": "string"}, name="t")


def _rows(groups: int = 30, seed: int = 2540) -> pa.Table:
    rng = random.Random(seed)
    cols: dict[str, list] = {"k": [], "i": [], "x": [], "n": [], "s": []}
    for g in range(groups):
        size = rng.choice([1, 2, 3, 5, 9, 40])
        for i in range(size):
            null = rng.random() < 0.15
            cols["k"].append(g)
            cols["i"].append(i)
            cols["x"].append(
                None if null else rng.choice([1e8 + rng.uniform(-1, 1), rng.uniform(-9, 9)])
            )
            cols["n"].append(None if null else rng.randint(-5, 5))
            cols["s"].append(None if null else rng.choice(["a", "bb", "", "é"]))
    types = {"x": pa.float64(), "s": pa.string()}
    return pa.table({c: pa.array(v, types.get(c, pa.int64())) for c, v in cols.items()})


ROWS = _rows()


def both(query) -> tuple[list, list]:
    """DuckDB's rows and Polars's, in `i` order within `k`."""
    con = connect()
    put_table(con, "t", ROWS)
    plan = written_plan(plan_json(con, query.order_by(["k", "i"])))
    return tuple(  # pyrefly: ignore
        [tuple(r.values()) for r in canonical(run_plan(con, plan, e)).to_pylist()]
        for e in ("duckdb", "polars")
    )  # fmt: skip


def close(a, b) -> bool:
    if a is None or b is None:
        return a is None and b is None
    if isinstance(a, float) and isinstance(b, float):
        return (math.isnan(a) and math.isnan(b)) or math.isclose(a, b, rel_tol=1e-6, abs_tol=1e-9)
    return a == b


VARS = {
    "std over the partition": lambda: T.x.std().over(group_by="k"),
    "var_pop, 2 rows before": lambda: T.x.var(how="pop").over(
        ibis.window(group_by="k", order_by="i", preceding=2, following=0)
    ),
    "var_samp of integers, 1 row each side": lambda: T.n.var().over(
        ibis.window(group_by="k", order_by="i", preceding=1, following=1)
    ),
}


@pytest.mark.parametrize("name", VARS)
def test_variances_over_a_frame_are_duckdbs(name):
    duck, got = both(T.mutate(v=VARS[name]()))
    assert len(got) == len(duck)
    assert all(
        close(a, b) for g, d in zip(got, duck, strict=True) for a, b in zip(g, d, strict=True)
    )


@pytest.mark.parametrize("rows", [(-1, 1), (-3, 0)], ids=["one each side", "three before"])
def test_string_agg_over_a_frame_is_duckdbs(rows):
    w = T.s.group_concat(sep="|").over(group_by="k", order_by="i", rows=rows)
    duck, got = both(T.mutate(c=w))
    assert got == duck


@pytest.mark.parametrize(
    "agg",
    [
        lambda w: T.x.var().over(w),
        lambda w: T.s.group_concat(sep="|").over(w),
    ],
    ids=["variance", "string_agg"],
)
@pytest.mark.parametrize("rows", [(None, 0), (0, None)], ids=["from the start", "to the end"])
def test_a_frame_that_grows_with_its_partition_is_refused(agg, rows):
    # Its values are quadratically many: for `STRING_AGG` 14 times the output
    # at 10⁴ rows in one partition.
    con = connect()
    put_table(con, "t", ROWS)
    w = ibis.window(group_by="k", order_by="i", rows=rows)
    plan = written_plan(plan_json(con, T.mutate(v=agg(w))))
    with pytest.raises(Unsupported, match="grows with its partition"):
        run_plan(con, plan, "polars")
