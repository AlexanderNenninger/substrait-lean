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


# --- Variances over a window, edge frames (#2824, W3) -----------------------

NAN, INF = math.nan, math.inf


def _edge(*groups: list) -> pa.Table:
    """Each group's values as the rows of one partition `k`, in `i` order."""
    k = [g for g, vs in enumerate(groups) for _ in vs]
    i = [j for vs in groups for j in range(len(vs))]
    return pa.table(
        {
            "k": pa.array(k, pa.int64()),
            "i": pa.array(i, pa.int64()),
            "x": pa.array([x for vs in groups for x in vs], pa.float64()),
        }
    )


#: A value then NULLs, NaN beside values, finite values, NULLs only.
FINITE = _edge([1.5, None, None], [NAN, 1.0, 2.0], [1.0, 2.0, 4.0], [None, None, None])
#: An infinity beside values, both infinities: a deviation from one is NaN,
#: which the reference raises.
INFINITE = _edge([INF, 1.0, 2.0], [-INF, INF, 3.0])
E = ibis.table({"k": "int64", "i": "int64", "x": "float64"}, name="e")
FRAMES = {
    "one row each side": ibis.window(group_by="k", order_by="i", preceding=1, following=1),
    "the current row": ibis.window(group_by="k", order_by="i", preceding=0, following=0),
    "the next row only": ibis.window(group_by="k", order_by="i", preceding=-1, following=1),
    "the whole partition": ibis.window(group_by="k"),
}  # fmt: skip


def _edge_both(table: pa.Table, query) -> tuple[object, object]:
    """DuckDB's rows and Polars's on `table`, or what each raises."""
    con = connect()
    put_table(con, "e", table)
    plan = written_plan(plan_json(con, query.order_by(["k", "i"])))
    out: list[object] = []
    for e in ("duckdb", "polars"):
        try:
            out.append([tuple(r.values()) for r in canonical(run_plan(con, plan, e)).to_pylist()])
        except Exception as err:  # noqa: BLE001
            out.append(("raised", "NaN" in str(err) or "domain error" in str(err)))
    return out[0], out[1]


@pytest.mark.parametrize("frame", FRAMES)
@pytest.mark.parametrize("how", ["sample", "pop"])
@pytest.mark.parametrize("fn", ["var", "std"])
@pytest.mark.parametrize("table", [FINITE, INFINITE], ids=["finite", "infinite"])
def test_variances_of_edge_frames_are_duckdbs(table, fn, how, frame):
    # A frame of one value (NULL sample variance, zero population variance),
    # of NULLs only, of no row (`following=-1`: past the partition's end), with
    # a NaN, or an infinity, which the reference raises on (both engines do).
    x = getattr(E.x, fn)(how=how)
    duck, got = _edge_both(table, E.mutate(v=x.over(FRAMES[frame])))
    if isinstance(duck, tuple):
        assert got == duck == ("raised", True), (got, duck)
        return
    assert (
        isinstance(got, list) and isinstance(duck, list) and len(got) == len(duck) == table.num_rows
    )
    assert all(
        close(a, b) for g, d in zip(got, duck, strict=True) for a, b in zip(g, d, strict=True)
    ), (got, duck)


def test_a_variance_over_a_frame_with_an_infinity_raises():
    duck, got = _edge_both(INFINITE, E.mutate(v=E.x.var().over(FRAMES["the whole partition"])))
    assert got == duck == ("raised", True)


def test_a_frame_of_only_nulls_or_of_no_row_has_no_variance():
    _, got = _edge_both(FINITE, E.mutate(v=E.x.var().over(FRAMES["the current row"])))
    assert isinstance(got, list)
    # Group 0 is a value, then two NULLs: a NULL's own frame holds no value. A
    # frame of one value has no sample variance. Group 3 is NULLs only.
    assert [r[3] for r in got] == [None] * 12
    _, got = _edge_both(FINITE, E.mutate(v=E.x.var().over(FRAMES["the next row only"])))
    assert isinstance(got, list)
    # Group 2's last row has no next row: an empty frame.
    assert got[8][3] is None
    _, got = _edge_both(FINITE, E.mutate(v=E.x.var(how="pop").over(FRAMES["the current row"])))
    assert isinstance(got, list)
    assert [r[3] for r in got[:3]] == [0.0, None, None] and got[3][3] != got[3][3]
