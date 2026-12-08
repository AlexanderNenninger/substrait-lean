"""Where the writer reads a frame more than once and matches the reads by row
position, both reads see the same rows. Under `rows="multiset"` the joins keep
no order, so reading a numbered input twice numbered its rows differently, and
a proved run gave another table's values (chains of three left joins).

Each plan runs through `Report.run` on Polars and is compared with DuckDB."""

from collections import Counter

import ibis
import pyarrow as pa
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

import sverify as sv


def tables(con, bits: int, joins: int) -> list:
    """`joins + 1` tables over `2**bits` keys, table `i` without the keys whose
    bit `joins - i` is set: every combination of matched and unmatched."""
    out = []
    for i in range(joins + 1):
        keys = [x for x in range(1 << bits) if not x >> (joins - i) & 1]
        values = [i * 10**6 + k for k in keys]
        con.put(f"t{i}", pa.table({"k": keys, f"v{i}": values}))
        out.append(con.table(f"t{i}"))
    return out


def chain(ts: list, hows: list[str], residual: bool = False) -> ibis.Table:
    """The tables joined on `k` one after another, each join of its kind. With
    `residual`, the condition has a part that is no key, which every pair meets."""
    out = ts[0]
    for i, (how, right) in enumerate(zip(hows, ts[1:], strict=True), 1):
        on = [out.k == right.k]
        if residual:
            on.append(out.v0 < right[f"v{i}"])
        keep = [out[c] for c in out.columns]
        if how == "left":
            out = out.left_join(right, on).select(*keep, right[f"v{i}"])
        elif how == "inner":
            out = out.inner_join(right, on).select(*keep, right[f"v{i}"])
        else:
            out = out.semi_join(right, on) if how == "semi" else out.anti_join(right, on)
    return out


def bag(t: pa.Table) -> Counter:
    return Counter(tuple(r.values()) for r in t.to_pylist())


def agrees(con, query: ibis.Table) -> None:
    want = bag(query.to_pyarrow())
    report = sv.verify(query)
    for _ in range(3):
        assert bag(report.run(con, "polars")) == want


@pytest.mark.parametrize("residual", [False, True], ids=["keys", "residual"])
@pytest.mark.parametrize("joins", [1, 2, 3, 4])
def test_chained_left_joins(joins: int, residual: bool) -> None:
    con = sv.connect()
    agrees(con, chain(tables(con, 6, joins), ["left"] * joins, residual))


@pytest.mark.parametrize("residual", [False, True], ids=["keys", "residual"])
@pytest.mark.parametrize("last", ["semi", "anti"])
def test_a_semi_join_over_left_joins(last: str, residual: bool) -> None:
    con = sv.connect()
    agrees(con, chain(tables(con, 6, 4), ["left", "left", "left", last], residual))


@settings(max_examples=40, deadline=None)
@given(
    hows=st.lists(st.sampled_from(["left", "inner", "semi", "anti"]), min_size=1, max_size=4),
    residual=st.booleans(),
    bits=st.integers(1, 6),
)
def test_any_chain_of_joins(hows: list[str], residual: bool, bits: int) -> None:
    con = sv.connect()
    agrees(con, chain(tables(con, bits, len(hows)), hows, residual))


@pytest.mark.parametrize("joins", [0, 3])
@pytest.mark.parametrize("stacked", [False, True], ids=["one_node", "stacked"])
def test_framewise_windows_read_their_own_rows(joins: int, stacked: bool) -> None:
    """A `STRING_AGG` window reads its frames' values by position. Over rows that
    all tie, a frame that ends at the current row still ends with its value."""
    con = sv.connect()
    ts = tables(con, 6, max(joins, 1))
    base = chain(ts[: joins + 1], ["left"] * joins)
    t = base.mutate(s=base.v0.cast("string"), tie=ibis.literal(1))

    def agg(over: ibis.Table, n: int) -> ibis.Column:
        window = ibis.window(order_by="tie", preceding=n, following=0)
        return over.s.group_concat().over(window)

    names = [f"o{n}" for n in range(4)]
    if stacked:
        query = t
        for n, name in enumerate(names):
            query = query.mutate(**{name: agg(query, n)})
    else:
        query = t.mutate(**{name: agg(t, n) for n, name in enumerate(names)})
    report = sv.verify(query)
    for _ in range(3):
        out = report.run(con, "polars").to_pydict()
        for name in names:
            assert all(v.endswith(s) for v, s in zip(out[name], out["s"], strict=True))
