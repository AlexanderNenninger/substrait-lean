"""`QUANTILE_CONT` on Polars against the reference's allowed set (ruling 319, #2824).

The writer's continuous-quantile translation (#2863) is a named exception:
how it finds the neighbours is trusted, and the correction between them is
proved (`Shim.quant_diff_guard`). These cases cover n = 1, 2, 3 and 50, q = 0
and 1, a whole and a fractional (n−1)q, ties, NULLs, both zeros and NaN as
neighbours, and a group a `FILTER` empties, grouped and ungrouped
(`sverify_dev.quantile_cont`)."""

import pytest

from sverify.engine import connect, plan_json, put_table, run_plan, written_plan
from sverify_dev import quantile_cont as qc

pytestmark = pytest.mark.backend("polars")


def _rows(query) -> list[dict]:
    con = connect()
    put_table(con, "t", qc.table())
    return run_plan(con, written_plan(plan_json(con, query)), "polars").to_pylist()


@pytest.mark.parametrize("q", sorted({c.q for c in qc.CASES}))
def test_grouped(q):
    got = {r["k"]: r for r in _rows(qc.grouped(q))}
    for k, c in enumerate(qc.CASES):
        if c.q == q:
            assert qc.allowed(c.xs, c.q, got[k]["v"]), (c.name, got[k]["v"])
            assert got[k]["e"] is None, c.name


@pytest.mark.parametrize("k", range(len(qc.CASES)), ids=[c.name for c in qc.CASES])
def test_ungrouped(k):
    c = qc.CASES[k]
    (row,) = _rows(qc.ungrouped(k, c.q))
    assert qc.allowed(c.xs, c.q, row["v"]), (c.name, row["v"])
    assert row["e"] is None, c.name
