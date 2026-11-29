"""An incremental view's plans run without the ordinal that keeps Lean's row
order where its lens doesn't read the order (ruling 300 Q4, #2759), as
`Report.run` does: its state is a bag. A `rows="sequence"` lens keeps it, and
so do open choices (a `LIMIT` or a window over ties), whose earlier runs the
state and the audit's recomputation read only through the ordinal."""

import ibis
import pytest
from ibis import _

import sverify as sv
from _pipelines import connect_with
from sverify import incremental
from sverify.incremental import IncrementalView, Pipeline
from sverify.io import Changes
from sverify_dev.examples import PIPELINES, orders

pytestmark = pytest.mark.backend("duckdb")

CUSTOMERS = [("ada", "paris"), ("bob", "rome")]


def _spy(monkeypatch) -> list:
    """The `rows` each of the views' runs hands `_run_plan`."""
    seen: list = []
    real = incremental._run_plan

    def spy(*args, **kw):
        seen.append(kw.get("rows"))
        return real(*args, **kw)

    monkeypatch.setattr(incremental, "_run_plan", spy)
    return seen


@pytest.mark.parametrize("engine", ["duckdb", "polars"])
def test_a_join_view_runs_without_the_ordinal(engine, monkeypatch):
    seen = _spy(monkeypatch)
    con = connect_with([(1, "ada", 30), (2, "bob", 5)], CUSTOMERS)
    view = IncrementalView(con, PIPELINES["inner_join"], "v", engine)
    assert view.lens_rows == "multiset"
    view.apply({"orders": Changes(inserts=[(3, "ada", 7)], deletes=[(2, "bob", 5)])})
    view.apply({"customers": Changes(inserts=[("cy", "oslo")])})
    assert view.rows() == view.recompute()
    assert seen and set(seen) == {"multiset"}


def test_a_sequence_lens_keeps_the_ordinal():
    @sv.transform(ensures=[sv.equivalent(rows="sequence")])
    def big(orders):
        return orders.filter(orders.amount > 10)

    con = connect_with([(1, "ada", 30), (2, "bob", 5)], CUSTOMERS)
    assert IncrementalView(con, big(con.table("orders")), "v").lens_rows == "sequence"

    @sv.transform()
    def big_any(orders):
        return orders.filter(orders.amount > 10)

    assert IncrementalView(con, big_any(con.table("orders")), "w").lens_rows == "multiset"


def test_open_choices_keep_the_ordinal():
    """A `LIMIT` over ties is recomputed and diffed in a pipeline; its state
    holds an earlier run's choice of rows, which the audit compares with."""
    con = connect_with([(1, "ada", 30), (2, "ada", 30), (3, "bob", 5)], CUSTOMERS)
    pipe = Pipeline(con)
    top = pipe.view("top", orders.order_by(_.amount.desc()).limit(1))
    assert top.lens_rows == "sequence"
    window = pipe.view(
        "ranked",
        orders.mutate(n=ibis.row_number().over(group_by="customer", order_by="amount")),
    )
    assert window.lens_rows == "sequence"
    # A whole partition's sum has one result.
    total = pipe.view("total", orders.mutate(s=orders.amount.sum().over(group_by="customer")))
    assert total.lens_rows == "multiset"
