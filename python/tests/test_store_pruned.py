"""#1329, reduction 2: a sealed source keeps only the columns its views and
conditions read (`substrait-check --reads`, `Rel.zeval_prune`); the others are
NULL in the store, and the view is the one over the whole rows."""

import pyarrow as pa
import pytest
from ibis import _

import sverify as sv
from sverify._state import arrow_of
from sverify.errors import PreconditionError
from sverify.io import Changes, StaticSource

ORDERS = pa.table(
    {
        "id": pa.array([1, 2, 3, 4], pa.int64()),
        "customer": pa.array([10, 10, 20, 30], pa.int64()),
        "amount": pa.array([5, 6, 7, 8], pa.int64()),
        "note": pa.array(["a", "b", "c", "d"]),
    }
)
CUSTOMERS = pa.table(
    {
        "customer": pa.array([10, 20, 30], pa.int64()),
        "city": pa.array(["x", "y", "z"]),
        "phone": pa.array(["1", "2", "3"]),
        "email": pa.array(["a@x", "b@y", "c@z"]),
    }
)


@sv.transform(requires={"customers": [sv.unique("customer")]})
def orders_by_city(orders, customers):
    return orders.join(customers, "customer").select("id", "city", "amount")


def _rows(t: pa.Table) -> list[tuple]:
    return sorted(tuple(r.values()) for r in t.select(["id", "city", "amount"]).to_pylist())


@pytest.mark.parametrize("engine", ["duckdb", "polars"])
def test_a_join_keeps_only_the_columns_it_reads(engine):
    if engine != "duckdb":
        pytest.importorskip(f"sverify_{engine}")
    orders = StaticSource(ORDERS, name="orders")
    customers = StaticSource(CUSTOMERS, name="customers")
    node = orders_by_city(orders, customers)
    node.refresh(engine=engine)
    assert node._stage is not None
    pipe = node._stage.pipe
    assert pipe.kept["orders"] == {"id", "customer", "amount"}
    assert pipe.kept["customers"] == {"customer", "city"}
    stored = arrow_of(pipe.inputs["orders"][0])
    # DuckDB's store drops the column; Parquet parts hold it NULL (`Store.prune`).
    assert "note" not in stored.schema.names or stored.column("note").null_count == len(stored)
    assert pipe.con.schema("orders").names == ORDERS.schema.names
    new = pa.table(
        {
            "id": pa.array([5], pa.int64()),
            "customer": pa.array([20], pa.int64()),
            "amount": pa.array([9], pa.int64()),
            "note": pa.array(["e"]),
        }
    )
    orders.apply(Changes(inserts=new, deletes=ORDERS.slice(0, 1)))
    node.refresh(engine=engine)
    want = {(2, "x", 6), (3, "y", 7), (4, "z", 8), (5, "y", 9)}
    assert set(_rows(arrow_of(node._stage.view.state))) == want


@sv.transform(requires={"customers": [sv.unique("customer"), _.phone.notnull()]})
def orders_by_city_with_phones(orders, customers):
    return orders.join(customers, "customer").select("id", "city", "amount")


def test_a_condition_keeps_the_column_it_reads():
    """A `requires` on a column no view reads keeps that column (`_kept_columns`),
    so a batch that breaks it is caught after the first refresh."""
    orders = StaticSource(ORDERS, name="orders")
    customers = StaticSource(CUSTOMERS, name="customers")
    node = orders_by_city_with_phones(orders, customers)
    node.refresh()
    assert node._stage is not None
    assert node._stage.pipe.kept["customers"] == {"customer", "city", "phone"}
    bad = pa.table(
        {
            "customer": pa.array([40], pa.int64()),
            "city": pa.array(["w"]),
            "phone": pa.array([None], pa.string()),
            "email": pa.array(["d@w"]),
        }
    )
    customers.apply(Changes(inserts=bad))
    with pytest.raises(PreconditionError, match="phone"):
        node.refresh()


def test_a_view_added_later_that_reads_a_dropped_column_is_refused():
    """`Pipeline._covers`: the store keeps only what the views before it read."""
    orders = StaticSource(ORDERS, name="orders")
    customers = StaticSource(CUSTOMERS, name="customers")
    node = orders_by_city(orders, customers)
    node.refresh()
    assert node._stage is not None
    pipe = node._stage.pipe
    assert "note" not in pipe.kept["orders"]
    late = pipe.con.table("orders").select("id", "note")
    with pytest.raises(ValueError, match="note"):
        pipe.view("late", late)


@pytest.mark.parametrize("engine", ["duckdb", "polars"])
def test_a_replaced_source_is_diffed_on_its_kept_columns(engine):
    """`StaticSource.replace` makes the refresh diff the new table against the
    store, which DuckDB holds without the columns it does not keep: the change
    has every column of the table, those as NULL (`Pipeline._diff`)."""
    if engine != "duckdb":
        pytest.importorskip(f"sverify_{engine}")
    orders = StaticSource(ORDERS, name="orders")
    node = orders_by_city(orders, StaticSource(CUSTOMERS, name="customers"))
    node.refresh(engine=engine)
    orders.replace(ORDERS.slice(1), 1)
    node.refresh(engine=engine)
    assert node._stage is not None
    want = {(2, "x", 6), (3, "y", 7), (4, "z", 8)}
    assert set(_rows(arrow_of(node._stage.view.state))) == want
