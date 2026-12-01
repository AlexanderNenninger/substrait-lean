"""Ruling 339 (D79): a sink written before an integer literal counted at its own
digits recomputes once, and keeps its stored column type: the node's narrower
decimal casts up into it (`_sink.kept_schema`)."""

import warnings
from decimal import Decimal as D

import pyarrow as pa
import pytest

import sverify as sv
from sverify.io import Changes, StaticSource

ROWS = pa.table(
    {
        "id": pa.array([1, 2], pa.int64()),
        "d": pa.array([D("0.05"), D("0.10")], pa.decimal128(15, 2)),
    }
)
MORE = pa.table({"id": pa.array([3], pa.int64()), "d": pa.array([D("0.25")], pa.decimal128(15, 2))})


@sv.transform()
def net_before(t):
    """The plan as the reference typed it before D79: `1 - d` at 22 digits."""
    return t.select("id", x=(1 - t.d).cast("decimal(22, 2)"))


@sv.transform()
def net(t):
    return t.select("id", x=1 - t.d)


def _sink(kind: str, tmp_path):
    if kind == "delta":
        pytest.importorskip("deltalake")
        from deltalake import DeltaTable

        from sverify.io import DeltaSink

        uri = str(tmp_path / "net")
        return lambda: DeltaSink(uri, name="net"), lambda: pa.table(
            DeltaTable(uri).to_pyarrow_table()
        )
    pytest.importorskip("pyiceberg")
    from pyiceberg.catalog.sql import SqlCatalog

    from sverify.io import IcebergSink

    warnings.filterwarnings("ignore", module="pyiceberg")
    cat = SqlCatalog("test", uri=f"sqlite:///{tmp_path}/catalog.db", warehouse=f"file://{tmp_path}")
    cat.create_namespace("db")
    return lambda: IcebergSink(cat, "db.net"), lambda: cat.load_table("db.net").scan().to_arrow()


@pytest.mark.parametrize("kind", ["delta", "iceberg"])
def test_a_sink_keeps_its_wider_decimal_through_the_recompute(kind, tmp_path):
    sink, read = _sink(kind, tmp_path)
    src = StaticSource(ROWS, name="t")
    net_before(src).write(sink()).refresh()
    stored = net(src).write(sink())
    report = str(stored.refresh())
    assert "the plan changed" in report and "overwrite" in report
    src.apply(Changes(inserts=MORE))
    assert "overwrite" not in str(stored.refresh())
    table = read()
    assert table.schema.field("x").type == pa.decimal128(22, 2)
    got = sorted((r["id"], r["x"]) for r in table.to_pylist())
    assert got == [(1, D("0.95")), (2, D("0.90")), (3, D("0.75"))]


def test_a_new_sink_takes_the_narrower_type(tmp_path):
    pytest.importorskip("deltalake")
    sink, read = _sink("delta", tmp_path)
    net(StaticSource(ROWS, name="t")).write(sink()).refresh()
    assert read().schema.field("x").type == pa.decimal128(16, 2)
