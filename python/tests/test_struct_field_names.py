"""A struct column keeps the field names the plan declares on every engine
(#2646): Polars named them `f0`, `f1`, … Nested structs and structs inside
lists keep theirs too."""

import ibis
import pyarrow as pa
import pytest

import sverify as sv
from _engines import PROFILED
from sverify.errors import UnsupportedError
from sverify.plan_json import struct_names

S = pa.struct([("x", pa.int64()), ("y", pa.struct([("z", pa.string())]))])
L = pa.list_(pa.struct([("w", pa.int64()), ("v", pa.string())]))
T = pa.table(
    {
        "a": pa.array([1, 2], pa.int64()),
        "s": pa.array([{"x": 1, "y": {"z": "p"}}, None], S),
        "l": pa.array([[{"w": 1, "v": None}], [None, {"w": 2, "v": "q"}]], L),
        "b": pa.array(["after", "list"]),
    }
)


def names(t: pa.DataType) -> object:
    """The field names of `t`'s structs, nested ones and those in lists too."""
    if pa.types.is_struct(t):
        return [(f.name, names(f.type)) for f in t]
    if pa.types.is_list(t) or pa.types.is_large_list(t):
        return [names(t.value_type)]
    return None


def _queries(t: ibis.Table) -> dict[str, ibis.Table]:
    u = t.select("s", "l", "b")
    return {
        "select": u,
        "filter": t.filter(t.a > 1),
        "union": u.union(u),
        "if": t.select(s=ibis.ifelse(t.a > 1, t.s, t.s), l=t.l, b=t.b),
        "field": t.select(x=t.s.x, z=t.s.y.z, b=t.b),
    }


@pytest.mark.parametrize("engine", PROFILED)
@pytest.mark.parametrize("query", ["select", "filter", "union", "if", "field"])
def test_struct_fields_keep_the_plans_names(engine: str, query: str) -> None:
    con = sv.connect()
    con.put("t", T)
    e = _queries(con.table("t"))[query]
    report = sv.verify(e)
    assert report.verdict == sv.Verdict.PROVED
    try:
        out = report.run(con, engine)
    except UnsupportedError as err:
        if "#94" not in str(err):
            raise
        pytest.skip(f"{engine} writes no struct columns yet (#94)")
    for name in {"s", "l"} & set(out.schema.names):
        assert names(out.schema.field(name).type) == names(T.schema.field(name).type)
    if query == "field":
        assert out.to_pylist() == [
            {"x": 1, "z": "p", "b": "after"},
            {"x": None, "z": None, "b": "list"},
        ]
    else:
        by_b = {r["b"]: r for r in T.select(["b", "s", "l"]).to_pylist()}
        assert all(r == by_b[r["b"]] for r in out.select(["b", "s", "l"]).to_pylist())


def test_names_list_the_fields_of_structs_in_lists_and_maps() -> None:
    """Substrait's `NamedStruct` names every struct field, depth first, those
    inside a list or map too, as the readers count them
    (`_plan_read.nested_names`)."""
    schema = ibis.schema(
        {
            "l": "array<struct<w: int64, v: string>>",
            "m": "map<string, struct<k: int64>>",
            "s": "struct<x: int64, y: struct<z: string>>",
            "b": "string",
        }
    )
    assert struct_names(schema) == ["l", "w", "v", "m", "k", "s", "x", "y", "z", "b"]
