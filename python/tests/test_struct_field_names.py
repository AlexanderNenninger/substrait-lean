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
#: Row 2's struct is NULL, row 3's nested struct is: `relabel` keeps both NULL.
ROWS = [
    {"a": 1, "s": {"x": 1, "y": {"z": "p"}}, "l": [{"w": 1, "v": None}]},
    {"a": 2, "s": None, "l": [None, {"w": 2, "v": "q"}]},
    {"a": 3, "s": {"x": 3, "y": None}, "l": None},
]
T = pa.Table.from_pylist(ROWS, pa.schema([("a", pa.int64()), ("s", S), ("l", L)]))
#: A struct the plan builds: Polars names its fields `f0`, `f1`, nested ones too,
#: so meeting a table's struct goes through `relabel`'s nested path.
BUILT = {"x": 9, "y": {"z": "k"}}


def names(t: pa.DataType) -> object:
    """The field names of `t`'s structs, nested ones and those in lists too."""
    if pa.types.is_struct(t):
        return [(f.name, names(f.type)) for f in t]
    if pa.types.is_list(t) or pa.types.is_large_list(t):
        return [names(t.value_type)]
    return None


def _with(row: dict, **kw: object) -> dict:
    return {"a": row["a"], "s": row["s"], **kw}


def _queries(t: ibis.Table) -> dict[str, tuple[ibis.Table, list[dict]]]:
    """Each query and its exact rows."""
    built = ibis.literal(BUILT, type="struct<x: int64, y: struct<z: string>>")
    u = t.select("a", "s", "l")
    late = t.a > 1
    return {
        "select": (u, ROWS),
        "filter": (t.filter(late), ROWS[1:]),
        "union": (u.union(u), ROWS + ROWS),
        "case": (t.select("a", s=ibis.ifelse(late, t.s, t.s)), [_with(r) for r in ROWS]),
        "case-built-else": (
            t.select("a", s=ibis.ifelse(late, t.s, built)),
            [_with(r, s=r["s"] if r["a"] > 1 else BUILT) for r in ROWS],
        ),
        "case-built-then": (
            t.select("a", s=ibis.ifelse(late, built, t.s)),
            [_with(r, s=BUILT if r["a"] > 1 else r["s"]) for r in ROWS],
        ),
        "union-built": (
            t.select("a", "s").union(t.select("a", s=built)),
            [_with(r) for r in ROWS] + [_with(r, s=BUILT) for r in ROWS],
        ),
        "field": (
            t.select("a", x=t.s.x, z=t.s.y.z),
            [
                {"a": 1, "x": 1, "z": "p"},
                {"a": 2, "x": None, "z": None},
                {"a": 3, "x": 3, "z": None},
            ],
        ),
    }


QUERIES = list(_queries(ibis.table(T.schema, name="t")))


@pytest.mark.parametrize("engine", PROFILED)
@pytest.mark.parametrize("query", QUERIES)
def test_struct_fields_keep_the_plans_names(engine: str, query: str) -> None:
    con = sv.connect()
    con.put("t", T)
    e, rows = _queries(con.table("t"))[query]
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
    assert sorted(out.to_pylist(), key=repr) == sorted(rows, key=repr)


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
