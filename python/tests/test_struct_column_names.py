"""A read's `baseSchema.names` lists a struct's fields after the struct's
own name. The readers that want a table's columns take only the top-level
names (#2661): a struct column before a plain one used to shift the plain
one onto the struct's first field."""

from sverify import _user_text, partition

#: `t(s: struct<x: i64, y: struct<z: i64>>, k: i64)`: names are depth first.
BASE = {
    "names": ["s", "x", "y", "z", "k"],
    "struct": {
        "types": [
            {"struct": {"types": [{"i64": {}}, {"struct": {"types": [{"i64": {}}]}}]}},
            {"i64": {}},
        ]
    },
}
READ = {"read": {"baseSchema": BASE, "namedTable": {"names": ["t"]}}}


def _field(i: int) -> dict:
    return {"selection": {"directReference": {"structField": {"field": i}}, "rootReference": {}}}


def test_split_reads_the_tables_columns() -> None:
    plan = {"relations": [{"root": {"input": READ, "names": ["s", "k"]}}]}
    assert partition._columns(plan) == {"t": ["s", "k"]}


def test_user_text_names_the_column_after_a_struct() -> None:
    project = {"project": {"input": READ, "expressions": [_field(1)]}}
    plan = {"relations": [{"root": {"input": project, "names": ["s", "k", "k2"]}}]}
    ((names, reads, _, _),) = _user_text.columns(plan)
    assert names == ["s", "k"]
    assert reads == {1}
