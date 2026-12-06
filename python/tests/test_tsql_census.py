"""The T-SQL census (`sverify_dev.tsql_census`, #3016): parse only, no network."""

from __future__ import annotations

import json

from _repo import ROOT, needs_repo
from sverify_dev import tsql_census


def test_the_items_are_the_warehouse_sql_files(tmp_path):
    for rel in ("Warehouse/Core/A.sql", "Lakehouse/Sales/B.sql", "Warehouse/Core/notes.yml"):
        (tmp_path / rel).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / rel).write_text("select 1")
    assert [name for name, _ in tsql_census.items(tmp_path)] == ["Warehouse/Core/A.sql"]


def test_the_census_counts_constructs_and_lists_what_doesnt_parse():
    found = tsql_census.census(
        [
            ("a", "declare @held int = -1;\nselect [x], foo([y]) from [s].[t] where x % 2 = 0"),
            ("b", "select (("),
        ]
    )
    assert found["items"] == 2 and found["statements"] == 2
    assert list(found["unparsed"]) == ["b"]
    assert found["constructs"]["Declare"] == 1 and found["constructs"]["Mod"] == 1
    assert found["constructs"]["FOO()"] == 1


@needs_repo
def test_the_committed_census_is_well_formed():
    census = json.loads((ROOT / "engines" / "fabric" / "census.json").read_text())
    assert census["sqlglot"] and census["sources"]
    for source in census["sources"].values():
        assert source["items"] >= len(source["unparsed"])
        assert all(n > 0 for n in source["constructs"].values())
