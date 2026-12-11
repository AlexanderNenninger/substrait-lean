"""Under `semantics="duckdb"` an option without a basis unproves only the
conditions it reaches (#3175, ruling 384).

DuckDB's `array_agg` keeps NULLs (`agg_nulls = KEEP`), the reference drops
them, and no basis covers the difference. The option moves the list column
alone: a condition on the group column keeps its proof, one on the list
column names `agg_nulls`, and a node that lets the list column choose the
rows (a filter, an `UNNEST`, a top-N, a group key) takes every proof below it.
"""

from __future__ import annotations

import warnings

import pytest

import sverify as sv

TABLES = {"t": {"g": "INTEGER", "x": "INTEGER"}}
REQUIRES = {"t": ["g IS NOT NULL"]}
LISTS = "SELECT g, array_agg(x) AS xs FROM t GROUP BY g"


def _ensures(sql: str, ensures: list, semantics: str = "duckdb") -> list:
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        return sv.verify(
            sql,
            tables=TABLES,
            requires=REQUIRES,
            ensures=ensures,
            semantics=semantics,
            counterexamples=0,
        ).ensures


@pytest.mark.parametrize("ensure", ["g IS NOT NULL", sv.unique("g")], ids=["not_null", "unique"])
def test_a_condition_away_from_the_list_keeps_its_proof(ensure):
    """#3175's repro: neither reads `xs`."""
    for semantics in ("portable", "duckdb"):
        [c] = _ensures(LISTS, [ensure], semantics)
        assert c.proved, (semantics, c.reason)


def test_a_condition_on_the_list_names_the_option():
    """A condition the reference proves of `xs`. (`xs IS NOT NULL` is no such
    condition: a group whose `x` are all NULL gets a NULL list.)"""
    ensure = "coalesce(len(xs), 0) >= 0"
    [portable] = _ensures(LISTS, [ensure], "portable")
    [duck] = _ensures(LISTS, [ensure])
    assert portable.proved
    assert not duck.proved and duck.reason == "profile_open"
    assert duck._profile_open == ("agg_nulls",)


@pytest.mark.parametrize(
    "sql",
    [
        f"SELECT g FROM ({LISTS}) s WHERE xs IS NOT NULL",
        f"SELECT g, unnest(xs) AS v FROM ({LISTS}) s",
        f"SELECT g, xs FROM ({LISTS}) s ORDER BY xs LIMIT 3",
    ],
    ids=["filter", "unnest", "top_n"],
)
def test_the_list_choosing_rows_unproves_every_condition(sql):
    [portable] = _ensures(sql, ["g IS NOT NULL"], "portable")
    [duck] = _ensures(sql, ["g IS NOT NULL"])
    assert portable.proved
    assert not duck.proved and duck._profile_open == ("agg_nulls",)


def test_a_sort_without_a_fetch_keeps_the_rows():
    [c] = _ensures(f"SELECT g, xs FROM ({LISTS}) s ORDER BY xs", ["g IS NOT NULL"])
    assert c.proved


def test_a_key_on_the_list_is_unproved():
    sql = f"SELECT xs, count(*) AS n FROM ({LISTS}) s GROUP BY xs"
    [portable] = _ensures(sql, [sv.unique("xs")], "portable")
    [duck] = _ensures(sql, [sv.unique("xs")])
    assert portable.proved
    assert not duck.proved and duck._profile_open == ("agg_nulls",)
