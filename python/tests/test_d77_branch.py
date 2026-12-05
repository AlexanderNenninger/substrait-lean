"""The report names each plan's branch of D77 per engine (#2987, ruling 342 B3): `"i"`, the
run over the engine's approximate table, where the checker's `Engine.branchB` holds, or
`"ii"`, the earlier statement, with the reasons a plan stays there."""

from __future__ import annotations

import ibis

import sverify

T = ibis.table({"k": "int64", "x": "int64"}, name="t")


def branches(query: ibis.Table) -> dict[str, dict]:
    got = sverify.verify(query)._d77_branch
    assert got is not None
    return got


def test_every_engine_has_a_branch() -> None:
    got = branches(T.select("k", "x"))
    assert set(got) == {"duckdb", "polars", "spark"}
    for b in got.values():
        assert b["branch"] in ("i", "ii")
        assert (b["branch"] == "i") == (b["reasons"] == [])


def test_a_plain_projection_takes_branch_i_on_duckdb_and_polars() -> None:
    got = branches(T.select("k", "x"))
    assert got["duckdb"]["branch"] == got["polars"]["branch"] == "i"


def test_spark_waits_on_s6() -> None:
    branch = branches(T.select("k"))["spark"]
    assert branch["branch"] == "ii"
    assert any("S6" in r for r in branch["reasons"])


def test_distinct_stays_on_branch_ii() -> None:
    branch = branches(T.select("k").distinct())["duckdb"]
    assert branch["branch"] == "ii"
    assert "DISTINCT or UNNEST" in branch["reasons"]
