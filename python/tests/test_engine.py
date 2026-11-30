"""`sverify.engine`: what `verify` reads of its inputs."""

from __future__ import annotations


def test_verify_reads_input_columns_as_a_table_made_from_them_does() -> None:
    """`verify` holds no connection, but its plan reads each input as one
    would (a `timestamp` is `timestamp(6)`, #1485)."""
    import ibis

    from sverify.contracts import _as_arrow_gives
    from sverify.engine import connect, plan_json

    schema = ibis.schema({"k": "!int64", "ts": "timestamp", "d": "decimal(10, 2)"})
    con = connect()
    con.create("t", schema)
    mine = _as_arrow_gives({"t": schema})
    held = ibis.table(mine["t"], name="t")
    assert held.schema() == con.table("t").schema()
    for q in (lambda t: t.select("ts", "d"), lambda t: t.filter(t.k > 0).select(x=t.ts)):
        assert plan_json(con, q(held)) == plan_json(con, q(con.table("t")))


def test_engine_plan_skips_the_checker_only_where_the_shims_write_nothing():
    """`engine_plan` asks the checker only for an engine whose table leaves the
    reference's choice at an option the aggregate shims decide (`_shims_open`,
    #2902). Where it doesn't ask, the checker's engine plan is the written plan, so
    the skip changes no SQL; where it asks, the shims write something."""
    import json

    import ibis

    from sverify.engine import _shims_open, run_checker, stated_plan, written_plan
    from sverify.ibis_substrait import to_substrait_json

    t = ibis.table({"k": "int64", "x": "int64"}, name="t")
    plan = to_substrait_json(t.aggregate(s=t.x.sum()))
    for engine in ("duckdb", "polars", "spark"):
        code, out, err = run_checker(
            ("--write-engine",), json.dumps({"engine": engine, "plan": json.loads(plan)})
        )
        assert code == 0, err
        same = json.loads(out) == json.loads(written_plan(stated_plan(plan)))
        assert same != _shims_open(engine), engine
