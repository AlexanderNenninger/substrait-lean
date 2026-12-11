"""The lift names its output columns as DuckDB does (#3116): names resolve
without case, and each output column keeps the case of its definition, a
table's column or an alias as written."""

import duckdb
import ibis
import pytest

import sverify as sv
from sverify_duckdb.sql import lift_duckdb as lift

pytestmark = pytest.mark.backend("duckdb")

HITS = {"hits": ibis.schema({"RegionID": "int64", "UserID": "int64"})}

QUERIES = [
    # The ClickBench query as Ibis compiles it (catalogue clickbench-q09).
    'SELECT * FROM (SELECT "t0"."RegionID", COUNT(*) AS "c", COUNT(DISTINCT "t0"."UserID")'
    ' AS "u" FROM "hits" AS "t0" GROUP BY 1) AS "t1" ORDER BY "t1"."u" DESC LIMIT 10',
    "SELECT regionid FROM hits",
    "SELECT * FROM hits",
    'SELECT RegionID AS "RID", count(*) AS C FROM hits GROUP BY 1',
    "WITH t AS (SELECT RegionID AS Foo FROM hits) SELECT foo FROM t",
    "SELECT t.* FROM (SELECT UserID AS Who FROM hits) t",
    "SELECT regionid FROM hits UNION ALL SELECT userid FROM hits",
    "SELECT * FROM (VALUES (1, 2)) AS v(A, b)",
    # A CTE's column list: `qualify` writes it as `col0 AS x` (sql_export/cte_names.test).
    "WITH r0(x) AS MATERIALIZED (VALUES (1)), r1(y) AS MATERIALIZED (VALUES (2))"
    " SELECT x, y FROM r0, r1",
    "WITH lhs(i, j) AS (VALUES (100, 10)), rhs(p, q) AS (VALUES (100, 10))"
    " SELECT lhs.*, rhs.* FROM lhs, rhs",
]


@pytest.mark.parametrize("query", QUERIES)
def test_names_are_duckdbs(query):
    con = duckdb.connect()
    con.execute('CREATE TABLE hits ("RegionID" BIGINT, "UserID" BIGINT)')
    duckdbs = [d[0] for d in con.execute(query).description]
    assert [*lift(query, HITS, "duckdb").schema] == duckdbs


def test_a_contract_names_the_column_as_written():
    table = sv.sql(QUERIES[0], tables={"hits": ibis.table(HITS["hits"], name="hits")})
    report = sv.verify(table, ensures=[sv.unique("RegionID")], counterexamples=0)
    assert not report.errors
    assert [c.label for c in report.unproved] == []
