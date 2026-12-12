"""The issue a refusal of DuckDB's SQL names (#3410): a string DuckDB cannot
read is refused as DuckDB raises on it, so no issue lifts it, where Spark's
lift names #3499 (`tests/test_spark_replay.py`)."""

import ibis
import pytest

from sverify.errors import UnsupportedError
from sverify_duckdb.sql import lift_duckdb

SCHEMAS = {"t": ibis.schema({"d": "date", "s": "time"})}


@pytest.mark.parametrize(
    "query",
    [
        "SELECT d FROM t WHERE d = 'not a date'",
        "SELECT CAST('25:00' AS TIME) AS x FROM t",
        "SELECT CAST(' 2024-01-01 ' AS TIMESTAMP) AS x FROM t",
    ],
)
def test_a_string_duckdb_cannot_read_names_no_issue(query: str) -> None:
    with pytest.raises(UnsupportedError, match="cannot read") as e:
        lift_duckdb(query, SCHEMAS)
    assert e.value.issue is None
