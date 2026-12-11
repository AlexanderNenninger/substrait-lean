"""The query catalogue (`catalogue/`) is well-formed and its claims hold.

Every query is probed again exactly as `python -m sverify_dev.catalogue --write`
recorded it in its ledger, `catalogue/status.json`, one part at a time
(`catalogue.PARTS`):

- `status`: compiled, checked by `substrait-check`, and, when verified, run as
  written by Lean on Polars and DuckDB over the synthetic tables (with the
  results compared) and written as Snowflake SQL;
- `sql`: read as DuckDB SQL through `sv.sql` under each semantics, verified and
  routed to DuckDB (`sverify_dev.sql_census`);
- each public engine: the route's pin (`sverify_dev.route_pins.pin`), by
  default and with each rerun required. The Spark one runs under
  `backend("spark")`.

A change in coverage, in the lift, in the routes, in an engine or in the
catalogue shows up here as a part that no longer matches; regenerate with
`--write` and review the diff.
"""

import json
import re

import pytest

from sverify_dev import catalogue as cat
from sverify_dev import sql_census

if not cat.ROOT.is_dir():
    # An installed wheel (as the Wheels workflow tests it) has no repository.
    pytest.skip("the catalogue lives in the repository, not in the wheel", allow_module_level=True)

QUERIES = cat.load_queries()
FEATURES = cat.load_features()
SCHEMAS = cat.load_schemas()
PITFALLS = cat.load_pitfalls()
STATUS = json.loads((cat.ROOT / "status.json").read_text())


def test_well_formed():
    assert cat.validate(QUERIES, FEATURES, SCHEMAS, PITFALLS) == []
    assert len(QUERIES) >= 60


def test_pitfall_quirks_are_entries():
    """Each pitfall's `quirks` names an entry of catalogue/backend_semantics.py."""
    notebook = (cat.ROOT / "backend_semantics.py").read_text()
    entries = set(re.findall(r'^ {8}E\(\n {12}"(\w+)",', notebook, re.M))
    unknown = {q for p in PITFALLS.values() for q in p.get("quirks", [])} - entries
    assert not unknown


def test_annotations_agree_with_probes():
    """Lean support in features.toml matches what the probes found: no verified
    query needs an unsupported feature, and every failure points at a feature
    the query lists as not (fully) supported."""
    assert sorted(STATUS) == sorted(q.id for q in QUERIES)
    assert cat.consistency(QUERIES, FEATURES, STATUS) == []


def test_tables_generate():
    """`--write-tables` works on this branch. Whether INDEX.md and FINDINGS.md
    are current is not checked here: the `Generated files` workflow rewrites
    them on `main`, so feature branches leave them alone."""
    assert cat.index(QUERIES, FEATURES, STATUS)
    findings = (cat.ROOT / "FINDINGS.md").read_text()
    cat.with_stats(findings, cat.stats(QUERIES, FEATURES, STATUS, PITFALLS))


def test_census_table():
    """`sql_census --table` reads the ledger."""
    assert "Refusals under" in sql_census.table(sql_census.results())


def test_some_queries_run_everywhere():
    """The catalogue exercises the engines, not only the checker."""
    everywhere = [
        q.id
        for q in QUERIES
        if all(cat.runs_on(STATUS[q.id], e) for e in ("native", "polars", "duckdb", "snowflake"))
    ]
    assert len(everywhere) >= 10


@pytest.fixture(scope="module")
def con():
    from sverify.engine import connect

    return connect()


def _marks(name: str) -> list[pytest.MarkDecorator]:
    """The probe and the SQL census run engines and lifts: slow. A route is
    cheap once the query is verified; Spark's needs its backend."""
    if name in ("status", "sql"):
        return [pytest.mark.slow]
    return [pytest.mark.backend(name)] if name == "spark" else []


@pytest.mark.parametrize("name", [pytest.param(n, marks=_marks(n)) for n in cat.PARTS])
@pytest.mark.parametrize("query", QUERIES, ids=lambda q: q.id)
def test_ledger_holds(con, query, name):
    got = cat.part(con, query, SCHEMAS, name)
    assert got == cat.recorded(STATUS[query.id], name)
    if name != "status" or cat.native_differs(query):
        return
    # Where a pitfall makes DuckDB's own answer differ, the engines differ
    # from it rightly (they run the plan Lean checked).
    for engine, result in cat.effective(got).get("engines", {}).items():
        assert result != "differs", f"{engine} disagrees with DuckDB's own rows"
