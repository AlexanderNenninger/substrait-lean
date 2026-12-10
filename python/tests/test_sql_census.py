"""The SQL census (`catalogue/sql.json`) holds as recorded.

Each catalogue query, as DuckDB SQL through `sv.sql` under both semantics, is
lifted, verified and routed to DuckDB again exactly as
`python -m sverify_dev.sql_census --write` recorded it: where it stops and
why, or its verdict, unproved postconditions, open options and route. A
change to the lift, the checker or the routes that moves a query shows up
here; regenerate with `--write` and review the diff.
"""

import json

import pytest

from sverify_dev import sql_census as sc

if not sc.RESULTS.is_file():
    # An installed wheel (as the Wheels workflow tests it) has no repository.
    pytest.skip("the census lives in the repository, not in the wheel", allow_module_level=True)

QUERIES = sc.queries()
RESULTS = json.loads(sc.RESULTS.read_text())


def test_well_formed():
    assert sorted(RESULTS) == sorted(q.id for q in QUERIES)
    for res in RESULTS.values():
        assert res["sql"] in ("own", "ibis")
        assert set(res) == {"sql", *sc.SEMANTICS}
    assert "Refusals under" in sc.table(RESULTS)


@pytest.mark.slow
@pytest.mark.parametrize("query", QUERIES, ids=lambda q: q.id)
def test_outcome_holds(query):
    assert sc.census_query(query, sc.cat.load_schemas()) == RESULTS[query.id]
