"""Delta and Iceberg tables with constraints, read as facts: the corpus of
`sverify_dev.table_constraints` run again and compared with its ledger,
`table_constraints.json`.

Each case builds a small table shaped after a public dataset (NYC taxi
trips, TPC-H, card payments) in a temporary directory and records how a
transform's preconditions were established. The `wrong` cases are tables
whose files break their own metadata: they pin today's behaviour, and each
names its bug, so a fix changes the ledger."""

from __future__ import annotations

import json

import pytest

from _repo import needs_repo

pytest.importorskip("deltalake")
pytest.importorskip("pyiceberg")

pytestmark = [needs_repo, pytest.mark.filterwarnings("ignore")]


def _module():
    from sverify_dev import table_constraints

    return table_constraints


def _keys(attr: str) -> list[str]:
    try:
        return list(getattr(_module(), attr))
    except ImportError:
        return []


@pytest.fixture(scope="module")
def ledger():
    return json.loads(_module().LEDGER.read_text())


@pytest.mark.parametrize("key", _keys("CASES"))
def test_a_table_reads_as_the_ledger_says(key: str, ledger) -> None:
    assert _module().entry(key) == ledger["cases"][key]


@pytest.mark.parametrize("name", _keys("EXPRESSIONS"))
def test_a_check_expression_is_stored_and_read_as_the_ledger_says(name: str, ledger) -> None:
    m = _module()
    assert m._stable(name, m.expression(name, m.EXPRESSIONS[name])) == ledger["expressions"][name]


def test_a_check_on_null_is_read_as_delta_rs_enforces_it(ledger) -> None:
    found = _module().null_under_check()
    assert found == ledger["null under check"]
    # The reading is sound only while the writer refuses the NULL row.
    assert found["delta-rs, a NULL amount"].startswith("refuses")


def test_metadata_that_contradicts_itself_proves_nothing(ledger) -> None:
    """Ruling 380 (#3121): a NOT NULL reading beside a NULL count leaves
    every precondition to the data (T2), and the audit checks what the
    metadata proved (T3). Every case the corpus found wrong is caught."""
    cases = ledger["cases"]
    for key in (
        "delta/payments_check_violated",
        "delta/taxi_not_null_violated",
        "iceberg/tpch_orders_required_violated",
    ):
        assert cases[key]["outcome"] == "caught", key
        assert "metadata contradicts itself" in cases[key]["raised"], key
    stats = cases["delta/taxi_stats_violated"]
    assert stats["audit"].startswith("AuditError: 1 row(s) of trips violate"), stats["audit"]


def test_the_ledger_is_whole(ledger) -> None:
    """Every wrong outcome names its bug, every bug is still wrong, every
    unread expression waits on something, and the summary counts them."""
    m = _module()
    assert set(ledger["cases"]) == set(m.CASES)
    assert set(ledger["expressions"]) == set(m.EXPRESSIONS)
    for key, c in ledger["cases"].items():
        assert (c["outcome"] == "wrong") == ("bug" in c), key
        assert c.get("bug") in (None, *m.BUGS), key
    for name, e in ledger["expressions"].items():
        if e.get("read") is False:
            assert e["waits on"], name
    outcomes = [c["outcome"] for c in ledger["cases"].values()]
    assert {k: v for k, v in ledger["summary"].items() if k.startswith("cases ")} == {
        f"cases {o}": outcomes.count(o) for o in set(outcomes)
    }
