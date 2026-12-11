"""Contracts as users write them (`sverify_dev.user_contracts`): the checks of
published Soda Core, Great Expectations, Pandera and ODCS suites, stated as
`requires` and `ensures`, give what the ledger `user_contracts.json`
records, and none of them is wrong on data."""

from __future__ import annotations

import json
from typing import Any

import pytest

from _repo import needs_repo

pytestmark = needs_repo


def _module() -> Any:
    from sverify_dev import user_contracts

    return user_contracts


def _ledger() -> dict[str, Any]:
    return json.loads(_module().LEDGER.read_text(encoding="utf-8"))


def _checks() -> list[Any]:
    """The checks; none outside the repository (`needs_repo`)."""
    try:
        from sverify_dev import user_contracts
    except ImportError:
        return []
    return list(user_contracts._checks())


def _odcs() -> list[Any]:
    try:
        from sverify_dev import user_contracts
    except ImportError:
        return []
    return user_contracts.odcs_files()


def test_each_check_is_quoted_from_its_source_and_in_the_ledger() -> None:
    m = _module()
    checks = m.checks()
    assert [c.id for c in checks] == list(_ledger()["checks"])
    for c in checks:
        assert (m.CORPUS / c.source).with_name("SOURCE").is_file(), c.source
        assert (m.CORPUS / c.source).with_name("LICENSE").is_file(), c.source


@pytest.mark.parametrize("check", _checks(), ids=lambda c: c.id)
def test_a_check_runs_as_the_ledger_says(check: Any) -> None:
    """Its verdicts in each form, and its run on data, match the ledger."""
    assert _module().entry(check) == _ledger()["checks"][check.id]


@pytest.mark.parametrize("path", _odcs(), ids=lambda p: p.name)
def test_an_odcs_contract_reads_as_the_ledger_says(path: Any) -> None:
    assert _module().odcs_entry(path) == _ledger()["odcs"][path.name]


def test_a_rule_read_silently_is_a_bug_or_by_design() -> None:
    """A rule `odcs.read` neither reads nor lists names the issue to file
    (`bug`) or why it is the vendor's own (`design`)."""
    for name, r in _ledger()["odcs"].items():
        if "not listed" in r:
            assert r["not listed"].get("bug") or r["not listed"].get("design"), name


def test_the_summary_counts_the_ledger() -> None:
    ledger = _ledger()
    assert _module().summarize(ledger["checks"], ledger["odcs"]) == ledger["summary"]


def test_no_check_is_wrong_on_data() -> None:
    """Every translated check in `requires` refuses rows that break it, and
    every gap names the feature it waits on."""
    for cid, r in _ledger()["checks"].items():
        assert "wrong" not in r["outcome"], cid
        for form, run in r.get("forms", {}).items():
            assert not run["data"].startswith("bad rows"), (cid, form)
        if r["outcome"] == "cannot express":
            assert r["gaps"], cid


def test_every_dataset_kind_the_ledger_names_is_in_sverifys_table() -> None:
    """#3197: a check on a dataset as a whole is refused with its kind, from
    `sv.DATASET_KINDS`, the table every reader names its refusal from. The
    ledger records the kind of each such check and unread ODCS rule; each is
    in the table, and the corpus has a check of every kind in it."""
    import sverify as sv

    ledger = _ledger()
    seen: set[str] = set()
    for cid, r in ledger["checks"].items():
        gaps = r.get("gaps", [])
        want = [code for code, k in sv.DATASET_KINDS.items() if k.name in gaps]
        assert r.get("kinds", []) == want, cid
        seen |= set(want)
    for name, r in ledger["odcs"].items():
        for obj in r.get("objects", {}).values():
            for u in obj["unread"]:
                if "kind" in u:
                    k = sv.DATASET_KINDS[u["kind"]]
                    assert k.refusal() in u["reason"], (name, u)
                    seen.add(u["kind"])
    assert seen == set(sv.DATASET_KINDS)


def test_a_false_precondition_among_callables_is_checked() -> None:
    """#3087: lambdas or closures of one factory sharing a label are
    refused, and a false named closure among true conditions is checked on
    a bound table, by `report.run` and on a Delta table whose metadata
    discharges the true ones."""
    pytest.importorskip("deltalake")
    fresh = _module().mixed()
    assert fresh == _ledger()["mixed requires (#3087)"]
    for name, runs in fresh.items():
        if name == "true conditions only":
            assert {runs[w] for w in ("bound table", "report.run", "delta")} == {"ran"}
            continue
        for where in ("bound table", "report.run", "delta"):
            assert runs[where].startswith(("refused: ValueError", "checked: PreconditionError")), (
                name,
                where,
            )
