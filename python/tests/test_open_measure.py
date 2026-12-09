"""PROVED covers every result the reference allows (ruling 377, #3099): in a
plan with an open measure (`QUANTILE_CONT`, `MEDIAN`), a postcondition is
proved only where it is `allowed`, and a key not at all."""

from __future__ import annotations

import sverify as sv
from sverify.cli._explain import CODES

_T = {"t": {"g": "INTEGER NOT NULL", "x": "DOUBLE NOT NULL"}}
_REQ = {"t": ["x >= 0", "x <= 0.1"]}


def test_a_postcondition_on_a_quantile_is_not_proved() -> None:
    """The audit's repro: proved on the evaluator's interpolation, while a
    run may give any double between the two neighbours."""
    r = sv.verify(
        "SELECT g, quantile_cont(x, 0.3) AS q FROM t GROUP BY g",
        tables=_T,
        requires=_REQ,
        ensures=["q <= 0.1 OR q IS NULL", sv.unique("g")],
        counterexamples=0,
    )
    assert r.verdict == sv.Verdict.UNPROVED
    for c in r.ensures:
        assert not c.proved and c.reason == "open_measure"
        assert "`quantile_cont(x)`" in c.why
    assert "open_measure" in CODES


def test_a_key_beside_a_median_is_not_proved() -> None:
    r = sv.verify(
        "SELECT g, median(x) AS m FROM t GROUP BY g",
        tables=_T,
        requires=_REQ,
        ensures=[sv.unique("g")],
        counterexamples=0,
    )
    (key,) = r.ensures
    assert r.verdict == sv.Verdict.UNPROVED and key.reason == "open_measure"
    assert "`median(x)`" in key.why


def test_a_plan_without_an_open_measure_keeps_its_proof() -> None:
    r = sv.verify(
        "SELECT g, sum(x) AS s, avg(x) AS a FROM t GROUP BY g",
        tables=_T,
        requires=_REQ,
        ensures=["s >= 0", sv.unique("g")],
        counterexamples=0,
    )
    assert r.verdict != sv.Verdict.UNPROVED
    assert all(c.proved for c in r.ensures)
