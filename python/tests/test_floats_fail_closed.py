"""An observation of exact doubles is met only where an engine's verdict says
so: an answer whose engines section is missing or empty fails closed (#3099)."""

from __future__ import annotations

from dataclasses import replace

import ibis
from ibis import _

import sverify as sv
from sverify import routes


def _exact_doubles() -> sv.Report:
    t = ibis.table({"x": "float64"}, name="t")
    return sv.verify(
        t.select(y=t.x * 2.0),
        requires={"t": [_.x.between(0, 1)]},
        ensures=[_.y >= 0, sv.equivalent(floats="exact")],
        counterexamples=0,
    )


def _with_engines(report: sv.Report, engines: dict | None) -> sv.Report:
    out = replace(report, _engines=engines)
    out._floats_on = routes.floats_on(out)
    return out


def test_an_empty_engines_section_fails_closed() -> None:
    report = _exact_doubles()
    for engines in ({}, None):
        broken = _with_engines(report, engines)
        assert broken.floats_unmet is not None
        assert "the checker gave no verdict on duckdb" in broken.floats_unmet
        assert broken.verdict == sv.Verdict.UNPROVED


def test_an_engine_missing_from_the_section_is_not_judged_met() -> None:
    report = _exact_doubles()
    engines = dict(report._engines or {})
    assert "duckdb" in engines
    only = _with_engines(report, {"duckdb": engines["duckdb"]})
    assert only._floats_on["duckdb"] == report._floats_on["duckdb"]
    assert set(only._floats_on) == set(routes.translations())
    for e in set(only._floats_on) - {"duckdb"}:
        assert only._floats_on[e] == [f"the checker gave no verdict on {e}"]
