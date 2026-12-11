"""The dbt-real harness's synthetic sources get the columns the models read
(`dbt/scripts/real_projects.py`, #177)."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def test_a_star_names_no_column(monkeypatch) -> None:
    """`a.*` reads every column and names none: before #3181 the synthetic
    source got a column named `*`, and a test on the model named columns
    sverify could not find."""
    spec = importlib.util.spec_from_file_location(
        "real_projects", ROOT / "dbt/scripts/real_projects.py"
    )
    assert spec and spec.loader
    rp = importlib.util.module_from_spec(spec)
    # Its dataclasses look the module up by name.
    monkeypatch.setitem(sys.modules, "real_projects", rp)
    spec.loader.exec_module(rp)
    manifest = {
        "sources": {"source.p.raw.events": {"identifier": "events", "name": "events"}},
        "nodes": {
            "model.p.m": {
                "resource_type": "model",
                "compiled_code": "select a.*, a.kind from raw.events as a",
            }
        },
    }
    assert rp._columns_read(manifest) == {"source.p.raw.events": {"kind"}}
