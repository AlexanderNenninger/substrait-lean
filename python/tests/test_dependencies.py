"""The dependencies sverify installs work together (#442, #2955)."""

from __future__ import annotations

import json
from importlib import metadata

import ibis
import pyarrow as pa
import pytest
import sqlglot
from packaging.requirements import Requirement
from packaging.version import Version

from _repo import ROOT, needs_repo

#: Ibis 12.0.0 writes a DROP that SQLGlot 30.18 and later leave unnamed (SG-7).
#: The fix, ibis#12104, is in no release yet; once the lock takes the release
#: after 12.0.0, this test runs, and the next one asks for SG-7's record.
_IBIS, _SQLGLOT = Version(ibis.__version__), Version(sqlglot.__version__)
_SG7 = Version("12.0.0") >= _IBIS and Version("30.18") <= _SQLGLOT


@pytest.mark.skipif(_SG7, reason="Ibis 12.0.0 with SQLGlot 30.18 or later (SG-7)")
def test_ibis_duckdb_creates_tables():
    con = ibis.duckdb.connect()
    t = con.create_table("x", pa.table({"a": [1]}))
    assert t.to_pyarrow().to_pydict() == {"a": [1]}


@needs_repo
def test_sg7_record_follows_the_locked_ibis():
    record = json.loads((ROOT / "docs/upstream/bugs/SG-7.json").read_text(encoding="utf-8"))
    if Version("12.0.0") < _IBIS:
        assert "unreleased" not in record["fixed_in"], (
            f"Ibis {ibis.__version__} is locked: record SG-7's fix release (ibis#12104)"
        )


def test_sqlglot_range():
    try:
        requires = metadata.requires("sverify") or []
    except metadata.PackageNotFoundError:
        pytest.skip("sverify is not installed")
    (sqlglot_req,) = [r for r in map(Requirement, requires) if r.name == "sqlglot" and not r.marker]
    # From the version SQLMesh pins to the one fakesnow pins, and the
    # development environment resolves inside it (#2955).
    assert "30.8.0" in sqlglot_req.specifier
    assert "30.7.9" not in sqlglot_req.specifier
    assert "30.35.9" in sqlglot_req.specifier
    assert "30.36.0" not in sqlglot_req.specifier
    assert sqlglot.__version__ in sqlglot_req.specifier
