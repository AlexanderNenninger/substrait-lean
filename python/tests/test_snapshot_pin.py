"""Ruling 322 (G1): a guard-free run reads the rows its precondition check read. A
Delta table reaches a connection as one version's files (`Scan`), and a plain file
source's rows as the Arrow table it read (`Batch.table`). A write between the check
and the run, which breaks the precondition, reaches neither."""

import ibis
import pyarrow as pa
import pyarrow.parquet as pq
import pytest
from ibis import _

import sverify as sv
from sverify import report as report_module
from sverify.io import from_files

T = ibis.table({"x": "int64"}, name="t")
REQUIRES = {"t": [_.x.between(0, 100)]}


def _report() -> sv.Report:
    report = sv.verify(T.select(y=_.x + 1), requires=REQUIRES)
    assert report.verdict == sv.Verdict.PROVED and report._guard_free, str(report)
    return report


def _run_writing_after_the_check(report, con, write, monkeypatch) -> pa.Table:
    """`report.run` on Polars's guard-free route, with `write` called once the
    precondition check has passed and before the run reads anything."""
    pytest.importorskip("sverify_polars")
    real_check = report_module.Report.check_inputs
    real_run = report_module.run_guard_free
    routes: list[str] = []

    def check(self, *args, **kw):
        real_check(self, *args, **kw)
        write()

    def run(*args, **kw):
        routes.append("guard_free")
        return real_run(*args, **kw)

    monkeypatch.setattr(report_module.Report, "check_inputs", check)
    monkeypatch.setattr(report_module, "run_guard_free", run)
    out = report.run(con, "polars")
    assert routes == ["guard_free"]
    return out


def test_a_delta_version_committed_after_the_check_is_not_read(tmp_path, monkeypatch):
    deltalake = pytest.importorskip("deltalake")
    from sverify.io import DeltaSource

    uri = str(tmp_path / "t")
    deltalake.write_deltalake(uri, pa.table({"x": pa.array([1, 2], pa.int64())}))
    snap = DeltaSource(uri, name="t")._native()
    assert snap is not None
    con = sv.connect()
    con.put("t", snap.scan)

    def commit() -> None:
        bad = pa.table({"x": pa.array([10**6], pa.int64())})
        deltalake.write_deltalake(uri, bad, mode="append")

    out = _run_writing_after_the_check(_report(), con, commit, monkeypatch)
    assert sorted(out.column("y").to_pylist()) == [2, 3]


def test_a_file_rewritten_after_the_check_is_not_read(tmp_path, monkeypatch):
    path = tmp_path / "drop"
    path.mkdir()
    file = path / "part.parquet"
    pq.write_table(pa.table({"x": pa.array([1, 2], pa.int64())}), file)
    batch = from_files(str(path), name="t").read(None)
    assert batch is not None
    con = sv.connect()
    con.put("t", batch.table)

    def rewrite() -> None:
        pq.write_table(pa.table({"x": pa.array([10**6], pa.int64())}), file)

    out = _run_writing_after_the_check(_report(), con, rewrite, monkeypatch)
    assert sorted(out.column("y").to_pylist()) == [2, 3]
