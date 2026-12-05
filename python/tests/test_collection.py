"""Every xdist worker must collect the same tests, or the run stops with
"Different tests were collected" (#2969). Collection therefore depends on
neither Python's hash seed nor anything a worker finds at run time."""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

from _repo import needs_repo

PYTHON = Path(__file__).resolve().parents[1]


@needs_repo
@pytest.mark.slow
def test_collection_is_the_same_in_every_process(tmp_path: Path) -> None:
    """Two collections side by side: another hash seed, and for the second no
    network and an empty download cache."""
    base = {k: v for k, v in os.environ.items() if k not in ("SVERIFY_SHARD", "PYTEST_ADDOPTS")}
    offline = {
        "SVERIFY_DAT": str(tmp_path / "dat"),
        "http_proxy": "http://127.0.0.1:9",
        "https_proxy": "http://127.0.0.1:9",
        "no_proxy": "",
    }
    runs = [
        subprocess.Popen(
            [sys.executable, "-m", "pytest", "--collect-only", "-q", "-p", "no:cacheprovider"],
            cwd=PYTHON,
            env={**base, "PYTHONHASHSEED": seed, **extra},
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        for seed, extra in (("1", {}), ("2", offline))
    ]
    collected = []
    for run in runs:
        out, _ = run.communicate(timeout=300)
        assert run.returncode == 0, out[-4000:]
        collected.append([line for line in out.splitlines() if "::" in line])
    first, second = collected
    assert first, "nothing was collected"
    differing = sorted(set(first) ^ set(second))
    assert not differing, differing[:20]
    assert first == second, "the same tests in another order"
