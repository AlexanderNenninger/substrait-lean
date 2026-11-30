"""`poe doctor` (`scripts/ci/doctor.py`): the setup checks' parsing and the
checker's staleness."""

import importlib.util
import os
from pathlib import Path

import pytest

from _repo import needs_repo

pytestmark = needs_repo


@pytest.fixture(scope="module")
def doctor():
    path = Path(__file__).parent.parent / "scripts" / "ci" / "doctor.py"
    spec = importlib.util.spec_from_file_location("doctor", path)
    assert spec is not None and spec.loader is not None
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


@pytest.mark.parametrize(
    ("output", "major"),
    [
        ('openjdk version "21.0.5" 2024-10-15', 21),
        ('openjdk version "17.0.10" 2024-01-16 LTS', 17),
        ('java version "1.8.0_402"', 8),
        ("no version here", None),
    ],
)
def test_java_major(doctor, output, major):
    assert doctor.java_major(output) == major


def test_lean_toolchains_agree(doctor):
    """Every Lean package pins the root's toolchain: `poe doctor` fails otherwise."""
    pins = doctor.toolchains(doctor.ROOT)
    assert "lean-toolchain" in pins
    assert set(pins.values()) == {pins["lean-toolchain"]}


def test_newer_than(doctor, tmp_path):
    binary, source = tmp_path / "substrait-check", tmp_path / "A.lean"
    binary.write_text("")
    source.write_text("")
    os.utime(binary, (100, 100))
    os.utime(source, (50, 50))
    assert doctor.newer_than(binary, [source]) is None
    os.utime(source, (200, 200))
    assert doctor.newer_than(binary, [source]) == source
    assert doctor.newer_than(binary, []) is None
