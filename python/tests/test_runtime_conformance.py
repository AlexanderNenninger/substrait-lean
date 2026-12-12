"""Every engine's runtime groups and matches rows as the model compares them
(ruling 403, R4): `Runtime`'s operations that group rows or match whole rows
(amendment C, C-2, and D-2's key operations), on each installed engine,
against the model's equality written once in Python (`row_key`: NaN equals
NaN, -0.0 equals 0.0, NULLs equal, lists and structs by element). Zero
weights are dropped. A second implementation of any of these operations
(a native Polars or Spark one, or a pyarrow one) must pass here first."""

from __future__ import annotations

from collections import Counter

import pyarrow as pa
import pytest

from sverify._store import store_for
from sverify._weighted import WEIGHT, arrow_of
from sverify.incremental import arrow_rows
from sverify.testing import installed_engines

NAN = float("nan")


def _key(x: object) -> object:
    """A value as the model compares it: one NaN, one zero, NULLs equal, and
    lists and structs element by element."""
    if isinstance(x, float):
        return "NaN" if x != x else x + 0.0
    if isinstance(x, list):
        return ("list", *map(_key, x))
    if isinstance(x, dict):
        return ("struct", *((k, _key(v)) for k, v in x.items()))
    return x


def row_key(row) -> tuple:
    return tuple(map(_key, row))


#: Rows whose equal members differ in their bits or their nesting: each case
#: is a column of values and the weight each row carries.
CASES = {
    "doubles": ([0.0, -0.0, NAN, -NAN, None, None, 1.5, 2.5], [1, 2, 1, 1, 2, -2, 3, 1]),
    "lists": ([[1, 2], [1, 2], None, [None], [], [None]], [1, 1, 1, 1, 2, 1]),
    "list of doubles": ([[0.0], [-0.0], [NAN], [NAN], None], [1, 1, 1, -1, 1]),
    "structs": (
        [{"a": 0.0, "b": "x"}, {"a": -0.0, "b": "x"}, {"a": NAN, "b": None}, None],
        [1, 1, 1, 1],
    ),
    "strings": (["a", "a", None, "", None], [1, -1, 1, 1, 1]),
}


def _table(case: str) -> pa.Table:
    values, weights = CASES[case]
    return pa.table({"k": values, WEIGHT: pa.array(weights, pa.int64())})


def _model(z: pa.Table) -> Counter:
    """The weight of each row as the model groups them, zeros dropped."""
    out: Counter = Counter()
    for *row, w in arrow_rows(z):
        out[row_key(row)] += w
    return Counter({k: w for k, w in out.items() if w})


def _rows(z: pa.Table) -> list[tuple]:
    return [row_key(r) for r in arrow_rows(z.select(["k"]))]


@pytest.fixture(params=installed_engines())
def runtime(request):
    return store_for(request.param)


@pytest.mark.parametrize("case", CASES)
def test_consolidated_groups_as_the_model(runtime, case):
    z = _table(case)
    got = runtime.consolidated(z.slice(0, 2), z.slice(2))
    assert _model(got) == _model(z)
    # One row per group, and none of weight 0.
    assert got.num_rows == len(_model(z))


@pytest.mark.parametrize("case", CASES)
def test_matching_and_weights_in_match_as_the_model(runtime, case):
    z = runtime.consolidated(_table(case))
    probe = _table(case).slice(0, 3).select(["k"])
    want = set(_rows(probe))
    assert set(_rows(runtime.matching(z, probe))) == want & set(_rows(z))
    model = _model(z)
    got = runtime.weights_in(z, probe).to_pylist()
    assert got == [model.get(k, 0) for k in _rows(probe)]


@pytest.mark.parametrize("case", CASES)
def test_split_matching_splits_as_the_model(runtime, case):
    table = _table(case).select(["k"])
    probe = table.slice(0, 1)
    hit, rest = runtime.split_matching(table, probe)
    key = _rows(probe)[0]
    assert all(r == key for r in _rows(hit))
    assert all(r != key for r in _rows(rest))
    assert hit.num_rows + rest.num_rows == table.num_rows


@pytest.mark.parametrize("case", CASES)
def test_missing_counts_copies_as_the_model(runtime, case):
    held = _table(case).select(["k"])
    change = pa.table({"k": held.column("k"), WEIGHT: pa.array([-2] * held.num_rows, pa.int64())})
    have = Counter(_rows(held))
    deleted = _model(change)
    want = {k: -w - have[k] for k, w in deleted.items() if -w > have[k]}
    got = runtime.missing(held, change)
    assert {row_key(r[:-1]): r[-1] for r in arrow_rows(got)} == want


@pytest.mark.parametrize("case", CASES)
def test_key_operations_match_as_the_model(runtime, case):
    z = _table(case)
    rows = _rows(z)
    copies = Counter()
    for k, w in zip(rows, z.column(WEIGHT).to_pylist(), strict=True):
        copies[k] += w
    assert runtime.key_counts(z, ["k"]) == [copies[k] for k in rows]
    keys = z.slice(1, 1).select(["k"])
    want = [i for i, k in enumerate(rows) if k == rows[1]]
    assert runtime.key_indices(z, ["k"], keys).to_pylist() == want
    plain = z.select(["k"])
    distinct = len(set(rows))
    assert runtime.duplicate_keys(plain, ["k"]) == len(rows) - distinct
    dup = runtime.duplicate_key_rows(plain, ["k"], None, 100)
    assert sorted(map(repr, _rows(dup))) == sorted(repr(k) for k in rows if Counter(rows)[k] > 1)


#: Flat keys only: `by_keys` encodes key columns with pyarrow's dictionaries,
#: which take no nested type, and the keyed state path refuses those (ruling
#: 403, amendment D, D-3).
FLAT = ("doubles", "strings")


@pytest.mark.parametrize("case", FLAT)
def test_filters_by_key_match_as_the_model_and_key_indices(runtime, case):
    z = _table(case)
    rows = _rows(z)
    # -0.0 and -NaN as keys: 0.0 and NaN must match them.
    keys = pa.table({"k": z.column("k").take([1, 3])})
    wanted = set(_rows(keys))
    kept = runtime.kept(z)
    hit = arrow_of(runtime.with_keys(kept, ["k"], keys))
    rest = arrow_of(runtime.without_keys(kept, ["k"], keys))
    assert sorted(map(repr, _rows(hit))) == sorted(repr(r) for r in rows if r in wanted)
    assert sorted(map(repr, _rows(rest))) == sorted(repr(r) for r in rows if r not in wanted)
    # `key_indices` (DuckDB's SQL) picks the rows `with_keys` keeps.
    picked = z.take(runtime.key_indices(z, ["k"], keys))
    assert sorted(map(repr, _rows(picked))) == sorted(map(repr, _rows(hit)))
