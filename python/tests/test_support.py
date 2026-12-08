"""The table of which engines run each function (`sverify._support`, #271)."""

import re
from pathlib import Path

import pytest

from _repo import needs_repo
from sverify import _support, _unsupported, black_box
from sverify.sql import Unsupported

FUNCTIONS_LEAN = (
    Path(__file__).resolve().parents[2] / "core" / "Sverify" / "Core" / "Functions.lean"
)


def lean_functions() -> set[str]:
    """The function names Lean's written plans declare (`Functions.lean`'s tables)."""
    return set(re.findall(r'name := "([a-z0-9_]+)"', FUNCTIONS_LEAN.read_text()))


@needs_repo
def test_rows_are_functions_lean_writes() -> None:
    """Each function a plugin lists (`ProfilePlugin.functions`, `refuses`) is
    one Lean writes, and every restricted one runs on DuckDB."""
    from sverify import profiles

    known = lean_functions() | black_box.NAMES
    listed = {n for p in profiles.plugins().values() for n in (*p.functions, *p.refuses)}
    assert listed <= known, listed - known
    for name in _support._restricted("functions"):
        assert _support.supported(name, "duckdb"), name


def plan(name: str, key: str = "scalarFunction", anchor: int = 7) -> dict:
    """A plan that declares `add` and `name`, and calls `name`."""
    call = {"arguments": []} if anchor == 0 else {"functionReference": anchor, "arguments": []}
    return {
        "extensions": [
            {"extensionFunction": {"functionAnchor": 1, "name": "add"}},
            {"extensionFunction": {"functionAnchor": anchor, "name": f"{name}:str"}},
        ],
        "relations": [{"root": {"input": {"project": {"expressions": [{key: call}]}}}}],
    }


@pytest.mark.parametrize("dialect", ["spark", "snowflake", "Polars"])
@pytest.mark.parametrize("name", ["flatten"])
def test_duckdb_only(name: str, dialect: str) -> None:
    label = re.escape(_support._LABELS.get(name, name))
    with pytest.raises(
        Unsupported,
        match=f"^{label} runs on duckdb only: run it with engine='duckdb' "
        f"\\({dialect} does not run it yet; "
        f"{re.escape(_unsupported.not_yet(dialect))}\\)$",
    ):
        _support.check(plan(name, "measure"), dialect, Unsupported)
    _support.check(plan(name, "measure"), "duckdb", Unsupported)


def test_list_prepend_runs_on_polars_and_spark_not_snowflake() -> None:
    """A list of computed values (ruling 372): DuckDB, Polars and Spark run it; the writers
    read only the constructor's form, so the gate stays per function."""
    label = re.escape(_support._LABELS["list_prepend"])
    with pytest.raises(
        Unsupported,
        match=f"^{label} runs on duckdb, polars and spark only: run it with engine='duckdb' "
        f"\\(snowflake does not run it yet; "
        f"{re.escape(_unsupported.not_yet('snowflake'))}\\)$",
    ):
        _support.check(plan("list_prepend", "measure"), "snowflake", Unsupported)
    for engine in ("duckdb", "polars", "spark"):
        _support.check(plan("list_prepend", "measure"), engine, Unsupported)


def test_some_engines() -> None:
    """A function DuckDB, Polars and Spark run (#2540), and a digest Polars has none of."""
    with pytest.raises(
        Unsupported,
        match=r"^re_extract\(\) \(SQL regexp_extract\) runs on duckdb, polars and spark only: "
        r"run it with engine='duckdb' \(snowflake does not run it yet; ",
    ):
        _support.check(plan("regexp_extract"), "snowflake", Unsupported)
    for engine in ("polars", "spark"):
        _support.check(plan("regexp_extract"), engine, Unsupported)
        _support.check(plan("median", "measure"), engine, Unsupported)
    with pytest.raises(
        Unsupported,
        match=r"^median\(\) \(SQL median\) runs on duckdb, polars and spark only: ",
    ):
        _support.check(plan("median", "measure"), "snowflake", Unsupported)
    with pytest.raises(
        Unsupported,
        match=r"^hexdigest\('md5'\) \(SQL md5\): Polars has no md5 "
        r"\(polars-string-functions-missing\); run it with engine='duckdb' ",
    ):
        _support.check(plan("md5"), "polars", Unsupported)


def test_messages() -> None:
    bb = sorted(black_box.NAMES)[0]
    assert _support.refusal(bb, "spark") == black_box.refusal(bb, "spark")
    assert _support.refusal("sverify_pair", "polars").startswith(
        "covariance and correlation (Ibis cov, corr) runs on duckdb and spark only: "
        "run it with engine='duckdb' (polars does not run it yet; see #2540, https://"
    )
    assert _support.refusal("sverify_raise", "snowflake").endswith(
        ": Snowflake's SQL of the date guards grows past what it runs: a date from "
        "columns writes 208 MB of nested CASEs; run it with engine='duckdb' "
        "(Snowflake is out of tree (private profile))"
    )


def test_engine_specific_rows() -> None:
    assert _support.supported("array_agg", "Polars")
    assert _support.supported("array_agg", "spark")
    assert _support.supported("ntile", "spark")
    assert not _support.supported("sverify_raise", "snowflake")
    assert _support.supported("add:i64_i64", "snowflake")


def test_only_called_functions() -> None:
    """Lean declares every function; only the calls count."""
    declared = plan("md5")
    declared["relations"] = []
    _support.check(declared, "spark", Unsupported)


def test_anchor_zero() -> None:
    """Protobuf JSON leaves out anchor 0."""
    with pytest.raises(Unsupported, match="sha256"):
        _support.check(plan("sha256", anchor=0), "Polars", Unsupported)


def test_a_refusal_with_no_installed_engine_names_an_exit(monkeypatch):
    """#1495: no engine runs the function (none installed): no IndexError."""
    monkeypatch.setattr(_support, "_runs", lambda *_: False)
    text = _support.refusal("regexp_extract", "duckdb")
    assert "no installed engine runs it" in text
    assert "rewrite the step" in text and "pip install" not in text


def test_a_window_runs_where_its_engine_lists_it():
    """`group_concat` over a window runs where its engine lists it: DuckDB,
    Polars and Spark (#2540), not Snowflake's profile, which has no
    `group_concat` at all."""
    window = plan("string_agg", "windowFunction")
    with pytest.raises(Unsupported, match=r"runs on duckdb, polars and spark only: "):
        _support.check(window, "snowflake", Unsupported)
    for engine in ("duckdb", "polars", "spark"):
        _support.check(window, engine, Unsupported)


def two_calls(first: str, second: str) -> dict:
    """A plan that calls `first`, then `second`, in one projection."""
    return {
        "extensions": [
            {"extensionFunction": {"functionAnchor": 7, "name": f"{first}:str"}},
            {"extensionFunction": {"functionAnchor": 8, "name": f"{second}:str"}},
        ],
        "relations": [
            {
                "root": {
                    "input": {
                        "project": {
                            "expressions": [
                                {"scalarFunction": {"functionReference": 7, "arguments": []}},
                                {"scalarFunction": {"functionReference": 8, "arguments": []}},
                            ]
                        }
                    }
                }
            }
        ],
    }


@pytest.mark.parametrize(
    ("first", "second"), [("list_prepend", "flatten"), ("flatten", "list_prepend")]
)
def test_the_first_refusal_in_plan_order_is_reported(first: str, second: str) -> None:
    """`check` walks the plan in document order (`objects(…, ordered=True)`,
    #2855): of two calls Snowflake refuses, the first one written is named."""
    label = re.escape(_support._LABELS.get(first, first))
    with pytest.raises(Unsupported, match=f"^{label} runs on duckdb"):
        _support.check(two_calls(first, second), "snowflake", Unsupported)


@pytest.mark.parametrize("name", ["arg_min", "arg_max"])
def test_argmin_and_argmax_run_where_their_written_first_does(name: str) -> None:
    """`arg_min`/`arg_max` reach the writers as an ordered `first`, which DuckDB,
    Polars and Spark run (#2540): the gate reads the plan before Lean writes it."""
    for engine in ("duckdb", "polars", "spark"):
        _support.check(plan(name, "measure"), engine, Unsupported)
    with pytest.raises(Unsupported, match="runs on duckdb, polars and spark only"):
        _support.check(plan(name, "measure"), "snowflake", Unsupported)
