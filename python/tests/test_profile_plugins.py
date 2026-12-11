"""Engine profiles from outside sverify (`sverify.profiles`): a package
registers a `ProfilePlugin` under the entry-point group `sverify.profiles`,
beside sverify's own engines, and the routes, the settings check, the version
check and `semantics=` take it in. The Lean side, a checker over `builtinEntries ++ [an entry]`, is
`docs/templates/engine/SubstraitCheckExamples/DummyEngine.lean`.
"""

from __future__ import annotations

from collections.abc import Iterator
from importlib.metadata import entry_points
from importlib.util import find_spec
from pathlib import Path
from typing import Any

import ibis
import pyarrow as pa
import pytest
from ibis import _

import sverify as sv
from _arrow_store import ArrowStore
from sverify import _checker, _engine_settings, profiles, routes
from sverify.engines.plan import to_sql, written_plan
from sverify.profiles import ProfilePlugin, Setting, SQLFrontEnd
from sverify.routes import EngineSettingsError, EngineVersionError


class DummyStore(ArrowStore):
    """The dummy engine's store (`ProfilePlugin.store`): where an engine
    keeps its incremental views' state, as its own handles. An engine that
    runs only one-shot plans has none."""


DUMMY = ProfilePlugin(
    engine="dummy",
    store=DummyStore,
    profile=True,  # It has no checker of its own here: the tests use sverify's.
    versions=("1.2.0",),
    translation="the dummy writer, proved (DummyEngine.dummy_sound)",
    settings=(Setting("dummy_mode", ("strict",), "refuse", ("dummy-mode",), "every value"),),
    shim_text={"dummy_shim": "a dummy rewrite"},
    installed_version=lambda: "1.2.3",
    restore=lambda s: f"dummy.set({s.name!r}, {s.expected[0]!r})",
)


class _EntryPoint:
    def __init__(self, name: str, value: object) -> None:
        self.name = name
        self._value = value

    def load(self) -> object:
        if isinstance(self._value, Exception):
            raise self._value
        return self._value


@pytest.fixture
def installed(monkeypatch: pytest.MonkeyPatch) -> Iterator[None]:
    """The dummy profile installed, beside a broken entry point and one that
    loads something else."""
    found = [
        *entry_points(group=profiles.GROUP),
        _EntryPoint("dummy", DUMMY),
        _EntryPoint("broken", ImportError("no module named dummy_broken")),
        _EntryPoint("other", object()),
    ]
    monkeypatch.setattr(profiles, "entry_points", lambda group: found)
    profiles.plugins.cache_clear()
    yield
    profiles.plugins.cache_clear()


def test_no_profile_from_outside_by_default() -> None:
    assert "dummy" not in profiles.plugins()


def test_a_profile_from_outside_is_loaded(installed: None) -> None:
    with pytest.warns(profiles.ProfilePluginWarning) as warned:
        found = profiles.plugins.__wrapped__()
    # `sverify-fabric` (#3016) is a plugin only where it is installed: the
    # wheel tests don't install it yet.
    fabric = {"fabric"} if find_spec("sverify_fabric") else set()
    assert set(found) == {"dummy", "duckdb", "polars", "spark", "snowflake", "substrait"} | fabric
    assert {str(w.message).split("'")[1] for w in warned} == {"broken", "other"}


@pytest.mark.filterwarnings("ignore::sverify.profiles.ProfilePluginWarning")
def test_the_routes_take_it_in(installed: None) -> None:
    assert routes.profiles()["dummy"].versions == ("1.2.0",)
    assert routes.translations()["dummy"] == DUMMY.translation
    assert routes.shim_text("dummy_shim") == "a dummy rewrite"
    assert routes.installed_version("dummy") == "1.2.3"
    assert routes.check_version("dummy", "1.2.0") is None
    with pytest.raises(EngineVersionError, match="probed at 1.2.0"):
        routes.check_version("dummy", "2.0.0")


@pytest.mark.filterwarnings("ignore::sverify.profiles.ProfilePluginWarning")
def test_its_settings_are_checked(installed: None) -> None:
    assert _engine_settings.differences("dummy", {"dummy_mode": "strict"}) == []
    with pytest.raises(EngineSettingsError, match=r"dummy_mode.*dummy\.set\('dummy_mode'"):
        routes.check_settings("dummy", {"dummy_mode": "loose"})


@pytest.mark.filterwarnings("ignore::sverify.profiles.ProfilePluginWarning")
def test_semantics_needs_a_checker_with_the_profile(installed: None) -> None:
    con = sv.connect()
    con.put("t", pa.table({"i": [1, 2]}))
    t = con.table("t")
    # The checker in use is sverify's own, which has no profile "dummy".
    with pytest.raises(ValueError, match='no profile "dummy".*SVERIFY_CHECKER'):
        sv.verify(t.filter(t.i > 0), semantics="dummy")  # type: ignore[arg-type]


def _toy_lift(query, schemas, semantics):
    """A toy dialect that reads DuckDB's text, as an engine's package would read its own."""
    from sverify_duckdb.sql import lift_duckdb as lift

    return lift(query, schemas, "portable" if semantics == "toy" else semantics)


TOY = ProfilePlugin(engine="toy", profile=True, sql=SQLFrontEnd("toy", _toy_lift))
NO_PROFILE = ProfilePlugin(engine="bare", profile=False, sql=SQLFrontEnd("bare", _toy_lift))


@pytest.fixture
def sql_dialects(monkeypatch: pytest.MonkeyPatch) -> Iterator[None]:
    found = [
        *entry_points(group=profiles.GROUP),
        _EntryPoint("toy", TOY),
        _EntryPoint("bare", NO_PROFILE),
    ]
    monkeypatch.setattr(profiles, "entry_points", lambda group: found)
    profiles.plugins.cache_clear()
    yield
    profiles.plugins.cache_clear()


def test_duckdb_reads_sql_through_the_same_registry_entry() -> None:
    plugin, front = profiles.sql_front_end("duckdb")
    assert plugin.engine == "duckdb" and front.read == "duckdb"


@pytest.mark.filterwarnings("ignore::sverify.profiles.ProfilePluginWarning")
def test_a_dialect_from_outside_is_lifted_through_the_seam(sql_dialects: None) -> None:
    t = ibis.table({"a": "int64"}, name="t")
    via_toy = sv.sql("SELECT a + 1 AS b FROM t", dialect="toy", semantics="toy", tables={"t": t})  # type: ignore[call-overload]
    via_duckdb = sv.sql("SELECT a + 1 AS b FROM t", tables={"t": t})
    assert (
        sv.verify(via_toy, on_inferred="off").verdict
        == sv.verify(via_duckdb, on_inferred="off").verdict
    )
    op: Any = via_toy.op()
    assert op.dialect == "toy"


@pytest.mark.filterwarnings("ignore::sverify.profiles.ProfilePluginWarning")
def test_an_unknown_dialect_names_the_installed_ones(sql_dialects: None) -> None:
    from sverify.profiles import sql_front_ends

    t = ibis.table({"a": "int64"}, name="t")
    # Spark's package reads its SQL too, where it is installed (#866).
    names = ", ".join(repr(n) for n in sorted(sql_front_ends()))
    assert {"bare", "duckdb", "toy"} <= set(sql_front_ends())
    with pytest.raises(ValueError, match=f"dialect must be {names}, not 'postgres'"):
        sv.sql("SELECT a FROM t", dialect="postgres", tables={"t": t})


@pytest.mark.filterwarnings("ignore::sverify.profiles.ProfilePluginWarning")
def test_a_dialect_whose_plugin_has_no_checker_profile_is_refused(sql_dialects: None) -> None:
    t = ibis.table({"a": "int64"}, name="t")
    with pytest.raises(ValueError, match="brings no checker profile"):
        sv.sql("SELECT a FROM t", dialect="bare", semantics="bare", tables={"t": t})  # type: ignore[call-overload]
    sv.sql(
        "SELECT a FROM t", dialect="bare", tables={"t": t}
    )  # the reference reading is the front-end's to offer


def test_the_checker_precedence(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    mine = tmp_path / "substrait-check-dummy"
    mine.touch()
    monkeypatch.delenv("SVERIFY_CHECKER", raising=False)
    monkeypatch.delenv("SVERIFY_CHECK", raising=False)
    monkeypatch.setattr(
        profiles, "plugins", lambda: {"dummy": ProfilePlugin("dummy", ("1.2.0",), "", checker=mine)}
    )
    assert _checker._checker_file() == mine
    monkeypatch.setenv("SVERIFY_CHECKER", str(tmp_path / "env-checker"))
    assert _checker._checker_file() == tmp_path / "env-checker"
    monkeypatch.delenv("SVERIFY_CHECKER")
    monkeypatch.setattr(
        profiles,
        "plugins",
        lambda: {
            "a": ProfilePlugin("a", (), "", checker=mine),
            "b": ProfilePlugin("b", (), "", checker=tmp_path / "other"),
        },
    )
    with pytest.raises(ValueError, match="a, b each name a checker"):
        _checker._checker_file()


def test_snowflake_sql_without_a_profile_is_the_reference_translation() -> None:
    """Without an installed Snowflake profile, a plan verified under the
    reference exports to Snowflake as before: the reference's translation, no
    class claimed, nothing refused."""
    con = sv.connect()
    con.put("orders", pa.table({"id": [1, 2], "amount": [30, 5]}))
    report = sv.verify(
        con.table("orders").filter(_.amount > 10).group_by("id").aggregate(s=_.amount.sum())
    )
    assert "snowflake" not in routes.translations()
    assert report.internal_plan is not None
    assert report.to_sql("snowflake") == to_sql(
        written_plan(report.internal_plan),
        "snowflake",
        deterministic=report.deterministic,
        finite=True,
    )


def test_a_plugin_with_a_checker_has_a_profile(tmp_path: Path) -> None:
    """`profile` unset is whether the plugin brings a checker (#1189): a
    profile from outside sverify ships one and needs no flag. Merged with
    the same engine's dialect-only entry (Snowflake's public one), the
    checker's entry still makes it verifiable."""
    mine = tmp_path / "substrait-check-dummy"
    assert ProfilePlugin("dummy", checker=mine).verifiable
    assert not ProfilePlugin("dummy").verifiable
    assert not ProfilePlugin("dummy", checker=mine, profile=False).verifiable
    public = ProfilePlugin("dummy", title="Dummy")
    private = ProfilePlugin("dummy", ("1.2.0",), checker=mine)
    assert profiles._merged([public, private]).verifiable
    assert profiles._merged([private, public]).verifiable


def test_the_state_store_is_the_engine_s(installed: None) -> None:
    """The engine a view runs on keeps its state: its plugin's store
    (`ProfilePlugin.store`, #1189). sverify has none of its own, and an
    engine without one runs no incremental view."""
    from sverify._state import Store, store_for
    from sverify_duckdb import DuckDBStore

    assert isinstance(store_for("dummy"), DummyStore)
    assert isinstance(store_for("duckdb"), DuckDBStore)
    with pytest.raises(TypeError):
        Store()  # type: ignore[abstract]
    with pytest.raises(ValueError, match=r"'snowflake' keeps no pipeline state"):
        store_for("snowflake")


@pytest.mark.parametrize("engine", ["duckdb", "polars", "spark"])
def test_an_engine_beside_a_sverify_of_another_build_says_which_to_align(engine):
    """A build from main carries the release's version, so only the plugin
    interface revision tells it from PyPI's sverify (#1585)."""
    import importlib
    import subprocess
    import sys

    pytest.importorskip(f"sverify_{engine}")
    code = f"from sverify import _meta; del _meta.PLUGIN_API\nimport sverify_{engine}\n"
    p = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True)
    assert p.returncode != 0
    assert "ImportError" in p.stderr and "from the same release" in p.stderr
    assert "TypeError" not in p.stderr
    importlib.import_module(f"sverify_{engine}")  # the real pair still imports


#: PLUGIN_API and ProfilePlugin's fields; change both together.
PINNED = (
    7,
    (
        "engine",
        "versions",
        "translation",
        "checker",
        "settings",
        "shim_text",
        "installed_version",
        "restore",
        "runner",
        "credentials",
        "rows",
        "local",
        "session",
        "modules",
        "read_settings",
        "dialect",
        "title",
        "functions",
        "window_functions",
        "refuses",
        "guards",
        "run_tables",
        "guard_free_theorem",
        "profile",
        "fallbacks",
        "floor_division",
        "store",
        "refuse_declared_types",
        "context_fact",
        "context_refused",
        "context_native",
        "default",
        "sql",
    ),
)


def test_plugin_api_is_bumped_with_the_plugin_fields():
    """Engine packages check `_meta.PLUGIN_API` (#1585). Changing
    `ProfilePlugin`'s fields means bumping it, and the pin below with it."""
    import dataclasses

    from sverify import _meta
    from sverify.profiles import ProfilePlugin

    fields = tuple(f.name for f in dataclasses.fields(ProfilePlugin))
    assert (_meta.PLUGIN_API, fields) == PINNED


@pytest.mark.filterwarnings("ignore::sverify.profiles.ProfilePluginWarning")
def test_the_report_names_the_front_end_that_read_the_sql(sql_dialects: None) -> None:
    t = ibis.table({"a": "int64"}, name="t")
    toy = sv.verify(
        sv.sql("SELECT a AS b FROM t", dialect="toy", tables={"t": t}), on_inferred="off"
    )
    assert toy._sql_front_ends == ("test_profile_plugins (toy)",)
    assert "sql read by test_profile_plugins (toy)" in toy.notes
    duck = sv.verify(sv.sql("SELECT a AS b FROM t", tables={"t": t}), on_inferred="off")
    assert duck._sql_front_ends == ()


# An engine from outside that runs plans (#852): a runner and the secrets it
# takes, but no store. The toy runner hands the plan to DuckDB and keeps what
# it was given.

_GIVEN: dict[str, Any] = {}


def _toy_runner(con, plan_json, session, *, keep, finite, tie_free, credentials=None, **_):
    from sverify.engines import run

    _GIVEN["credentials"] = credentials
    return run(con, plan_json, "duckdb", finite=finite, tie_free=tie_free)


TOY_RUNNER = ProfilePlugin(
    engine="toyrun",
    runner=_toy_runner,
    rows="multiset",
    translation="the toy runner's writer",
    credentials={"token": "toyrun-token"},
)


@pytest.fixture
def toy_runner(monkeypatch: pytest.MonkeyPatch) -> Iterator[None]:
    found = [*entry_points(group=profiles.GROUP), _EntryPoint("toyrun", TOY_RUNNER)]
    monkeypatch.setattr(profiles, "entry_points", lambda group: found)
    profiles.plugins.cache_clear()
    _GIVEN.clear()
    yield
    profiles.plugins.cache_clear()


@sv.transform()
def _positive(t):
    return t.filter(t.x > 0)


def _toy_node():
    from sverify.io import StaticSource

    return _positive(StaticSource(pa.table({"x": [-1, 2, 3]}), name="t"))


def test_a_plugin_engine_runs_by_name_and_gets_its_secrets_by_reference(
    toy_runner: None, monkeypatch: pytest.MonkeyPatch
) -> None:
    """`sverify.engines.run` runs a plan on an engine a package registers, by
    its name, and hands its runner the secrets it takes as `Secret`
    references resolved through the configured resolver (#775): no value
    passes through sverify."""
    from sverify.engines import run
    from sverify.io import Secret

    assert "plugin" in (run.__doc__ or "")
    con = sv.connect()
    con.create("t", ibis.schema({"x": "int64"}), [(-1,), (2,), (3,)])
    plan = _toy_node().internal_plan
    monkeypatch.setenv("TOYRUN_TOKEN", "by-name")
    monkeypatch.setenv("OTHER_TOKEN", "by-reference")
    assert sorted(r["x"] for r in run(con, plan, "toyrun").to_pylist()) == [2, 3]
    token = _GIVEN["credentials"]["token"]
    assert isinstance(token, Secret) and token.ref == "toyrun-token"
    assert token.value() == "by-name"
    run(con, plan, "toyrun", credentials={"token": "env:OTHER_TOKEN"})
    assert _GIVEN["credentials"]["token"].value() == "by-reference"
    with pytest.raises(
        ValueError, match="'toyrun' takes no secret 'password'; its runner takes 'token'"
    ):
        run(con, plan, "toyrun", credentials={"password": "env:OTHER_TOKEN"})
    with pytest.raises(ValueError, match="'duckdb' takes no secret 'token'"):
        run(con, plan, "duckdb", credentials={"token": "env:OTHER_TOKEN"})


def test_a_plugin_engine_without_a_store_refuses_a_refresh_by_name(toy_runner: None) -> None:
    """A refresh keeps state on its engine (`ProfilePlugin.store`): on a
    plugin engine that has none, it is refused by the engine's name, with
    the engines that have one and the one-shot run in the message."""
    with pytest.raises(
        ValueError,
        match=r"'toyrun' keeps no pipeline state .*'duckdb'"
        r".*sverify\.engines\.run\(con, plan, 'toyrun'\)",
    ):
        _toy_node().refresh(engine="toyrun")
