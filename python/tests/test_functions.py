"""The function table (`sverify._functions`, #544) against Lean's and itself."""

import functools
import json
import re
import subprocess
from importlib import resources
from pathlib import Path

import ibis.expr.operations as ops
import pytest
import sqlglot.expressions as sge

from _repo import needs_repo
from sverify import _functions as fns
from sverify._engines import DIALECTS as SQL_DIALECTS
from sverify.engine import checker_path
from sverify_duckdb.sql import DUCKDB_SQL


def _facts():
    """`sverify_dev.facts`, which needs jsonschema: the repository's tests
    import it where they use it (the wheel's tests skip those)."""
    from sverify_dev import facts

    return facts


ROOT = Path(__file__).resolve().parents[2]
DIALECTS = {"", *SQL_DIALECTS}


@functools.cache
def lean_tables() -> dict:
    """Lean's tables as the committed snapshot holds them (`sverify/_lean_tables.json`,
    `python -m sverify_dev.lean_tables --write`), keyed by the checker's export flag."""
    return json.loads(resources.files("sverify").joinpath("_lean_tables.json").read_text("utf-8"))


def test_the_snapshot_is_the_checkers() -> None:
    """The snapshot holds what the checker exports. After a change to one of Lean's
    tables, rewrite it: `python -m sverify_dev.lean_tables --write`."""
    tables = lean_tables()
    for flag in ("options", "functions", "black-boxes"):
        out = subprocess.run(
            [str(checker_path()), f"--{flag}"], capture_output=True, text=True, check=True
        )
        assert tables[flag] == json.loads(out.stdout), f"--{flag}"


def lean_rows() -> list[dict]:
    """Lean's function tables (`core/Sverify/Core/Functions.lean`), as
    `substrait-check --functions` prints them: a row per constructor."""
    return lean_tables()["functions"]


def lean_options() -> dict:
    """Lean's options table, the groups' options and the reference's choices
    (`core/Sverify/Core/Options.lean`), as `substrait-check --options` prints them."""
    return lean_tables()["options"]


def lean_choice(profile: str, group: str, option: str) -> fns.Choice:
    """`ProfileTable.choice?`: the group's own row, else the option's."""
    rows = lean_options()["choices"][profile]
    found = [r for r in rows if r["group"] == group and r["option"] == option] or [
        r for r in rows if r["group"] is None and r["option"] == option
    ]
    assert found, (profile, group, option)
    c = found[0]["choice"]
    assert c["kind"] in ("oneOf", "asked"), c
    return fns.Choice(tuple(c["behaviours"]), tuple(c["default"]) if "default" in c else None)


@pytest.mark.parametrize("f", fns.FUNCTIONS, ids=lambda f: f.name)
def test_rows_are_lean_functions(f: fns.Fn) -> None:
    """Each row is Lean's: its area, anchor, group and the group's options,
    for every type Lean models the function at."""
    rows = [r for r in lean_rows() if r["name"] == f.name]
    assert rows, f.name
    for r in rows:
        assert (r["area"], r["anchor"], r["group"]) == (f.area, f.anchor, f.group)
        assert tuple(r["options"]) == f.options


def test_options_are_lean() -> None:
    """Each option is Lean's row (D1), and each group has Lean's options."""
    lean = {o["id"]: o for o in lean_options()["options"]}
    for o in fns.OPTIONS.values():
        row = lean[o.id]
        assert (row["substrait"], tuple(row["core"])) == (o.substrait, o.core), o.id
        assert tuple(tuple(e) for e in row["extra"]) == o.extra, o.id
    for group, options in fns.GROUPS.items():
        assert tuple(lean_options()["groups"][group]) == options, group


@pytest.mark.parametrize("f", fns.FUNCTIONS, ids=lambda f: f.name)
def test_reference_is_lean(f: fns.Fn) -> None:
    """The reference's choice at each of a row's options is Lean's
    (`Profile.reference.table`)."""
    for option, c in f.reference.items():
        assert c == lean_choice("reference", f.group, option), (f.name, option)


def test_tools_and_observations() -> None:
    """The tool table (D9) has one row per option, a raise with its
    precondition; the reference refines itself exactly at every option (D15)."""
    tables = lean_options()
    options = [o["id"] for o in tables["options"]]
    tools = tables["tools"]
    assert [t["option"] for t in tools] == options
    assert all((t["tool"] == "raise") == bool(t["precondition"]) for t in tools)
    assert {t["tool"] for t in tools} == {"raise", "choose", "leave_open"}
    ref = tables["observations"]["reference"]
    assert [r["option"] for r in ref] == options
    assert all(r["row"]["class"] == "refines" and r["row"]["shim"] is None for r in ref)


@needs_repo
def test_checklist_options_are_lean() -> None:
    """The checklist's option items (`engines/areas.json`) are Lean's
    options, but `fp32` (an item before #417 gives it options) and
    `distribution` (a function's parameter every profile reads)."""
    areas = json.loads((ROOT / "engines" / "areas.json").read_text())["areas"]
    items = {i["id"] for a in areas for i in a["items"] if i["kind"] == "option"}
    lean = {o["id"] for o in lean_options()["options"]}
    assert items - {"fp32"} == lean - {"distribution"}


@needs_repo
@pytest.mark.parametrize("engine", ["duckdb", "polars"])
def test_engine_tables(engine: str) -> None:
    """An engine's table (#444 step 3a) chooses at every option, names the
    version its facts were probed at, cites facts that exist, and its shim
    counts are its rows with a shim."""
    tables = lean_options()
    options = {o["id"] for o in tables["options"]}
    assert {r["option"] for r in tables["choices"][engine]} == options
    version = tables["versions"][engine]
    rows = tables["observations"][engine]
    for r in rows:
        for fact in (r["row"]["evidence"] or {}).get("tested", []):
            if "::" in fact:  # a test, which `test_realizability` checks
                continue
            doc = _facts().facts_dir(engine) / f"{fact}.json"
            assert doc.exists(), fact
            assert json.loads(doc.read_text())["engine_version"].removeprefix("py-") == version
    for t in tables["tools"]:
        shims = sum(1 for r in rows if r["option"] == t["option"] and r["row"]["shim"])
        assert t["shims"][engine] == shims, t["option"]


@needs_repo
def test_lean_facts_exist() -> None:
    """Every fact Lean's options table cites is an engine fact (`engines/<engine>/facts/`)."""
    facts = {fact for o in lean_options()["options"] for _, fact in o["extra"]}
    assert facts
    for fact in facts:
        engine = fact.split("-")[0]
        assert (_facts().facts_dir(engine) / f"{fact}.json").exists(), fact


def test_strings_complete() -> None:
    """Every string function Lean writes has a row."""
    lean = {r["name"] for r in lean_rows() if r["area"] == "strings"}
    assert {f.name for f in fns.area("strings")} == lean


def test_groups_complete() -> None:
    """Every function Lean models in the table's groups alone has a row
    (`power` is also `int.arith`)."""
    groups: dict[str, set[str]] = {}
    for r in lean_rows():
        groups.setdefault(r["name"], set()).add(r["group"])
    lean = {name for name, gs in groups.items() if gs <= set(fns.GROUPS)}
    assert {f.name for f in fns.FUNCTIONS} == lean


def test_rows_unique() -> None:
    names = [n for f in fns.FUNCTIONS for n in (f.name, *f.aliases)]
    assert len(names) == len(set(names))
    assert len({f.anchor for f in fns.FUNCTIONS}) == len(fns.FUNCTIONS)


@needs_repo
def test_groups_and_options() -> None:
    """Every row has a group of the design, and every group's options are options."""
    for f in fns.FUNCTIONS:
        assert f.group in fns.GROUPS, f.name
        assert f.group.split(".")[0] in ("int", "fp", "str"), f.name
    for group, options in fns.GROUPS.items():
        assert set(options) <= set(fns.OPTIONS), group
    used = {o for options in fns.GROUPS.values() for o in options}
    assert used == set(fns.OPTIONS)
    for o in fns.OPTIONS.values():
        assert {b for b, _ in o.extra} <= set(o.core), o.id
        for _, fact in o.extra:
            engine = fact.split("-")[0]
            assert (_facts().facts_dir(engine) / f"{fact}.json").exists()


@needs_repo
def test_core_semantics_groups_are_lean() -> None:
    """`docs/core-semantics.md`'s table of function groups is `Functions.groups`,
    row for row: each group of a function area has a row, and its Options column
    names exactly the group's options (#2438: `cast.num` named `float_to_int`
    where Lean read nothing). A cell that starts with "none" names none; its
    note may mention an option out of reach. The relations' rows are
    `Rel.reads`' relational options (`relationalReads`, `--options`'
    `relations`), outside the function groups: `rel.sort` named `tie_order`, and a
    `rel.fetch` row did, where no relation reads it (ruling 289 N1). `cast.dec`
    named `decimal_rescale` where `dround` and `ftod` read nothing (rulings 273
    and 278)."""
    doc = (ROOT / "docs" / "core-semantics.md").read_text(encoding="utf-8")
    lean = lean_options()
    options = {o["id"] for o in lean["options"]}
    relations = {g: os for g, os in lean["relations"].items() if g not in lean["groups"]}
    rows = re.findall(r"^\| ([a-z]+) \| `([a-z0-9._]+)` \| .* \| (.*) \|$", doc, re.M)
    assert {g for area, g, _ in rows if area != "relations"} == set(lean["groups"])
    assert {g for area, g, _ in rows if area == "relations"} == set(relations)
    for area, group, cell in rows:
        named = [] if cell.startswith("none") else re.findall(r"`([a-z0-9_]+)`", cell)
        lean_group = relations if area == "relations" else lean["groups"]
        assert {o for o in named if o in options} == set(lean_group[group]), group


@needs_repo
@pytest.mark.parametrize(
    ("engine", "status"), [("duckdb", "native"), ("polars", "refused"), ("spark", "refused")]
)
def test_each_profile_states_its_own_double_to_decimal(engine: str, status: str) -> None:
    """A double cast to a decimal reads `decimal_rescale` (ruling 278): DuckDB's
    profile takes the reference's cast, so its generated lowering writes the
    native one; Polars's rounds the product half to even and Spark's rounds within
    one unit, so their lowerings refuse it rather than write the native cast."""
    name = {"duckdb": "DuckDB", "polars": "Polars", "spark": "Spark"}[engine]
    table = ROOT / "engines" / engine / "Sverify" / name / "LoweringOn" / "Table.lean"
    rows = re.findall(r'\("UnFn\.ftod", "([a-z]+)"', table.read_text(encoding="utf-8"))
    assert rows == [status]


@pytest.mark.parametrize("profile", sorted(fns.CHOICES))
def test_choices(profile: str) -> None:
    """Each profile chooses, for every group and option, behaviours the core allows."""
    for (group, option), c in fns.CHOICES[profile].items():
        assert group is None or group in fns.GROUPS
        assert c.behaviours and set(c.behaviours) <= set(fns.OPTIONS[option].core), option
        assert c.default is None or set(c.default) <= set(c.behaviours), option
    for group, options in fns.GROUPS.items():
        for option in options:
            fns.choice(profile, group, option)


@pytest.mark.parametrize("group", ["fp.pow", "fp.atan2", "fp.elem", "fp.log"])
def test_lift_profiles_agree(group: str) -> None:
    """The options the lift writes are its profile's choice: DuckDB's one
    behaviour, the reference's default."""
    for name, p in DUCKDB_SQL.profiles.items():
        fixed = {"on_domain_error": p.domain_error, "on_log_zero": p.log_zero}
        for option in fns.GROUPS[group]:
            if option not in fixed:
                continue
            # The portable lift's choices are the reference profile's rows.
            c = fns.choice("reference" if name == "portable" else name, group, option)
            assert (fixed[option],) == (c.default or c.behaviours), (name, option)


def test_consumers_exist() -> None:
    """The SQL dialects, SQLGlot nodes and Ibis operations the rows name exist."""
    for f in fns.FUNCTIONS:
        assert set(f.sql) <= DIALECTS, f.name
        assert not f.expr or f.sql, f.name
        assert all(isinstance(getattr(ops, n, None), type) for n in f.ibis), f.name
        assert all(isinstance(getattr(sge, n, None), type) for n in f.lift), f.name
        assert not (f.expr or f.call) or f.op, f.name
