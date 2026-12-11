# Add an engine from outside

A package outside this repository can give sverify an engine: a profile to verify plans under, a runner for them, a SQL dialect to write or read, or any of the three. This page is for an engine author who has a Python package (and, for a profile, a Lean package) and wants sverify to find it. It takes the entry point, the plugin object and the checks that keep it in step with sverify. The in-tree engines [`sverify-duckdb`](../engines/duckdb/README.md), [`sverify-polars`](../engines/polars/README.md) and [`sverify-spark`](../engines/spark/README.md) register through the same interface, and private plugins use the same API.

The interface is documented and outside the 1.x promise: it may change in a minor release, and each change bumps `PLUGIN_API` ([stability](stability.md#the-python-api)).

## Choose what the engine brings

Each part is optional, and a plugin brings only the ones its engine has ([the plugin's fields](engine-profiles.md#engine-profiles-from-outside)):

- a profile: a Lean package that proves the engine sound, and a checker built over it. With it installed, `verify(semantics="<engine>")` checks under the profile and `sverify.routes.choose` routes plans to the engine;
- a runner: `sverify.engines.run` runs plans on the engine, and a `Connection` takes it when it is `local`;
- a SQL dialect: `Node.to_sql` and `Report.to_sql` write it;
- a SQL front-end: `sverify.sql(dialect=...)` and `sverify check --dialect` read it.

An engine with a dialect and no profile gets the reference's translation, with no class claimed. [`sverify-fabric`](../engines/fabric/README.md) is that case: a T-SQL front-end, `profile=False`, no runner.

## Register the plugin

Declare the plugin in the package's entry points. The group `sverify.profiles` is the only place sverify looks for engines:

```toml
# skip: a package's pyproject.toml, not a Python example
[project.entry-points."sverify.profiles"]
myengine = "my_package:PLUGIN"
```

[`sverify-duckdb`'s `pyproject.toml`](../engines/duckdb/pyproject.toml) does the same with `duckdb = "sverify_duckdb:PLUGIN"`.

In `my_package/__init__.py`, check the interface before anything else. A build from `main` carries its release's version number, so a version pin cannot tell it from PyPI's sverify, and the check names the mismatch in place of a `TypeError` deep in a run:

```python
# skip: needs a package that installs beside sverify
from sverify import _meta

if getattr(_meta, "PLUGIN_API", None) != 7:
    raise ImportError(
        "my-package needs a sverify of its own build: "
        "install both from the same release (`pip install -U sverify my-package`)"
    )

from sverify.profiles import ProfilePlugin, Setting, SQLFrontEnd

PLUGIN = ProfilePlugin(
    "myengine",
    title="My Engine",
    sql=SQLFrontEnd("myengine", lift_myengine),
)
```

The check and the plugin follow [`sverify_fabric/__init__.py`](../engines/fabric/src/sverify_fabric/__init__.py), the smallest of the in-tree ones; `7` is the value of `PLUGIN_API` in [`sverify/_meta.py`](../python/src/sverify/_meta.py) at the time of writing. [`sverify.profiles.ProfilePlugin`](https://github.com/AlexanderNenninger/sverify/blob/main/python/src/sverify/profiles.py) documents each field in its docstring, and `SQLFrontEnd` says what `lift` takes and returns.

Pin the sverify version the package was built for in its dependencies. Two entry points of one engine merge field by field, so a package may add a profile to an engine whose dialect another ships; two that set a field differently warn, and the first one wins.

## Add a runner and a dialect

Give the plugin a runner and a dialect to run and write plans. [`sverify_duckdb`'s `PLUGIN`](../engines/duckdb/src/sverify_duckdb/__init__.py) sets, among others:

- `runner`: `runner(con, plan_json, session, *, keep, finite, tie_free)` runs a plan in Lean's written form over a `Connection`'s tables;
- `dialect`: a callable without arguments that returns the `sverify.sql.Dialect` that `to_sql` writes (DuckDB's `_dialect` returns `DUCKDB`);
- `settings`: the engine settings the profile assumes (`Setting`), checked before a routed run;
- `installed_version` and `read_settings`: what a route checks the run against;
- `functions`, `window_functions`, `refuses` and `guards`: the functions the engine runs that not every engine runs, and the ones it refuses with a reason;
- `store`: the engine's state store, where an incremental view keeps its state. Without it, a view refreshed on the engine is an error.

A runner takes no secrets as values. A plugin lists them in `credentials`, and the run passes each as a `Secret` that the runner resolves when it connects ([credentials](how-to-credentials.md)).

## Add a profile

A profile has a Lean side. The package requires this repository, proves its engine sound, states its entry and builds a checker over `builtinEntries ++ [its entry]`, which the plugin names in `checker`. The template [`docs/templates/engine/`](templates/engine/outside/lakefile.lean) is that package without its engine, and [`DummyEngine.lean`](templates/engine/SubstraitCheckExamples/DummyEngine.lean) is the file to copy. [Engine profiles from outside](engine-profiles.md#engine-profiles-from-outside) walks through the Lean side, and the [Outside engine workflow](../.github/workflows/outside-engine.yml) builds the template outside the workspace.

A plugin that brings a checker has a profile; one that does not sets `profile=True` only where sverify's own checker has the engine's profile, as the in-tree engines do. `$SVERIFY_CHECKER` still takes precedence over a plugin's checker.

## Record facts and replays

Sverify reads no facts when it runs. Facts are the evidence the profile is built from, one JSON document each in `<engine>/facts/`, in the format of [`fact.schema.json`](../engines/fact.schema.json) ([what a fact is](https://github.com/AlexanderNenninger/sverify/blob/main/engines/README.md#what-a-fact-is)). A plugin names a fact where a rule depends on one: `context_fact` for `CURRENT_TIMESTAMP` and `CURRENT_DATE`, `refuses` for a function the engine refuses. The in-tree engines keep their replays beside their facts (`engines/duckdb/replay/`), which the repository's maintainers' tooling reads.

## Test it

Test the plugin in the way the repository's own tests do: [`test_profile_plugins.py`](../python/tests/test_profile_plugins.py) installs a plugin object in place of an entry point and checks that its profile, routes, settings, runner and store are used. Installed engines also run under the pytest fixture `sv_engine` ([production](how-to-production.md)).

## Next

The "Plugin API" section of the API reference has each field's docstring.
