## profiles.ProfilePlugin


An engine, as sverify needs it: its profile, its runner and its SQL


Usage

``` python
profiles.ProfilePlugin(
    engine,
    versions=(),
    translation="",
    checker=None,
    settings=(),
    shim_text=dict(),
    installed_version=None,
    restore=None,
    runner=None,
    credentials=dict(),
    rows="sequence",
    local=False,
    session=None,
    modules=(),
    read_settings=None,
    dialect=None,
    title="",
    functions=frozenset(),
    window_functions=frozenset(),
    refuses=dict(),
    guards=(),
    run_tables=None,
    guard_free_theorem="",
    profile=None,
    fallbacks=None,
    floor_division=False,
    store=None,
    refuse_declared_types=None,
    context_fact="",
    context_refused="",
    context_native=dict(),
    default=False,
    sql=None
)
```


dialect, each optional. This is the plugin interface; sverify's own engines use it as a package from outside does.


## Parameter Attributes


`engine: str`  
The engine's name, the profile's in the checker's tables.

`versions: tuple[str, …] = ()`  
The engine versions its facts were probed at. Empty for a profile the checker carries the versions of (sverify's own) or an engine without one.

`translation: str = ``""`  
The translation from the reference to the engine, with what makes it sound, as a route line names it. Empty: no translation of its own, so a route takes the reference's.

`checker: str | Path | None = None`  
A `substrait-check` built over the built-in profiles and this one; None to use sverify's own.

`settings: tuple[Setting, …] = ()`  
The engine settings the profile assumes, checked before a routed run.

`shim_text: Mapping[str, str] = dict()`  
What each of its shims does, as a route line says it.

`installed_version: Callable[[], str | None] | None = None`  
The engine version this process runs, where it can tell.

`restore: Callable[[Setting], str] | None = None`  
How the user puts a setting back.

`runner: Runner | None = None`  
Runs a plan in Lean's written form over a [Connection](engines.Connection.md#sverify.engines.Connection)'s tables: `runner(con, plan_json, session, *, keep, finite, tie_free)`, with [session](profiles.ProfilePlugin.md#sverify.profiles.ProfilePlugin.session) the object [session](profiles.ProfilePlugin.md#sverify.profiles.ProfilePlugin.session) recognised (None: the engine's own). None: [sverify.engines.run](engines.run.md#sverify.engines.run) does not run on the engine.

`credentials: Mapping[str, str] = dict()`  
The secrets its runner takes, by keyword, each with the name the caller's configuration looks it up by ([sverify.io.Secret](io.Secret.md#sverify.io.Secret), \#775). A run passes each as a [Secret](io.Secret.md#sverify.io.Secret) (the caller's own reference where `sverify.engines.run(credentials=)` gives one), so the runner reads the value through the configured resolver when it connects and no value passes through sverify. Empty: the runner takes none.

`rows: Literal[``"sequence", `<span class="st">`"multiset"``]`</span>` = ``"sequence"`  
What its runner and its dialect write for the rows ([to_sql](sql.to_sql.md#sverify.sql.to_sql)'s [rows](io.Fact.md#sverify.io.Fact.rows)): `"sequence"` carries Lean's row order in an ordinal column, so two statements over one input pick the same tied rows; `"multiset"` leaves ties and the rows of a `LIMIT` open, and each statement picks its own.

`local: bool = ``False`  
A [Connection](engines.Connection.md#sverify.engines.Connection) takes the engine as the one it runs plans on.

`session: Callable[[Any], bool] | None = None`  
Recognises a session of the engine passed as `engine=` in place of its name (a Spark session).

`modules: tuple[str, …] = ()`  
The modules a run on it needs ([sverify.testing.installed_engines](testing.installed_engines.md#sverify.testing.installed_engines)).

`read_settings: Callable[[Sequence[str], Any], Mapping[str, Any]] | None = None`  
The values of the named settings in [session](profiles.ProfilePlugin.md#sverify.profiles.ProfilePlugin.session) (None: the session the next run uses); empty where it cannot tell yet. None: the settings are read where the engine runs.

`dialect: Callable[[], Any] | None = None`  
The [sverify.sql.Dialect](sql.Dialect.md#sverify.sql.Dialect) that [to_sql](sql.to_sql.md#sverify.sql.to_sql) writes for it.

`title: str = ``""`  
The engine's name as prose writes it (`"DuckDB"`); empty: [engine](io.Stored.md#sverify.io.Stored.engine).

`functions: frozenset[str] = frozenset()`  
The functions it runs that not every engine runs, by plan name (`sverify._support`): a function some engine lists here runs only on the engines that list it; any other runs everywhere.

`window_functions: frozenset[str] = frozenset()`  
The same over a window, where fewer engines run a function than as an aggregate.

`refuses: Mapping[str, tuple[str, str]] = dict()`  
The functions it refuses with a reason of their own: by plan name, the reason and what tracks it (an issue or an upstream bug).

`guards: tuple[str, …] = ()`  
The guards that raise (`sverify_raise`) its dialect writes, by the start of their message, beside the ones it runs as functions.

`run_tables: TablesRunner | None = None`  
Runs a plan in Lean's written form over Arrow tables by name: `run_tables(plan_json, tables, *, guard_free=False, finite=True)`. `guard_free=True` leaves out the per-row checks a `guard_free` contract report discharged, keeping the assumed issues' checks. [finite](sql.Dialect.md#sverify.sql.Dialect.finite) is a `Finite`: True checks every overflow to ±∞, False none, and "aggregates" only a `SUM`'s or `AVG`'s (the lens of `semantics="duckdb"`, where an operation's ±∞ is the engine's value). None: no run over tables ([sverify.partition.run_sharded](engines.run_sharded.md#sverify.engines.run_sharded), guard-free runs).

`guard_free_theorem: str = ``""`  
The theorem that covers `run_tables(..., guard_free=True)`, as the checker names it (`"guard_free_theorem"`); empty: no guard-free run.

`profile: bool | None = None`  
The checker has the engine's profile, and a plan may be verified under it (`verify(semantics=engine)`): a `--contract` request names it (`"profile"`). Unset, it is whether the plugin brings a checker of its own ([checker](profiles.ProfilePlugin.md#sverify.profiles.ProfilePlugin.checker)), which holds its profile: a profile from outside sverify needs nothing more ([verifiable](profiles.ProfilePlugin.md#sverify.profiles.ProfilePlugin.verifiable)). sverify's own engines say it, since they use sverify's checker. False for an engine that only runs plans or writes SQL.

`fallbacks: Callable[[Mapping[str, Any], Mapping[str, Any]], Sequence[str]] | None = None`  
The nodes of a plan (Lean's written form, parsed) the engine would run outside its chosen executor over these tables (Polars's in-memory nodes of a streaming plan). A route records them; `streaming="require"` refuses a plan with any. None: the engine has one executor.

`floor_division: bool = ``False`  
The engine's integer `//` and `%` floor (the remainder takes the divisor's sign): under its profile, the Ibis producer writes them as the engine computes them (`division_type: FLOOR`), and no division hint is given.

`store: Callable[[], Any] | None = None`  
Makes the engine's state store (`sverify._state.Store`): where an incremental pipeline's views keep their state on the engine, as the engine's own handles. None: the engine runs one-shot plans only, and a view refreshed on it is an error.

`refuse_declared_types: Callable[[Any, Any], None] | None = None`  
Refuses an Ibis base table (an `ops.DatabaseTable`) of the engine's backend by the types the engine declares for its columns, which Ibis may type as another kind (DuckDB's ENUM is `string` to Ibis): `(backend, table_op)`, raising `ValueError` with the exit. Called once for each base table of an expression that [to_substrait](Node.to_substrait.md#sverify.Node.to_substrait) compiles. None: Ibis's types are the engine's.

`context_fact: str = ``""`  
The engine fact that gives `CURRENT_TIMESTAMP` and `CURRENT_DATE` one value per statement (ruling 386, K4). Plans verified under its profile, and Ibis tables of its backend, read them from the context source (D80, `sverify._context`). Empty: no such fact, and they are refused.

`context_refused: str = ``""`  
The engine fact that says its Ibis backend gives each `ibis.now()` and `ibis.today()` a value of its own, so the context's one value would misstate a plan on it: `sverify._context.of_ibis` refuses them under this engine's semantics or on its backend, citing the fact (#3239). Never set with [context_fact](profiles.ProfilePlugin.md#sverify.profiles.ProfilePlugin.context_fact).

`context_native: Mapping[str, tuple[str, str]] = dict()`  
The engine's own function for each context column, at its native type, as `{column: (SQL, Arrow type)}` (`{"now": ("CURRENT_TIMESTAMP", "timestamp[us, tz=UTC]"), ...}`): [Report.to_sql](Report.to_sql.md#sverify.Report.to_sql) binds the context to them (ruling 395). Set only where the engine fact [context_fact](profiles.ProfilePlugin.md#sverify.profiles.ProfilePlugin.context_fact) says the value is never NULL as well, as the context's knowledge does (ruling 391, M5). Empty: [to_sql](sql.to_sql.md#sverify.sql.to_sql) refuses a plan that reads the context for this dialect, as an out-of-tree plugin does until it brings its own evidence. [context_fact](profiles.ProfilePlugin.md#sverify.profiles.ProfilePlugin.context_fact) alone gates the run, which binds a literal.

`default: bool = ``False`  
The engine that runs plans where none is named (`sv.connect()`, [Node.refresh()](Node.refresh.md#sverify.Node.refresh), `sverify refresh`): `sverify._engines.default`.

`sql: SQLFrontEnd | None = None`  
The SQL the engine's package reads (`sverify.sql`, `sverify check query.sql`). The semantics of the dialect is the engine's own ([engine](io.Stored.md#sverify.io.Stored.engine)), accepted only where this plugin brings the checker's profile ([verifiable](profiles.ProfilePlugin.md#sverify.profiles.ProfilePlugin.verifiable)); the front-end offers or refuses any other. None: no SQL front-end.


## Attributes

| Name | Description |
|----|----|
| [verifiable](#verifiable) | Whether a plan may be verified under the engine's profile: |

------------------------------------------------------------------------


#### verifiable


Whether a plan may be verified under the engine's profile:


`verifiable: bool`


[profile](types.Route.md#sverify.types.Route.profile), or, unset, whether the plugin brings a checker. Read here, not stored, so two entry points of one engine merge [profile](types.Route.md#sverify.types.Route.profile) as unset ([plugins](profiles.plugins.md#sverify.profiles.plugins)).
