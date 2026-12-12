## profiles.Runtime


Runs plans on an engine and keeps an incremental pipeline's state there


Usage

``` python
profiles.Runtime()
```


(#1189): the part of a plugin that holds data. The plugin names the class; sverify makes an instance where a pipeline needs the engine's state (`sverify._store.store_for`) and reads the rest from the class.

The class says what the engine runs, each None where it does not:

- `run(con, plan_json, session, *, keep, finite, tie_free)` runs a plan in Lean's written form over a [Connection](engines.Connection.md#sverify.engines.Connection)'s tables, with `session` the object `session` recognised (None: the engine's own); [sverify.engines.run](engines.run.md#sverify.engines.run) runs plans with it.
- `run_tables(plan_json, tables, *, guard_free=False, finite=True)` runs one over Arrow tables by name. `guard_free=True` leaves out the per-row checks a `guard_free` contract report discharged, keeping the assumed issues' checks ([Profile.guard_free_theorem](profiles.Profile.md#sverify.profiles.Profile.guard_free_theorem)). [finite](sql.Dialect.md#sverify.sql.Dialect.finite) is a `Finite`: True checks every overflow to ±∞, False none, and "aggregates" only a `SUM`'s or `AVG`'s. For [sverify.partition.run_sharded](engines.run_sharded.md#sverify.engines.run_sharded) and guard-free runs.
- `fallbacks(plan, tables)`: the nodes of a plan (Lean's written form, parsed) the engine runs outside its chosen executor over these tables (Polars's in-memory nodes of a streaming plan). A route records them; `streaming="require"` refuses a plan with any.
- `session(obj)`: whether `obj` is a session of the engine passed as `engine=` in place of its name (a Spark session).
- `version()`: the engine version this process runs, where it can tell.
- `read_settings(names, session)`: the values of the named settings in `session` (None: the session the next run uses); empty where it cannot tell yet. None: they are read where the engine runs.
- `restore(setting)`: how the user puts a setting back.
- `refuse_declared_types(backend, table_op)` refuses an Ibis base table of the engine's backend by the types the engine declares for its columns, which Ibis may type as another kind (DuckDB's ENUM is `string` to Ibis), raising `ValueError` with the exit. Called once for each base table of an expression that [to_substrait](Node.to_substrait.md#sverify.Node.to_substrait) compiles.

`local`: a [Connection](engines.Connection.md#sverify.engines.Connection) takes the engine as the one it runs plans on. `modules`: the modules a run needs ([sverify.testing.installed_engines](testing.installed_engines.md#sverify.testing.installed_engines)). [credentials](Node.credentials.md#sverify.Node.credentials): the secrets [run](Report.run.md#sverify.Report.run) takes, by keyword, each with the name the caller's configuration looks it up by ([sverify.io.Secret](io.Secret.md#sverify.io.Secret), \#775). A run passes each as a [Secret](io.Secret.md#sverify.io.Secret) (the caller's own reference where `sverify.engines.run(credentials=)` gives one), so the runner reads the value through the configured resolver when it connects and no value passes through sverify.

An instance is the engine's state store. `S` is the engine's own handle on a weighted table (`Resident` for a table DuckDB holds, `sverify._parts.PartsState` for Polars and Spark), opaque to sverify. The invariant: state stays a handle. The operations take and give back handles, so the state stays where the engine keeps it; only answers cross into concrete data (a count, whether a weight is negative, how many buckets were retired, a bounded set of violating keys), and the rows a sink writes at the end.

`keep`: whether merges leave their result where the engine holds it.


## Methods

| Name | Description |
|----|----|
| [apply()](#apply) | For each `(state, change, merged)`, all or none: replace the rows |
| [copy()](#copy) | A state with the rows of `z` that a later [apply](io.StaticSource.md#sverify.io.StaticSource.apply) leaves alone: |
| [expanded()](#expanded) | Each row as many times as its weight. |
| [has_negative()](#has_negative) | Does a row of `z` have a negative weight? |
| [kept()](#kept) | A weighted Arrow table as the store's state: the table itself, for |
| [merge()](#merge) | The weighted tables `a` and `b` added up by the merge [plan](io.Stored.md#sverify.io.Stored.plan) |
| [negated()](#negated) | `z` with every weight negated. |
| [prune()](#prune) | [rows](io.Fact.md#sverify.io.Fact.rows) as the store holds a table that keeps only the columns `keep` |
| [reads()](#reads) | Whether [engine](io.Stored.md#sverify.io.Stored.engine) (a name, or a session the plugin recognises) reads |
| [retire()](#retire) | Drop the rows of `view.state` whose bucket [column](types.Issue.md#sverify.types.Issue.column) starts at or |
| [weighted()](#weighted) | [rows](io.Fact.md#sverify.io.Fact.rows) (a batch the engine read) with the weight `weight` on |
| [widen()](#widen) | [rows](io.Fact.md#sverify.io.Fact.rows) (an expanded state of pruned rows, [prune](profiles.Runtime.md#sverify.profiles.Runtime.prune)) with every column |
| [with_keys()](#with_keys) | The rows of `z` whose [columns](types.Counterexample.md#sverify.types.Counterexample.columns) equal a row of `keys` (the same |
| [without_keys()](#without_keys) | The rows of `z` whose [columns](types.Counterexample.md#sverify.types.Counterexample.columns) equal no row of `keys`: the rows |

------------------------------------------------------------------------


#### apply()


For each `(state, change, merged)`, all or none: replace the rows


Usage

``` python
apply(updates)
```


of `state` equal to a row of [change](io.SinkChange.md#sverify.io.SinkChange.change) by `merged`, in place. Only a store whose states are changed in place (`keep`) has it.


------------------------------------------------------------------------


#### copy()


A state with the rows of `z` that a later [apply](io.StaticSource.md#sverify.io.StaticSource.apply) leaves alone:


Usage

``` python
copy(z)
```


`z` itself, for a store whose states are never changed in place.


------------------------------------------------------------------------


#### expanded()


Each row as many times as its weight.


Usage

``` python
expanded(z)
```


------------------------------------------------------------------------


#### has_negative()


Does a row of `z` have a negative weight?


Usage

``` python
has_negative(z)
```


------------------------------------------------------------------------


#### kept()


A weighted Arrow table as the store's state: the table itself, for


Usage

``` python
kept(table)
```


a store that holds Arrow tables.


------------------------------------------------------------------------


#### merge()


The weighted tables `a` and `b` added up by the merge [plan](io.Stored.md#sverify.io.Stored.plan)


Usage

``` python
merge(plan, schema, a, b, *, keep)
```


(`sverify._state.Merger`: its tables are `MERGE_A` and `MERGE_B`), run on the store's engine: the result as the store's state with `keep`, else an Arrow table. Raises [Unsupported](sql.Unsupported.md#sverify.sql.Unsupported) where the engine refuses the plan.


------------------------------------------------------------------------


#### negated()


`z` with every weight negated.


Usage

``` python
negated(z)
```


------------------------------------------------------------------------


#### prune()


[rows](io.Fact.md#sverify.io.Fact.rows) as the store holds a table that keeps only the columns `keep`


Usage

``` python
prune(rows, keep)
```


(#1329, reduction 2): here, the others NULL, which Parquet stores at almost no cost. `WEIGHT` stays.


------------------------------------------------------------------------


#### reads()


Whether [engine](io.Stored.md#sverify.io.Stored.engine) (a name, or a session the plugin recognises) reads


Usage

``` python
reads(scan, engine)
```


`scan`, a table format's version as its files, itself, so that a pipeline holds such a source as those files and keeps no copy of it (#2907). Default: no.


------------------------------------------------------------------------


#### retire()


Drop the rows of `view.state` whose bucket [column](types.Issue.md#sverify.types.Issue.column) starts at or


Usage

``` python
retire(view, column, cutoff)
```


before `cutoff` (`sverify._retention`); returns how many buckets.


------------------------------------------------------------------------


#### weighted()


[rows](io.Fact.md#sverify.io.Fact.rows) (a batch the engine read) with the weight `weight` on


Usage

``` python
weighted(rows, weight=1)
```


every row.


------------------------------------------------------------------------


#### widen()


[rows](io.Fact.md#sverify.io.Fact.rows) (an expanded state of pruned rows, [prune](profiles.Runtime.md#sverify.profiles.Runtime.prune)) with every column


Usage

``` python
widen(rows, schema)
```


of [schema](Node.schema.md#sverify.Node.schema), a column [prune](profiles.Runtime.md#sverify.profiles.Runtime.prune) dropped as NULL: here, [rows](io.Fact.md#sverify.io.Fact.rows) as they are.


------------------------------------------------------------------------


#### with_keys()


The rows of `z` whose [columns](types.Counterexample.md#sverify.types.Counterexample.columns) equal a row of `keys` (the same


Usage

``` python
with_keys(z, columns, keys)
```


number of columns, in order), NULLs equal.


------------------------------------------------------------------------


#### without_keys()


The rows of `z` whose [columns](types.Counterexample.md#sverify.types.Counterexample.columns) equal no row of `keys`: the rows


Usage

``` python
without_keys(z, columns, keys)
```


[with_keys](profiles.Runtime.md#sverify.profiles.Runtime.with_keys) leaves out.
