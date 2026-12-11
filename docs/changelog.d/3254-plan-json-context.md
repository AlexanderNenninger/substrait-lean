### `plan_json` of an Ibis expression reads the context too

`plan_json` of an Ibis expression that calls `ibis.now()` or `ibis.today()` now
gives the plan `verify` checks, a scalar subquery over the context source,
instead of refusing it
([the context source](decisions.md#d80-environment-values-are-inputs-the-context-source)).
Under Polars's semantics it stays refused
([#3254](https://github.com/AlexanderNenninger/substrait-lean/issues/3254)).
