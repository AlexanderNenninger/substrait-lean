### `ibis.now()` and `ibis.today()` read the context on every path

`plan_json`, `sv.sql` over an Ibis table and an incremental view in Ibis read
`ibis.now()` and `ibis.today()` as the context's columns wherever `verify`
does, and give the plan `verify` checks
([the context source](decisions.md#d80-environment-values-are-inputs-the-context-source)).
They used to refuse them, so a pipeline that called `now()` passed `verify` and
was then refused when it was planned or first refreshed. An Ibis view that reads
the context is recomputed on every refresh and says why, as a SQL view does.
Under Polars's semantics, or with tables bound to Polars, every path still
refuses them
([#3254](https://github.com/AlexanderNenninger/substrait-lean/issues/3254)).
