### `ibis.now()` and `ibis.today()` read the context in `sv.sql` and incremental views

`sv.sql` over an Ibis table and an incremental view in Ibis read `ibis.now()`
and `ibis.today()` as the context's columns wherever `verify` does
([the context source](decisions.md#d80-environment-values-are-inputs-the-context-source)).
They used to refuse them, so a pipeline that called `now()` passed `verify` and
was then refused when it was planned or first refreshed. An Ibis view that reads
the context is recomputed on every refresh and says why, as a SQL view does. A
run of a plan that reads the context with nothing bound now says so. Under
Polars's semantics, or with tables bound to Polars, they stay refused
([#3254](https://github.com/AlexanderNenninger/substrait-lean/issues/3254)).
