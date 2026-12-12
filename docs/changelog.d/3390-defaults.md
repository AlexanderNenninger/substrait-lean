### Breaking: one meaning for an unstated engine, dialect and semantics

- `sv.transform` takes `sv.verify`'s default semantics. Unstated, the semantics
  is the one every `sv.sql` step of the body names, else `"portable"`. A body
  whose SQL is all `sv.sql(..., semantics="duckdb")` is now verified under
  DuckDB's semantics, as `sv.verify` of the same expression already was, so its
  verdict can change.
- The engine that runs a plan where none is named is the one whose plugin says
  it is the default, or else the only engine installed. With several engines
  and no single default, running a plan without naming an engine raises
  `ValueError` and names them, where before it took whichever was found first.
- `Report.to_sql()`, `Node.to_sql()`, `Report.route()` and
  `sverify.testing.assert_contract()` default to that engine, as `Report.run`,
  `Node.refresh` and `sv.connect` do. Where DuckDB is installed this gives the
  same result as before.

The dialect `sv.sql` reads stays `"duckdb"`: the meaning of a query never
depends on what is installed
([upgrading](upgrading.md#after-010),
[#3390](https://github.com/AlexanderNenninger/sverify/issues/3390)).
