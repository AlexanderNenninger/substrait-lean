### More of DuckDB's SQL lifts

- `FROM t, UNNEST(l) AS u(x)` and `CROSS JOIN UNNEST(…)`: an UNNEST joined
  laterally, as the select-list UNNEST reads it.
- `||` with an integer or boolean operand, which DuckDB casts to VARCHAR.
- `CAST(x AS BOOLEAN)` of an integer: `x <> 0`.
- `string_agg(DISTINCT …)` and `LISTAGG(DISTINCT …)` without an ORDER BY.
  sverify proves plans with them; writing them back to SQL is not supported
  yet ([#177](https://github.com/AlexanderNenninger/substrait-lean/issues/177)).

### Fixed

- `ORDER BY i` below `SELECT i::VARCHAR` (or another cast or expression of
  `i` without an alias) sorts by the column `i`, as DuckDB does, not by the
  cast's value.
