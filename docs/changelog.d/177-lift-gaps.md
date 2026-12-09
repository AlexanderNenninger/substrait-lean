### More of DuckDB's SQL lifts

- `FROM t, UNNEST(l) AS u(x)` and `CROSS JOIN UNNEST(…)`: an UNNEST joined
  laterally, as the select-list UNNEST reads it.
- `||` with an integer or boolean operand, which DuckDB casts to VARCHAR.
- `string_agg(DISTINCT …)` and `LISTAGG(DISTINCT …)` without an ORDER BY.
  sverify proves plans with them; writing them back to SQL is not supported
  yet ([#177](https://github.com/AlexanderNenninger/substrait-lean/issues/177)).
