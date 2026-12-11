### Window aggregates over a RANGE frame need no key

A window's `MIN`, `MAX`, `SUM`, `AVG` or variance over the whole partition, or
over a `RANGE` frame (SQL's default frame under an `ORDER BY`, as in a running
`SUM(v) OVER (ORDER BY t)`), gives the same rows however its ties are broken,
as `RANK` and `DENSE_RANK` already did. Such a window over an input with no
key, a `UNION ALL` for instance, is now deterministic, and the report drops its
"rows may tie" note. A `ROWS` frame still depends on ties
([#471](https://github.com/AlexanderNenninger/sverify/issues/471)).
