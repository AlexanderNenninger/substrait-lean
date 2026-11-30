### The DuckDB SQL lift reads a zero's sign as DuckDB does

A bare `-0.0` beside a `DOUBLE` (`CASE WHEN x > 0 THEN -0.0 ELSE x END`, `x * -0.0`) is a
`DECIMAL`, whose one zero DuckDB casts to `+0.0`; the lift gave `-0.0`. A negated constant
double (`-0.0::DOUBLE`) is IEEE's `-0.0`; the checker folded it to `+0.0`. Both now match
DuckDB, which matters where an observation reads a zero's sign (`zeros="exact"`)
([#2799](https://github.com/AlexanderNenninger/substrait-lean/issues/2799)).
