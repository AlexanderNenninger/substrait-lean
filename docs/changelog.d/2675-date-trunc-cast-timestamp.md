### `date_trunc` of a date cast to a timestamp is a timestamp

A plan with `date_trunc(unit, CAST(d AS TIMESTAMP))` over a DATE `d` was read as the date's truncation: it gave a DATE where the plan states a TIMESTAMP, and refused the units below a day. It now truncates the timestamp, for every unit, as DuckDB does ([#2675](https://github.com/AlexanderNenninger/substrait-lean/issues/2675)).
