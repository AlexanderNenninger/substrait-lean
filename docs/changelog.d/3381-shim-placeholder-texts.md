### Route lines say what nine more shims do

A route line used to print nine shims by their keys, such as `int sum
decimal` and `writer sort`. It now says what each one does, for example
"an integer SUM written over exact decimals" or "the group's rows sorted by
the writer". The nine are Polars's NaN-aware `MAX`, DuckDB's list
comparison and integer mean, Spark's integer sum and mean, its decimal cast
and negation, its sort before `FIRST`, `LAST` and list aggregates, and the
quantile guard every engine shares.
