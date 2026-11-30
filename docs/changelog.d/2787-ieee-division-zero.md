### IEEE division by a zero raises under every semantics

A double divided by a zero now raises under `semantics="duckdb"` too, as it does under the
default semantics: its `±inf` would tell `0.0` from `-0.0`
([D76](docs/decisions.md#d76-the-reference-raises-where-a-zeros-member-decides-the-result),
[#2787](https://github.com/AlexanderNenninger/substrait-lean/issues/2787)). DuckDB SQL `x / y` of
doubles therefore needs `y != 0.0`, stated in `requires` or ruled out by `NULLIF(y, 0)` or a
filter. `inf / inf` stays NaN under DuckDB's semantics.
