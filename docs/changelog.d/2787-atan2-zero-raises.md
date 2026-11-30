### `atan2` of a zero and a non-positive `x` raises

`atan2(y, x)` now raises a domain error where `y` is `0.0` or `-0.0` and `x` is zero or negative:
there the result, `±π` or `±0`, depends on which zero `y` is
([D76](docs/decisions.md#d76-the-reference-raises-where-a-zeros-member-decides-the-result),
[#2787](https://github.com/AlexanderNenninger/substrait-lean/issues/2787)). `verify` infers the
precondition, and the SQL sverify writes raises on such a row. Under `semantics="duckdb"` and the
other engines' semantics the engine's own value stays.
