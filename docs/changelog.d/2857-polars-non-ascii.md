### Polars raises on non-ASCII text where engines differ

Polars now raises where the reference and DuckDB raise: `ascii`, `reverse`, a regular expression with `\d`, `\w`, `\s` or `\b`, and `ILIKE` of text that is not ASCII, and `upper` or `lower` of a character the engines map differently ([#2857](https://github.com/AlexanderNenninger/substrait-lean/issues/2857)). Before, it returned its own value. A plan whose text is declared ASCII has these checks proved away.
