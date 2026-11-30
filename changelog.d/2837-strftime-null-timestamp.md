### `strftime` of a NULL timestamp is NULL for every format

On DuckDB and Spark, `strftime(ts, fmt)` with a format that reads no part of the timestamp (`'%%'`, plain text, or `''`) gave the format's text for a NULL `ts`. It is now NULL, as the reference has it and as Polars gave it, and so is the SQL sverify writes for Snowflake ([#2837](https://github.com/AlexanderNenninger/substrait-lean/issues/2837)).
