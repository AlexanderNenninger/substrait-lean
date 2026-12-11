### Snowflake integers in OpenLineage read as 38-digit decimals

A Snowflake dataset's `NUMBER`, `NUMBER(p, 0)`, `INTEGER`, `BIGINT` and the
other integer names are now read as `decimal(38, 0)` (or `decimal(p, 0)`),
which is what Snowflake stores. Ibis's type map read them as int64 or
narrower, so a precondition could be proved under bounds that a value past
int64 breaks (#3165).
