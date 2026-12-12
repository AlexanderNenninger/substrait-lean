### T-SQL lift: joins, `MIN`, `MAX`, `COALESCE` and scalar subqueries

`sv.sql(..., dialect="tsql")` from the unpublished `sverify-fabric` package
(#3016) reads `[INNER] JOIN` and `LEFT [OUTER] JOIN` with an `ON`, `MIN` and
`MAX` of integers, `COALESCE` of integers and scalar subqueries, each resting
on a Fabric fact. `RIGHT`, `FULL` and `CROSS` joins, `APPLY`, comma joins,
`USING` and `ISNULL` are refused, naming #3016.
