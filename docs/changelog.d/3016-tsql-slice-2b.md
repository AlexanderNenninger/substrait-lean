### T-SQL lift: the incremental `IF object_id(…)` preamble

`sv.sql(..., dialect="tsql")` from the unpublished `sverify-fabric` package
(#3016) reads an item that opens with `DECLARE @v`, then
`IF object_id(N'S.T') IS NOT NULL BEGIN SET @v = (…) END`, as its `SET` over
`S.T`, where the `SET`'s value over an empty `S.T` is the declared one. A
verdict then holds whether `S.T` exists or not (ruling 396).
