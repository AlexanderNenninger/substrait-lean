### DuckDB: an integer or decimal equal to a decimal of a higher scale is NULL for a NULL operand

On DuckDB, sverify wrote `a = 1.5` for a BIGINT or INT `a` (and any equality across decimal scales) so that it gave `false` for a NULL `a`, where the plan states NULL. A verified `a <> 1.5`, or `NOT (a = 1.5)`, kept the rows where `a` is NULL. The comparison is now NULL there, and its SQL is about half as long ([#2664](https://github.com/AlexanderNenninger/substrait-lean/issues/2664)).
