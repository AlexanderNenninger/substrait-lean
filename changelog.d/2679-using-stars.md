### Stars after a `USING` or `NATURAL` join are refused where SQLGlot loses columns

SQLGlot expands `a.*, b.*` over a `NATURAL JOIN`, and `*` over a `USING` or `NATURAL` join followed by another join, to fewer columns than DuckDB and Spark give: it drops the second key column. Sverify's SQL lift read the query as SQLGlot does, so its plan had other columns than the engine's result. The lift now refuses these stars and asks for the column list ([upstream/bugs/SG-15.json](upstream/bugs/SG-15.json), [#2679](https://github.com/AlexanderNenninger/substrait-lean/issues/2679)).
