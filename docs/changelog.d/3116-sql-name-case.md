### SQL output columns keep their case

`sv.sql` names each output column as DuckDB does: with the case of its definition, a table's column or an alias as written. Before, the lift lowercased every name, so `SELECT "RegionID" …` gave a column `regionid`, and a contract naming `RegionID` failed with `unique() names unknown columns` ([#3116](https://github.com/AlexanderNenninger/substrait-lean/issues/3116)). Names still resolve without case. Code that read the lowercased names of a mixed-case query needs the names DuckDB gives.
