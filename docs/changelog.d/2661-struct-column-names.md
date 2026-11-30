### Split keys and messages name the column after a struct

A table with a struct column before a plain one had its plain columns read
from the struct's field names. `run_sharded`'s `keys` and `unique` then
pointed at the wrong column, and messages named a struct field in
place of the column. Both now read a table's top-level column names
([#2661](https://github.com/AlexanderNenninger/substrait-lean/issues/2661)).
