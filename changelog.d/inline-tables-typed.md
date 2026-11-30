### `sverify.testing.inline_tables` reads nested columns right

`inline_tables` gave an empty list or a NULL the type of its Python value, not its column's, and inlined every value of a row where the plan reads fewer columns: with a nested column the checker called the plan ill-formed. Each value now takes its column's type from the read, and a row may be a mapping from column name to value, of which the columns the plan reads are taken ([#2715](https://github.com/AlexanderNenninger/substrait-lean/pull/2715)).
