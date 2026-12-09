### `openlineage` requires only what the checker proves

`Upstream.requires` takes a `sverify_contract` facet's claim only where the
checker proves it of the facet's exported plan: a SQL condition as the facet
writes it, over the dataset's schema, and a key or a row bound as the export
states it. A claim edited after the facet was written used to pass on its
label alone; it is now an assertion
([#3127](https://github.com/AlexanderNenninger/substrait-lean/issues/3127)).
`Upstream.schema` reads a warehouse's type names as the warehouse names them,
by the dataset's namespace: BigQuery's `INTEGER` and `FLOAT` are 64 bits.
