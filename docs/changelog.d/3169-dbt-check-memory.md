### `sverify-dbt check` keeps its memory flat on large projects

`sverify-dbt check` no longer plans each model through a chain of views of the
models it reads, which grew without bound with a project's depth. On tuva (571
models) a check peaked above 10 GB per chunk of 150 models; it now peaks at
0.3 GB
([#3169](https://github.com/AlexanderNenninger/substrait-lean/issues/3169)).
