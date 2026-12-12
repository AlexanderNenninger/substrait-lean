### A SQL step names the extra its engine needs

`sverify.sql(..., semantics="polars")` or `dialect="spark"`, where that
engine's extra is not installed, now raises `ImportError` with
`pip install 'sverify[<engine>]'`, as `verify` and `connect` do. It raised
`ValueError` listing the installed semantics or dialects
([#3390](https://github.com/AlexanderNenninger/sverify/issues/3390)).
