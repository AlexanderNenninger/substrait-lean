### Check SQL files with a comment after the last statement

`sverify check` accepts a trailing comment after a query's semicolon. A file
whose query reads no input table exits with a usage error (2)
([#3133](https://github.com/AlexanderNenninger/substrait-lean/issues/3133)).
