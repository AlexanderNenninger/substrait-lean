### `CURRENT_TIMESTAMP` and `CURRENT_DATE` are proved non-null

A query's `now()`, `CURRENT_TIMESTAMP`, `CURRENT_DATE` and `today()`, and
Ibis's `ibis.now()` and `ibis.today()`, are now proved never NULL, so an
audit column such as `current_timestamp as loaded_at` meets `not_null`.
The context source has one non-null row. The analysis now carries a lower
bound on a relation's rows (`Rel.minRows`), and a scalar subquery over an
input with a row keeps its value's nullability. Inputs of your own state no
lower bound, so a scalar subquery over them stays nullable
([#3255](https://github.com/AlexanderNenninger/substrait-lean/issues/3255)).
