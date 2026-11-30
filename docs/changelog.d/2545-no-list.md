### `MIN` and `MAX` without lists are proved under an engine's profile

`verify(semantics="polars")` and `semantics="spark"` now prove a plan that takes `MIN` or `MAX` where no list or struct occurs anywhere in the plan. Where a NULL element sorts in a list matters only when a value is a list, so the option is never reached there, and the report names the basis `no list` (`Report.meaning.bases`). On the Ibis catalogue this proves five more plans on Polars (13 to 18 of 54) and nine more on Spark (31 to 40) ([#2545](https://github.com/AlexanderNenninger/substrait-lean/issues/2545)).
