### Date arithmetic no longer reads `time_interval_months`

`time_interval_months` is the choice for months added to a TIME, which sverify refuses. Its scope covered every date and timestamp addition, so under an engine's own profile (`semantics="polars"`, `"spark"`) the value of `date + INTERVAL n MONTH` was left open. The option now applies to no call. Plans verified under the portable semantics are unchanged ([#2545](https://github.com/AlexanderNenninger/substrait-lean/issues/2545)).
