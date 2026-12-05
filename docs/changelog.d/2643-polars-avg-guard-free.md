### A decimal `AVG` can run guard-free on Polars

A verified plan with a decimal `AVG` of bounded values can run on Polars without
its per-row checks: the model of Polars now divides the sum by the count before
rescaling it, as Polars does ([#2643](https://github.com/AlexanderNenninger/substrait-lean/issues/2643)).
