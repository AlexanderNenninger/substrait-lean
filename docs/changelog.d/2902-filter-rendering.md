### First, last and lists on DuckDB and Spark rest on a proof

DuckDB's and Spark's `first` and `last`, and DuckDB's `list`, keep a NULL among a group's values, where sverify's reference skips it. The SQL writers used to drop those NULLs themselves. They now write the reference's own filter as the aggregate's `FILTER (WHERE …)`. Spark's `first` and `last`, and DuckDB's `list`, are proved routes now and no longer cite [#2902](https://github.com/AlexanderNenninger/substrait-lean/issues/2902). DuckDB's `first` and `last` stay tracked there, since a window can't carry the filter.
