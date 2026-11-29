### Ibis: `find_in_set` of NULL is NULL

`s.find_in_set(values)` gave -1 for a NULL `s`, as Ibis's DataFusion SQL does, where Ibis on DuckDB gives NULL. A verified filter on `find_in_set(...) == -1` kept the NULL rows Ibis drops. It now gives NULL there, and a NULL among the values no longer matches ([#2688](https://github.com/AlexanderNenninger/substrait-lean/issues/2688)).
