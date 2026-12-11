### A correlated scalar subquery of an aggregate lifts

The SQL lift reads a correlated scalar subquery of `count`, `sum`, `avg`, `min` and
`max`, correlated by equalities with the outer query's columns, as TPC-H q2, q17 and q20
write it: `l_quantity < (SELECT 0.2 * avg(l_quantity) FROM lineitem WHERE l_partkey =
p_partkey)`. It becomes a left join with the aggregates grouped by the keys, which keeps
each outer row once and reads `count` as 0 where no row matches, as the subquery does
([#3119](https://github.com/AlexanderNenninger/substrait-lean/issues/3119)). Other shapes
are refused with what they hold: a subquery with GROUP BY or LIMIT, a non-equality on the
outer query, or float keys, whose grouping and `=` can disagree.
