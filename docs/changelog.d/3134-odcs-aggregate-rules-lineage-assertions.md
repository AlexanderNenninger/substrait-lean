### ODCS aggregate rules name their aggregate; OpenLineage assertions on first read

`sverify.odcs.read` names the aggregate of a `sql` rule that bounds a `MAX`, a percentile or another aggregate instead of a count, as in `a rule on MAX(order_total), not on a count`, where it said `a threshold on a count`; the rule stays unread ([#3134](https://github.com/AlexanderNenninger/substrait-lean/issues/3134)). It also parses each `sql` rule once, so a contract of 200 `COUNT(*) … WHERE` rules reads in 223 SQL parses instead of 423.

`sverify.openlineage.Upstream.assertions` holds the `sverify_contract` facet's unproved claims on its first read; before, they appeared only once `verified`, `why` or `requires` had been read ([#3134](https://github.com/AlexanderNenninger/substrait-lean/issues/3134)).

`Upstream(..., assertions=...)` is no longer a constructor argument (breaking): `assertions` is a read-only property, and a list it returns is a copy.
