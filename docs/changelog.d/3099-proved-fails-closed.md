### PROVED fails closed on open measures and on a missing engines section

- In a plan with an open measure, a continuous quantile, a median or an
  aggregate black box such as `entropy`, a postcondition or key proved for
  one of the measure's results is now unproved, with the reason
  `open_measure`. The reason names the measure: a quantile may give another
  double between the two neighbours, and a black box may receive its rows in
  another order. PROVED covers every result the reference allows.
  `sverify explain open_measure` says how to check it on the data. A theorem
  that covers the other results is to follow
  ([#3099](https://github.com/AlexanderNenninger/substrait-lean/issues/3099)).
- Such a plan's report keeps no column facts: `Report.facts` is empty, the
  output types are the plan's own, and a sink writes no NOT NULL from the
  analysis. The report says why, in a line and in the JSON's `no_facts`.
- An observation of exact doubles (`sv.equivalent(floats="exact")`) is met
  only on an engine the checker judged. A missing or empty engines section in
  the checker's answer no longer lets PROVED through.
