### PROVED fails closed on open measures and on a missing engines section

- In a plan with a continuous quantile or a median, a postcondition or key
  proved only on the orders of the rows is now unproved, with the reason
  `open_measure`, which names the measure (`quantile_cont(x)`). A run may
  give any value between the two neighbours, and PROVED covers every result
  the reference allows. `sverify explain open_measure` says how to check it
  on the data. A theorem that covers those values is to follow
  ([#3099](https://github.com/AlexanderNenninger/substrait-lean/issues/3099)).
- An observation of exact doubles (`sv.equivalent(floats="exact")`) is met
  only on an engine the checker judged. A missing or empty engines section in
  the checker's answer no longer lets PROVED through.
