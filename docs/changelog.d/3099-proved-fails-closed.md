### PROVED fails closed on open measures and on a missing engines section

- In a plan with an open measure, a continuous quantile, a median or an
  aggregate black box such as `entropy`, PROVED covers every result the
  reference allows, whichever value the measure gives. A postcondition or key
  the checker doesn't prove for all of them is unproved, with the reason
  `open_measure`, which names the measure. `sverify explain open_measure`
  says how to check it on the data.
- An observation of exact doubles (`sv.equivalent(floats="exact")`) is met
  only on an engine the checker judged. A missing or empty engines section in
  the checker's answer no longer lets PROVED through.
