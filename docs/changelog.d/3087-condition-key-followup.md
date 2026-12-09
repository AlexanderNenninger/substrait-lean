### Conditions written with typed literals are told apart

- Two Ibis deferreds that differ only in a literal's type, such as
  `_.x > 2**53` and `_.x > 2.0**53`, are now two conditions: on an integer
  column they hold on different rows. A proof of one is no longer reused for
  the other.
- An incremental pipeline refuses two different conditions with one label in
  one set of requires, as `sv.verify` and `sv.transform` do.
