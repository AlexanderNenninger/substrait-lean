### Changed

- A postcondition's `allowed` now covers plans with an open measure. A `QUANTILE_CONT` may give any double between its neighbours, and a black box any order's value, and a postcondition on either is `allowed` wherever the analysis without window keys proves it. Before, `allowed` needed a plan without open measures. A proof that needs a window's keys or a foreign key's rewrite is still proved on every order only.
