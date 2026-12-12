### Suggested preconditions for products and sums

An unproved postcondition such as `_.total >= 0` on `qty * price` now suggests
`qty >= 0` and `price >= 0`, where it suggested `qty = 0` before. A factor that
the preconditions keep on one side decides the other factor's range. A `SUM`
of values of one sign keeps that sign, so `SUM(x) >= 0` suggests `x >= 0`.
Where several ranges would do, the report shows one, and like every suggestion
it is shown only after a proof with it pinned
([how-to-contracts.md](how-to-contracts.md),
[#663](https://github.com/AlexanderNenninger/sverify/issues/663)).
