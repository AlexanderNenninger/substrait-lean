### Ibis: a decimal constant of more than 28 digits in `coalesce`, `case` or `isin`

Writing an Ibis expression that brings a decimal constant of more than 28 digits to a column's scale (`fill_null`, `ibis.cases`, `isin`) raised `decimal.InvalidOperation`. It now writes the constant at the column's scale exactly ([#2680](https://github.com/AlexanderNenninger/substrait-lean/issues/2680)).
