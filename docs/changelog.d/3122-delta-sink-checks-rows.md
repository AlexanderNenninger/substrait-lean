### A Delta sink checks its rows against the constraints it writes

`DeltaSink` checks the rows it inserts against the table's CHECK constraints
and NOT NULL columns before it commits, so a proof that rests on a source
whose files break their own constraints no longer commits rows that break
the sink's ([#3122](https://github.com/AlexanderNenninger/substrait-lean/issues/3122)).
Such rows raise `PostconditionError`, and nothing is committed. A constraint
that delta-rs 1.6 would store as another condition, such as a comparison with
a decimal literal ([DL-6](upstream/bugs/DL-6.json)), is refused with
`UnsupportedError` before any row is written.
