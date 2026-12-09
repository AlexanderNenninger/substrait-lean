### Table metadata that contradicts itself proves nothing

A Delta or Iceberg source whose schema or constraints make a column NOT NULL
while its files count a NULL in it now discharges no precondition from its
metadata: each one is checked on the data, and the report says why
([#3121](https://github.com/AlexanderNenninger/substrait-lean/issues/3121),
ruling 380). `refresh(audit=True)` also checks on the data every precondition
the metadata proved, and fails with `AuditError` naming the precondition and
its source. A refresh report marks a precondition proved from metadata
`trusted`, as in `amount_cents >= 0 (Delta constraint, trusted)`, and
[the trusted base](trusted-base.md#the-trusted-parts-in-detail) states what
sverify trusts of a table's writers.
