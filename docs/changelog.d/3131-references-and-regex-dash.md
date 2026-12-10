### A foreign key to an unread input, and a dash at a class edge in SQL

A transform's `requires` may name, in `references()`, any input the transform
takes, also one it doesn't read, as `verify(tables=)` already allowed (#3132).
The SQL lift reads a `-` that starts or ends a character class, as in
`REGEXP_MATCHES(phone, '^[a-z0-9-]+$')`, as the literal dash it is in every
engine, so the SQL form proves what the Ibis form does (#3131).
