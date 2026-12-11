### An unreadable CHECK constraint no longer hides the others

A Delta CHECK constraint sverify can't read, such as a regular expression,
used to keep every other constraint and statistic of its table from proving a
precondition. It now proves nothing on its own, the rest prove what they can,
and a precondition checked on the data names it (`checked on data; unread:
…`). Each such constraint is read once per table schema (ruling 380, T5).
