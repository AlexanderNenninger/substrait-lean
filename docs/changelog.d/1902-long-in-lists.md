### Long `IN` lists check in time linear in their length

The checker's time for `x IN (...)` grew with the square of the list's length
past a few hundred values: the analysis, the parse of the written plan and
several walks over a condition each went down the `OR` chain again at every
level. One check of 1,000 values now takes about 0.2 s on homelab, down from
5.6–7.7 s, and one of 10,000 about 1 s, down from about 25 minutes. The
verdicts are the same
([#1902](https://github.com/AlexanderNenninger/sverify/issues/1902)).

From 3,000 values `verify` raised `RecursionError`: the checker wrote the list
back as a chain of `OR`s nested a level per value, deeper than Python decodes.
It now writes the list as one `or` of its equalities, which stays flat however
long the list is ([#3370](https://github.com/AlexanderNenninger/sverify/issues/3370)).
