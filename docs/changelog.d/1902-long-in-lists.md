### Long `IN` lists check faster

The checker's time for `x IN (...)` grew with the square of the list's length
past a few hundred values: the analysis, the parse of the written plan and the
list of a condition's subexpressions each walked the `OR` chain below every
level again. On homelab one check of 1,000 values goes from 5.6–7.7 s to
0.9–1.3 s, and one of 10,000 from about 25 minutes to 72 s. The verdicts are
the same ([#1902](https://github.com/AlexanderNenninger/sverify/issues/1902)).
