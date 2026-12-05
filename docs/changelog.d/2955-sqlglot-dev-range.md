### Development SQLGlot updated to 30.35

The development and CI environment now uses SQLGlot 30.35 (up from 30.22),
matching fakesnow 0.13's requirement. The user-facing cap (`sqlglot<30.18`)
stays until the ibis-project/ibis#12104 fix ships in an ibis-framework release
(not in 12.0.0). Once it ships, a follow-up will unify the user and dev ranges
(#2955).
