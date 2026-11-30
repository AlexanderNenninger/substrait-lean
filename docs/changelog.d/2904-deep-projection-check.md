### Deep plans check faster

Sverify checks a deeply nested plan in time close to linear in its depth: the
checker works out each relation's column kinds once, and looks up a
projection's declared kinds only in a plan that declares some. A filter nested
80 `AND`/`OR` levels deep took over eight minutes to check
([#2904](https://github.com/AlexanderNenninger/substrait-lean/issues/2904)).
