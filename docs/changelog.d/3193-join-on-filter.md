### A key survives a join whose ON filters the right side

A conjunct of a join's `ON` that reads only the right side now filters the right input for the key analysis. A rank such as `row_number() = 1` in the `ON` of a left join makes `(email, sr)` a key of the ranked side, so `unique(sr, event_id)` of the left side proves through it, as it does with the filter in `WHERE` ([#3193](https://github.com/AlexanderNenninger/substrait-lean/issues/3193)).
