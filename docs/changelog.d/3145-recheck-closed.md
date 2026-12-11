### A read-back report keeps an open measure open

- `Report.from_substrait` proves a stored plan again as `sverify.verify`
  does: where the plan has an open measure, a postcondition the proof covers
  for one of its results is unproved (`open_measure`), and the report keeps
  no column facts
  ([#3145](https://github.com/AlexanderNenninger/substrait-lean/issues/3145)).
