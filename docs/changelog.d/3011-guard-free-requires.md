### A route that runs without per-row checks names the column ranges it takes as given

When a verified plan runs on an engine without its per-row checks, the run's route now says so in its `warnings`, and `Report.details()` shows the note under the route. The note names the column ranges in `requires` that the run takes as given, and the run checks them on the data first ([#3011](https://github.com/AlexanderNenninger/substrait-lean/issues/3011)).
