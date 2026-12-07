### The pipelines template checks with the sverify action

The template's `check` workflow runs the sverify action, which puts the findings on a pull request's lines through code scanning, and `scripts/lake.py check` keeps the comment and the Substrait plans; where the findings do not go to code scanning (a private repository, a fork), it marks them as annotations, as before ([template](templates/pipelines/README.md), [#2776](https://github.com/AlexanderNenninger/substrait-lean/issues/2776)).
