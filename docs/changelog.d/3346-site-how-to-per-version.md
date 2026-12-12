### The docs site describes the version it shows

The site renders the how-to pages (`docs/tasks.md` and the pages it lists) into
each version's build, after Getting started, and the landing page and Getting started
link them there instead of at GitHub's `main`. A release's site links the
repository's other files at the release's tag (`blob/v<version>/…`), so a
reader with that release installed sees the output it prints
([#3346](https://github.com/AlexanderNenninger/sverify/issues/3346)).
