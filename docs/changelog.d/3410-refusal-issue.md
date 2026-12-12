### A refusal names its issue as a field

`UnsupportedError.issue` is the number of the open issue whose work would lift a refusal, or None where none does. The JSON of `sverify check --format json` carries it as `error.issue`. Before, the issue was only in the message, and a refusal with a hint left it out ([#3410](https://github.com/AlexanderNenninger/sverify/issues/3410)).
