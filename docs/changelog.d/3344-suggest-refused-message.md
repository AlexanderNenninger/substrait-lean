### sverify-dbt suggest says which models were read

When `sverify-dbt suggest` has nothing to suggest and some models were refused, it now says how many models were read and need no test, and names the refused ones, instead of saying that nothing was read ([#3344](https://github.com/AlexanderNenninger/sverify/issues/3344)). "Nothing was read" is kept for a project whose every model was refused.
