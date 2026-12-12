### `cases` keeps more rows with a foreign key

`sverify.testing.cases` fixes a foreign key that matches nothing before it
drops the rows that break a precondition, so a row whose key broke a
condition can take a referenced row's values and stay
([#3422](https://github.com/AlexanderNenninger/sverify/issues/3422)).
