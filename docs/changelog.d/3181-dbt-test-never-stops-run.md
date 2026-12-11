### sverify-dbt: one test never stops the check

A test sverify rejects as written, such as a `relationships` test whose `field`
is a list or a number, is now not checked, with sverify's reason, and the
check goes on. Before, it stopped the whole run with a usage error. A
`relationships` test whose `field` is a mapping is no longer read as its first
key, and a constraint whose `columns` is one string is that column, not its
letters ([#3181](https://github.com/AlexanderNenninger/substrait-lean/issues/3181)).
