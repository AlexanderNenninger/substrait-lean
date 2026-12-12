## profiles.Setting


A setting a profile assumes.


Usage

``` python
profiles.Setting(
    name,
    expected,
    action,
    facts=(),
    affects="",
    options=(),
)
```


## Parameter Attributes


`name: str`  

`expected: tuple[Any, …]`  
The values the profile's facts hold under (normalised: lower-case strings, bools).

`action: Action`  
`"refuse"` where a choice-table row depends on the setting, `"warn"` where only behaviour sverify does not rely on changes.

`facts: tuple[str, …] = ()`  
The facts probed under it.

`affects: str = ``""`  
What it changes, for the message.

`options: tuple[str, …] = ()`  
The choice-table options it changes. A plan that depends on none of them, or states the behaviour at each (`"stated"` in its dependency report, as a sort's NULLS LAST), does not rely on the setting, and the run only warns. Empty: every plan relies on it.
