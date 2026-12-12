### The output's data size, proved

Where the output has a row bound and every column a bounded width, the report's
"known about the output" gives its data size beside the rows:
`rows: at most 1,000,000 × 16 B = 16.0 MB of data`. A cell counts its kind's slot
(8 bytes for a BIGINT, 16 for a decimal or a string) plus a string's bytes, so a
string column has a width when its values come from a known list. Lean proves the
bound on every row order the reference allows (`Rel.bytes_le_capped_all`,
[proofs](proofs.md)). It bounds the data, not the engine's memory
([#219](https://github.com/AlexanderNenninger/sverify/issues/219)).
