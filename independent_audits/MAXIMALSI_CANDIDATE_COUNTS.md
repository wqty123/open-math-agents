# MaximalSI deletion-candidate counts

Measured over all 7,157,240 canonical terminal rows with the semantic definition used by the endpoint:
a candidate deletion line is a maximum-cardinality line with maximum intersection count among lines of
that cardinality.

```text
rows 7157240
total candidates 10580210
mean candidates/row 1.47825
max candidates/row 11
mean lines/row 10.2127
```

Histogram:

| candidates | rows |
|---:|---:|
| 1 | 5,391,375 |
| 2 | 875,942 |
| 3 | 441,737 |
| 4 | 242,924 |
| 5 | 125,287 |
| 6 | 55,667 |
| 7 | 16,979 |
| 8 | 5,780 |
| 9 | 981 |
| 10 | 563 |
| 11 | 5 |

Consequence: minparent validation does not need 10-11 replicated erased-row key computations per terminal
row. About 75.3% of rows have a unique maximal-SI deletion candidate, for which key-minimality across
candidates is vacuous. The full catalog has only 10.58M candidate erased-row variants. This materially
reduces the cost and layout complexity of xorshift16 minparent validation.

Generator: `count_maxsi.cpp`.
