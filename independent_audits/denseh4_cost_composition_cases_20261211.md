# Dense-H4 cost-composition cases

For a complete 13-point linear space, linearity plus coverage partitions all 78 point pairs,
so

```text
78 = sum_{e in L} C(|e|,2)
cost = 78 - |L| = sum_{e in L} (C(|e|,2) - 1).
```

Pair lines contribute 0.  In finite dense H4 all large lines have size 3, 4, or 5,
with respective costs 2, 5, 9.  Let `(x,y,z)` be the numbers of triples, quadruples, and
quintuples and `r=x+y+z`.  Since `6≤r≤11` and `12≤cost≤23`, the possible compositions are:

| cost | m=78-cost | possible `(triples, quadruples, quintuples; r)` |
|---:|---:|---|
| 12 | 66 | `(6,0,0;6)` |
| 13 | 65 | impossible |
| 14 | 64 | `(7,0,0;7)` |
| 15 | 63 | `(5,1,0;6)` |
| 16 | 62 | `(8,0,0;8)` |
| 17 | 61 | `(6,1,0;7)` |
| 18 | 60 | `(4,2,0;6)`, `(9,0,0;9)` |
| 19 | 59 | `(5,0,1;6)`, `(7,1,0;8)` |
| 20 | 58 | `(5,2,0;7)`, `(10,0,0;10)` |
| 21 | 57 | `(3,3,0;6)`, `(6,0,1;7)`, `(8,1,0;9)` |
| 22 | 56 | `(4,1,1;6)`, `(6,2,0;8)`, `(11,0,0;11)` |
| 23 | 55 | `(4,3,0;7)`, `(7,0,1;8)`, `(9,1,0;10)` |

Thus bucket m=65 cannot occur in the exact finite dense-H4 leaf.  The SAT certificate for
m=65 is harmless but unnecessary.  More importantly, every low bucket has only one to three
possible large-line size compositions.  This table is useful both as a cross-check of the
SAT/CNF search space and as a possible bespoke structural/computational split if the full
m55–61 reduced-linear-space computation is too expensive.

The arithmetic table itself is currently an external finite audit, not yet a Lean theorem.
The continuous cost upper bound `m≤66` is already kernel-proved in
`SAT2023EFLInterface.lean` as `card_le_66_of_linearSpace13_of_six_large`.
