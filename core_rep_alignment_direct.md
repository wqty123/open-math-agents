# Exact alignment of the 15 high-clique cores with padding representatives

Each core row is six 13-bit vertex masks in the order used by the anchored proofcert streams.

```text
core0  ty8 rep0 perm(0,3,1,2,4,5) pad(0,0,0,0,0,0) masks 7 25 42 52 97 82
core1  ty8 rep3 perm(0,1,2,3,4,5) pad(0,0,0,0,1,1) masks 7 25 42 52 1554 2572
core2  ty8 rep4 perm(2,3,0,5,1,4) pad(0,0,0,1,0,1) masks 7 25 97 42 210 332
core3  ty4 rep0 perm(3,4,5,2,1,0) pad(0,0,0,0,0,0) masks 7 25 266 1793 2578 3084
core4  ty7 rep0 perm(4,1,2,3,5,0) pad(0,0,0,0,0,1) masks 7 25 97 385 170 338
core5  ty8 rep7 perm(0,5,1,4,3,2) pad(0,1,0,1,1,0) masks 7 25 266 1793 2578 4620
core6  ty8 rep6 perm(0,5,1,4,2,3) pad(0,1,0,1,0,1) masks 7 25 97 1066 2130 4172
core7  ty8 rep5 perm(1,2,0,3,4,5) pad(0,0,0,1,1,1) masks 7 25 266 788 1313 2098
core8  ty8 rep2 perm(0,3,1,2,4,5) pad(0,0,0,0,0,2) masks 7 25 42 52 545 3602
core9  ty8 rep1 perm(0,3,1,2,4,5) pad(0,0,0,0,0,1) masks 7 25 42 52 97 210
core10 ty6 rep1 perm(5,0,1,2,3,4) pad(0,1,1,1,1,2) masks 7 25 97 385 3585 682
core11 ty7 rep1 perm(4,0,1,2,5,3) pad(0,0,0,0,0,2) masks 7 25 97 3201 170 212
core12 ty7 rep2 perm(3,0,2,5,4,1) pad(0,0,0,1,0,1) masks 7 25 97 554 1100 3585
core13 ty9 rep0 perm(0,1,2,3,4,5) pad(2,2,2,2,2,2) masks 7 25 97 385 1537 6145
core14 ty6 rep0 perm(5,0,1,2,3,4) pad(0,1,1,1,1,1) masks 7 25 97 385 1537 682
```

The `perm` entries here mean **reordering the original core block list by these old indices**:
new canonical block `j` is original block `perm[j]`.  They were independently revalidated by an
exhaustive direct search: after that reordering, incidence types equal `designOf ty` exactly and
private padding counts equal the listed representative exactly.  They are not the automorphism
permutations stored inside `PaddingClassificationForward.lean`; those witness permutations have a
separate role and should not be substituted for these reorderings.
