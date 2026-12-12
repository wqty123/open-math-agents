# qsig0006 vs sicm0001 Canonical Orbit Audit

Date: 2026-12-13

## Result

After correcting an initial target-row parser offset bug, full nauty canonicalization of all terminal rows gives exact agreement of the canonical orbit multisets:

```text
rows: 7157240 in each stream
sorted canonical-hash multiset positions equal: 7157240 / 7157240
canonical duplicates adjacent: 0 in each stream
distinct canonical hashes: 7157240 in each stream
intersection: 7157240
first difference: none
```

Thus `target_rows_qs0006.bin` and `target_rows_sicm0001.bin` cover the same duplicate-free set of orbits. They differ in representative choice and ordering: positional exact row equality is only 2 rows, and positional canonical samples do not align. Certificates must be transported through canonical-orbit mapping, not ordinal or exact-row equality.

## Method

For every row, the incidence graph with 13 vertex nodes and k line nodes was canonicalized with nauty using the same vertex/line partition as scan generation. Two independent 64-bit nonlinear hashes of the exact canonical graph bytes were emitted per row by 8 parallel workers, then sorted as 128-bit keys. The comparison therefore tests canonical multisets up to negligible 128-bit hash collision probability, not exact-row equality.

Artifacts:

- `hash_canonical_rows_dump.cpp`
- `compare_hashmultiset.cpp`
- `compare_hashsets.cpp`

Sanity checks performed:

- permutation of a row has identical canonical hash
- exact canonical key equality implies identical emitted hash for tested qs/sicm matched pairs
- first 1000 stratified qs rows all had an exact canonical-orbit match among sicm rows with the same key3
