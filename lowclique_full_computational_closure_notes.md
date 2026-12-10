# Full low-clique computational closure notes

This note summarizes the generalized abstract-complement pipeline now covering all extracted
exact-critical low-clique depths d8..d11.

## Connected components

For an exact 6-critical intersection graph G on n<=10 vertices, critical minimum degree at
least 5 implies maxdeg(complement G)<=n-6. Exhaustive canonical connected generation plus a
direct clique-cover criticality test found no connected exact-critical complement types for
n=8,9,10. Thus all lower-depth rows are join/disconnected cases. At order11 the connected
pipeline is the previously audited one:

- connected order11 candidates maxdeg<=5: 21,503,340
- exact-critical abstract types: 31,477
- geometrically realizable positive types, now with no lower support restriction: 159
- comparison with all connected catalog rows: 165/165 hit, 159/159 distinct types, extras0

The generalized geometric filter allows any total excess consistent with support<=13. Even
when the lower support bound is removed entirely, no additional connected positives appear;
support10/11 rows are included automatically.

## Join/disconnected components

Join arithmetic gives a finite component-type recursion. Small-order exact-critical complement
catalogs were generated independently for orders up to10 and chromatic values up to5. After
discarding impossible parity/critical cases, the remaining candidate counts are small:

- d8: 1 abstract join candidate
- d9: 7
- d10: 237
- d11: 2,831

Mixed block-size capacity modes were then applied:

- d8: one size5 + triples, or two quads + triples
- d9: one quad + triples
- d10: one quad + triples, or all triples
- d11: all triples

Results after exact geometric-cover filtering and canonical comparison:

| depth | catalog rows | distinct complement types | positive types | hits | extras |
|---|---:|---:|---:|---:|---:|
| 8  | 2   | 1  | 1  | 2/2   | 0 |
| 9  | 2   | 2  | 2  | 2/2   | 0 |
| 10 | 142 | 87 | 87 | 142/142 | 0 |
| 11 disconnected | 8 | 8 | 8 | 8/8 | 0 |
| 11 connected | 165 | 159 | 159 | 165/165 | 0 |

Allowing support below10 does not add any join positive either. Thus the positive abstract
sets are stable under the weakest natural support cutoff (support<=13 only).

## Interpretation

Computationally, the union of connected order11 enumeration and join decomposition exactly
reproduces every extracted low-clique exact-critical catalog row, with no false-positive
abstract complement types. The remaining hard object is not terminal witness size or filter
semantics; it is kernel-checkable completeness of the finite canonical graph generation and
of the small-order critical-component catalogs. A formal certificate must also record explicit
capacity assignments and exact-cover witnesses, not only positive type existence.

## Complete arithmetic signature scan

To avoid circularly using the catalog signatures, the completeness pipeline must include every
arithmetically possible cost<=23 signature, not only signatures observed in the catalog. The
additional scans give no positives:

| depth | mode | cost | positives |
|---|---|---:|---:|
| d8 | all triples | 16 | 0/1 |
| d8 | one quad | 19 | 0/1 |
| d8 | two quads | 22 | 1/1 |
| d8 | one size5 | 23 | 1/1 |
| d9 | all triples | 18 | 0/7 |
| d9 | one quad | 21 | 2/7 |

Thus including the previously omitted modes does not change the closure, but they are part of
the noncircular completeness statement.

## Sharp-support pruning warning

Terminal-only support filters must not be used during critical-core generation.  The
canonical realization census contains low-support exact-critical cores that are indispensable
for the extension layer:

```text
d11 all3: support10/T23=1, support11/T22=23, support12/T21=88, support13/T20=61
d10 one4: support10/T21=3, support11/T20=45, support12/T19=63, support13/T18=26
d10 all3: support10/T20=2, support11/T19=1, support12/T18=1, support13/T17=1
```

Here `T=sum(|e|-1)` over nonsingleton dual edges.  Thus a terminal-only `T=20/21`
generator is not a complete core generator.  The abstract-complement route avoids this by
generating exact-critical abstract types without support pruning and only afterwards splitting
realization keys by support/cost.
