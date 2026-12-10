# SF-DEL1 small-factor deletion witness prototype

## Artifact

- Binary: `sfdel1_small_factors.bin`
- Raw size: 7,524 bytes
- xz size: 2,488 bytes
- raw sha256: `6706fc8502a9125cdf25f45b726a46164c73604d389291c9a42849e7b75583ac`
- xz sha256: `19b7d287262b16d0864772c2a877aeba15359b1457e80c2c4e6ac13e23ef08a2`
- Generator/validator: `gen_sfdel1_standalone.py` (self-contained; reads `critical_filter_cert.bin` and recomputes actual chromatic numbers)

Rows are positive small join-factor types extracted directly from the 319 exact-critical hypergraph certificates. The standalone generator recomputes actual chromatic numbers by backtracking rather than using order-only expectations:

| `(n,k)` | rows |
|---|---:|
| `(5,3)` | 1 |
| `(7,4)` | 2 |
| `(8,4)` | 1 |
| `(9,5)` | 85 |
| `(10,5)` | 8 |
| total | 97 |

Validation result: **97 rows, 872 deletion witnesses, 0 bad records**.

## Binary format

```text
offset  type      meaning
0       bytes4    magic "SFD1"
4       u8        version = 1
5       u32le     row_count

then per row:
0       u8        n
1       u8        k
2       bytes     adjacency bitmask of complement H, upper-triangle bits
                  ordered (i,j) lexicographically with j outer, i inner,
                  bit index increasing, LSB-first in bytes
next    n deletion records

each deletion record:
        k-1 vertex masks, each ceil(n/8) bytes little-endian
```

Every deletion witness partitions `V(H)\{v}` into `k-1` cliques of `H`, each of size at least2. For the present small orders this is a perfect matching for odd `n` and one triangle plus disjoint edges for even `n`.

## Important implementation correction

The first prototype failed to find the order8 witness because the exact-cover recursion assumed the smallest uncovered vertex must lie in the triangle class. That is not a sound inference: in a triangle+matching partition the smallest vertex may lie in an edge class. The corrected generator separately chooses the triangle and then searches for a perfect matching on the remaining vertices. After correction all deletion witnesses exist.

A second implementation issue was orientation: the binary must store adjacency of the complement `H`, not the intersection graph `G`, because witness masks are cliques in `H`. The corrected artifact stores `H`.

## Scope caveats

- These are geometrically positive factor types, not a complete abstract factor catalog.
- The 124-row `g9_exactcrit4_complements.graph6` file is exact4 and must not be used as an order9 exact5 catalog.
- A reported 228-row order9 exact5 abstract catalog is not present in this VM/artifact handoff.
- This artifact validates the structural deletion-cover layer only; geometric completeness/exclusion remains separate.
