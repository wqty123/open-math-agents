# Order-8 terminal obstruction certificate

Abstract critical complement type: `C5 + 3 isolates` in `H`; dense `G = C5 join K3`.
The independent exact-cover audit uses one concrete representative (no canonicalization is
soundness-critical), enumerates all size2–5 cliques of `G`, and enumerates every exact edge
cover for every capacity assignment allowed by cost≤23.

Result:

```text
G edges: 23
candidate cliques: 79 (size2=23,size3=31,size4=20,size5=5)

all3 cost16:   0 exact covers
one4 cost19:   0 exact covers
two4 cost22:  30 labeled exact covers, q=9,  support=11
one5 cost23:  30 labeled exact covers, q=10, support=10
```

Consequences:

1. there is no order-8 geometric realization in the lower-cost `all3` or `one4` signatures;
2. every realizable order-8 core has cost22/23 but support at most11;
3. cost22/23 leaves no extension budget: even one additional triple costs2, so the minimum
   extended cost would be24, already above the cap23;
4. terminal support must be12/13, so order8 cannot contribute terminal rows, whether bare or extended.

This is a small canonicalization-free finite certificate: capacity assignments are enumerated
at labeled positions, and support is invariant under relabeling, so quotienting by automorphisms
is unnecessary for the terminal obstruction.

Verifier: `audit_order8_covers.py` prints the table above.
