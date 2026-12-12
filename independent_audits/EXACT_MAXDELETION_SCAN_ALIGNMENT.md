# Exact maximal-deletion/scan-parent alignment audit (2026-12-13)

Status: full-scale audit of all **7,157,240** terminal target rows in the SICM0001 stream.
This is the key empirical premise of the round-3 minimum-maximal-parent shard architecture.
It is an audit artifact, not itself a production Lean proof.

## Method

For each terminal row, independently compute every line satisfying the exact mathematical
`MaximalSI` criterion:

1. maximum line cardinality;
2. among tied lines, maximum intersection count.

Separately reconstruct scan parent states from the stream's unique type0 definitional tree and
collect every incoming type0/type1 parent edge. Type1 permutations are applied to the insertion
candidate exactly as in the scan generator.

First compare inserted line masks directly. If the line sets differ, compare deletion-parent
**isomorphism classes** using nauty canonical forms of the incidence graphs. This avoids any
collision issue from modular/WL/hash keys and avoids relying on scan-state orientation.

## Result

```text
rows                  7,157,240
lineExact             7,106,331
orbitExact               50,909
exactTotal            7,157,240
bad                         0
missing                     0
extra                       0
meanMaxLines            1.47825
```

Thus, for every terminal row:

- every incoming scan parent edge corresponds to a maximal deletion parent orbit;
- every maximal deletion parent orbit has an incoming scan parent edge.

The 50,909 rows whose inserted-line label sets differ are exactly explained by automorphic
line labels / parent-orientation differences; their deletion-parent nauty canonical classes
still match exactly.

## Architectural consequence

The empirical premise of minimum-maximal-parent routing is confirmed at full scale without
relying on raw type0 as a canonical deletion rule. Type0 remains merely the first definitional
tree edge, but type1 reference/orbit edges complete exactly the mathematical set of maximal
deletion parents. Therefore a shard routed by the minimum invariant key of those parents can
use scan-local evidence for every row it is required to cover.

Reproduction source: `audit_maxdel_nauty_exact_fast.cpp`.
