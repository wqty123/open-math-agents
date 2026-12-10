# Independent audit: lowclique colorable master split (2026-12-11)

`LowcliqueColorableMasterSplit.lean` sha256 `2ac7e9cf4e9f6bcb40429a421c3310f34387930333ea54c9489dc32da9f6ba48` was copied verbatim and independently compiled rc0. All five printed theorems are within `[propext, Classical.choice, Quot.sound]`.

Audit conclusions:

- The k=5 packaged witness shape is correct: a proper five-coloring of large blocks plus pair-degree cap ≤7 yields `5+p+1≤13` at every vertex.
- The master dichotomy is propositional and does not secretly prove `hnot5`; it only splits non-five-colorability from existence of a high-S-pair-degree vertex in the five-colorable lane.
- The partner identity is correctly weighted by `card-1`, not by an unweighted replication count.
- The replication bound uses only `S⊆L`, linearity, coverage, and minimum block size; no critical-core or chromatic assumption is hidden.
- The artifact does not close the high-pair lane; it isolates it. Remaining work is residual constructive enumeration/coloring for r=0/1/2 local backbones.

## Scale update from R1 STS subclass audit

A later audit shows the high-pair five-colorable lane cannot be closed as a small finite terminal enumeration: already 762,581 labeled STS-derived subfamilies satisfy the full H4 side conditions, with at least 95,142 distinct vertex-isomorphism classes. Therefore residual work should aim at a general constructive coloring theorem (round-robin/Hall/SDR structure), not terminal catalog compression. The report also observes high sampled round-robin hit rates, supporting the constructive direction.
