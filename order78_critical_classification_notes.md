# Order-7/8 exact 6-critical lowclique classification notes

Orientation: `G` is the dense block-intersection graph and `H=complement(G)` is the graph
whose cliques encode independent/color classes of `G`.  Exact 6-criticality of `G` is tested by
the clique-cover formulation in `H`.

## Order 7

Minimum degree at least 5 in a 6-critical `G` implies `maxdeg(H)≤1`; hence `H` is a matching
plus isolated vertices.  If `H` has `t` matching edges and `7−2t` isolated vertices, then in `G`
the corresponding join factors have chromatic contributions `t+(7−2t)=7−t`.  Thus `χ(G)=6`
forces `t=1`, so `G` is `K7` missing one edge.  This graph is not vertex-critical: deleting an
endpoint of the missing edge leaves `K6`, whose chromatic number is still 6.  Therefore there are
no exact 6-critical order-7 graphs.

## Order 8

Minimum degree at least 5 implies `maxdeg(H)≤2`.  Enumerating the 46 canonical order-8 graphs
of maximum degree at most 2 and applying the exact clique-cover criticality test gives exactly
one abstract type:

```
G?AEAG
```

This type is `C5` plus three isolated vertices in `H`.  Its dense complement `G` is therefore
`C5 join K3` (up to isomorphism).  This finite census is small enough to serve as the kernel
certificate input; alternatively, maxdeg2 graphs can be classified structurally as disjoint
unions of paths and cycles.

Important correction: `C5 join K3` does have geometric clique-cover realizations (`one5` and
`two4`) with cost23 and support10/11.  The correct terminal exclusion is arithmetic, not geometric
unrealizability: cost is already at the cap23, so no further triple can be added, while terminal
support requires12/13.
