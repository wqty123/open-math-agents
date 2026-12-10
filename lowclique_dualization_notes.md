# Low-clique dualization and complement-structure notes

## Dual exact clique-cover formulation

For a triple-only depth-11 low-clique row, let `G` be the block-intersection
graph on the eleven block labels.  Each original vertex `v` of replication
`r(v)>=2` corresponds to a clique in `G` whose vertices are the blocks
containing `v`.  Linearity implies that every edge of `G` is covered by exactly
one such clique.  Conversely, an exact clique cover of `E(G)` by cliques of
size2–5, plus singleton padding, reconstructs the primal linear triple system.

Thus the low-clique completeness problem separates cleanly into:

1. classify the possible vertex-critical intersection graphs `G`; and
2. for each `G`, enumerate exact edge clique covers by cliques of size2–5.

The second step is finite and local, and avoids canonical hypergraph forward
transitions entirely.

For triple-only rows, every primal block has size3, so every dual vertex in the
padded dual hypergraph has degree3.  If `H` is the nonsingleton dual
hypergraph, then singleton counts are forced by degree deficiency.  If `N=|H|`
and `S=Σ_{e∈H}|e|`, the primal big-block support is

```text
support = N + 33 - S.
```

Terminal support12/13 therefore becomes `S-N=21/20` respectively.  In the
catalog the nonsingleton dual edge count is only8–12.

## Triangle-free factor-critical complement theorem

For order-11 boundary critical graphs, write `H = complement(G)`.  A very useful
sufficient criticality criterion is:

```text
If H is triangle-free and factor-critical, then G is exactly 6-vertex-critical.
```

Proof:

- Since H is triangle-free, independent sets in G have size at most2.  Five
  color classes therefore cover at most10 of the11 vertices, so χ(G)≥6.
- Factor-criticality means H-x has a perfect matching for every vertex x.
  Those five matching edges are independent pairs in G-x, so χ(G-x)≤5.
- The same matching plus singleton x gives χ(G)≤6.

This is elementary and kernel-friendly; it avoids the hard part of graph
criticality for the triangle-free cases.

In the exact-critical d11 catalog:

```text
connected triangle-free complement: 126/173
connected complement with triangles: 39/173
disconnected complement:              8/173
```

All165 connected complements in the catalog are factor-critical
computationally.  The eight disconnected cases need a separate join/decomposition
analysis.

## Abstract graph census scale

Using nauty `geng` locally as a scale test (not as a proof object), connected
triangle-free graphs on11 vertices with edges14–25, minimum degree at least2,
and maximum degree at most5 number:

```text
triangle-free connected candidates: 31,293
factor-critical subset:             17,734
```

Edge distribution of the factor-critical subset:

```text
14:462  15:1518 16:3104 17:4143 18:3817 19:2540
20:1311 21:547  22:202  23:64   24:20   25:6
```

This is much smaller than the millions of primal forward transitions, but still
too large for naive inclusion as terminal data.  It suggests a procedural
ear-decomposition or canonical-generation certificate rather than a static row
list.

## K5-anchor warning

The K5-anchor route is structurally attractive because 307/315 depth10/11
critical cores contain K5, and PBD5 arithmetic has only42 orbits.  However a
prototype saturation using exact automorphism canonicalization plus basic
critical-potential pruning still grows quickly for the dominant star anchor.
After about26 seconds it had not converged and had already passed:

```text
27,412 quotient nodes processed/queued
149,620 legal-addition attempts
```

Therefore K5 anchoring is not automatically small.  It needs stronger
degree-demand backward pruning or a specialized petal/column enumeration.

A key star simplification is exact: for the common-center five-star anchor,
no extension block can contain the center, because it would meet all five core
blocks and immediately create K6.  Hence all extensions live in five binary
petal columns plus two outside vertices.  Terminal support only requires using
at least one of the two outside vertices.  This special structure should be
exploited rather than running generic saturation.

## Canonical triangle-free superset artifact

A canonical-label `graph6` superset of the connected triangle-free
factor-critical complement graphs has been exported as
`fc_trianglefree_g11.graph6`.

```text
graphs:       17,734
size:         212,808 bytes
edge range:   14..25
min degree:   >=2 (enforced)
max degree:   <=5 (enforced)
format:       standard canonically-labelled graph6, n=11
```

All126 triangle-free catalog complements canonicalize into this file:
126/126 hits, representing120 distinct canonical abstract graphs.  Six of the
126 catalog rows therefore share canonical complement type with another row.
This file is only213KB, so the triangle-free abstract branch is small enough
for a direct kernel data payload once the enumeration completeness proof is
formalized.  It is currently a computational superset artifact, not yet a
kernel certificate.
