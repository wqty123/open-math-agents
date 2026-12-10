# PBD5 K5-anchor route notes

## Exact-cover and private arithmetic census

For five pairwise-intersecting blocks, the dual replication sets of size at
least two exactly cover the ten pairs of five block labels.  Direct exact-cover
enumeration gives:

```text
PBD5 labeled exact covers: 32
unlabeled types:            5
```

With correct block cost `binom(s,2)-1`, size bounds 3..5, cost cap23, and
union≤13, private-placement arithmetic gives 42 arithmetic orbits:

```text
T0: 0/0     (minimum cost already too high)
T1: 18 raw / 6 orbits
T2: 42 raw / 9 orbits
T3: 86 raw / 23 orbits
T4: 21 raw / 4 orbits
total: 42 orbits
```

`pbd5_private_certificate.json` embeds explicit 13-vertex core masks for all42
orbits.  `verify_pbd5_private_certificate.py` independently checks exhaustive
stabilizers, exhaustive `6^5` private arithmetic, exact clique intersections,
sizes/cost/union, and private counts.  Current output:

```text
bad [] types 5 orbits 42
```

## K5 anchors actually occurring in the low-clique critical catalog

Counting all K5 subcliques in the exact-critical catalog gives only10 distinct
arithmetic anchor orbits:

```text
(2,(0,1,1,1,1))
(2,(0,1,1,1,2))
(2,(1,1,1,1,1))
(3,(0,0,0,0,1))
(3,(0,0,0,0,2))
(3,(0,0,0,1,1))
(3,(0,0,0,2,1))
(3,(0,0,1,1,1))
(4,(2,2,2,2,2))
(4,(2,2,2,2,3))
```

Depth11 is especially simple: 431 K5 cliques fall in only two orbit types:

```text
T3 private (0,0,0,0,1): 244 cliques
  five all-triple blocks in the non-star/Pasch-type configuration;
  representative anchor15 masks: 35 21 26 44 112

T4 private (2,2,2,2,2): 187 cliques
  five pairwise-intersecting triples in a common-center star;
  representative anchor38 masks: 7 25 97 385 1537
```

Depth10 uses six orbit types; d8/d9 add a few low-cost/star variants.  These
counts are reverse-engineered from the catalog and cannot be used as a
completeness proof, but they show that the relevant part of the 42-orbit space
is small.

## Automorphism compression potential

Core-automorphism group orders were computed exactly by replication-class
backtracking.  Distribution across the42 anchors:

```text
order 4: 1      order 8: 3      order 12: 3     order 16: 3
order 24: 6     order 32: 1     order 48: 6     order 72: 3
order 96: 4     order 144: 2    order 240: 1    order 576: 1
order 1152: 1   order 1440: 1   order 1920: 1   order 2304: 1
order 3456: 1   order 5760: 1   order 7680: 1   order 9216: 1
```

Important examples:

```text
anchor15 non-star all-triple: automorphism order 5760
anchor38 star all-triple:     automorphism order 7680
```

Much of this comes from free permutation of vertices outside the core support
plus private-vertex/permutation symmetry.  Therefore automorphism-quotiented
saturation should compress the state graph far below naive unordered extension
enumeration.

## Naive extension explosion baseline

A first raw unordered DFS, without automorphism quotienting, was run for the
two dominant depth11 anchor types.  It was stopped at two million states in
about11 seconds per anchor:

```text
anchor15 candidates681 maxdepth6: cap hit; depth6 partial count already 1,776,529
anchor38 candidates723 maxdepth6: cap hit; depth6 partial count already 1,780,485
```

Because this is depth-first, those level counts are not complete census data;
the correct conclusion is only that unquotiented enumeration is infeasible.
The large automorphism groups above are therefore essential, not optional.

A prototype exact canonical saturation implementation was started.  It
enumerates core automorphisms exactly and canonicalizes each child by minimum
candidate-index tuple over the full group.  This is mathematically the right
closure rule but computationally naive: full-group canonicalization dominates
runtime.  A production implementation should use the wreath-product/replication
structure (or nauty-style canonical refinement fixed on the core) rather than
iterating thousands of automorphisms for every child.

## Mathematical caveats

1. The K5 anchors are five pairwise-intersecting large blocks inside a larger
   linear hypergraph.  Vertices private within the anchor may still be used by
   extension blocks; private arithmetic classifies only the intrinsic anchor.
2. Saturation must enforce explicit noK6 in addition to linearity/cost/support.
3. Reduced-leaf max block size≤5 and support semantics are external inputs.
4. The exact-cover theorem gives 42 possible arithmetic anchors.  The smaller
   ten-orbit actual table is evidence and a target for structural pruning, but
   cannot be assumed in a circular completeness proof.
