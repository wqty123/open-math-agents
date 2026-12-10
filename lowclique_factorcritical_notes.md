# Boundary critical graphs: factor-critical complements

Status: independent structural audit, 2026-12-10.

## Correct Gallai threshold

The precise non-strict form is:

> If a `k`-critical graph has a connected complement, then it has at least
> `2k-1` vertices.

Equivalently, a `k`-critical graph on **fewer than** `2k-1` vertices is
decomposable as a nontrivial join.  The strict form `> 2k-1` is false at
equality; `C5` is a 3-critical graph on `5=2*3-1` vertices whose complement is
also connected.  Thus equality cases are precisely the difficult boundary
cases, but they are highly structured.

For an indecomposable `k`-critical graph on exactly `2k-1` vertices, the
stronger coloring theorem implies that, for every vertex `x`, `G-x` has a
`(k-1)`-coloring in which every color class has size exactly two.  Those color
classes are independent pairs in `G`, hence edges of the complement.  Therefore
the complement of every boundary graph is **factor-critical**: deleting any one
vertex leaves a graph with a perfect matching.

## Exact confirmation on low-clique critical rows

Using R1's decimal-mask `exactcrit_unified` files, I constructed block
intersection graphs and their complements.  Results:

```text
d8:   2 rows; complement connected 0/2
d9:   2 rows; complement connected 0/2
d10: 142 rows; complement connected 0/142
d11: 173 rows; complement connected 165/173
       all 165 connected complements are factor-critical 165/165
```

This exactly matches the join-versus-boundary split:

- d8-d10 are dominated by join decompositions;
- the 165 difficult d11 types are precisely the equality/boundary case
  `k=6, n=11=2k-1`;
- their complements are factor-critical graphs on 11 vertices.

## Quantitative shape of the factor-critical complements

Across the 165 boundary rows:

- complement edge counts are mostly 16-21 (range at least 14-25 in the quick
  scan);
- minimum degree is usually 2 or 3;
- suppression of degree-2 chains does not collapse them dramatically because
  most vertices already have degree 3-5;
- nevertheless factor-criticality is much stronger than the degree data alone:
  it imposes 11 perfect-matchings-after-deletion constraints.

The exact aggregate degree/path scan found:

```text
kernel-vertex counts after suppressing degree-2 vertices:
  6:3, 7:14, 8:21, 9:34, 10:48, 11:44
path lengths between kernel vertices are overwhelmingly length1:
  length1: 2544, length2: 222, length3: 14, length4: 2
```

So these are mostly dense-in-kernel factor-critical graphs, not long-ear graphs.
The proof leverage is therefore likely the perfect-pair colorings themselves,
not ear compression.

## Consequences for certificate architecture

This suggests replacing the huge forward transition catalog by a two-stage
classification:

1. **Abstract boundary theorem/catalog.**
   Enumerate/classify factor-critical simple graphs on 11 vertices, with the
   degree and edge-count constraints forced by color-criticality.  This is an
   abstract graph problem independent of hypergraph block embeddings.

2. **Realizability filtering.**
   For each abstract factor-critical complement type, determine whether its
   complement can occur as the intersection graph of 11 linear hypergraph
   blocks satisfying cost/support constraints.  Only 167 abstract types are
   realized in the current catalog, so the output side is small; the missing
   piece is a proof-generating realizability enumeration.

This is still not a small manual proof, but it is much more structured than
storing millions of forward hypergraph transitions.  It also explains why naive
orbit compression cannot solve lowclique completeness.

## Immediate mathematical targets

1. Formalize the equality consequence:
   indecomposable 6-critical on 11 vertices ⇒ complement factor-critical.
2. Derive simple forbidden patterns in factor-critical complements from the
   hypergraph incidence constraints, especially replication≤5, cost≤23 and
   support≥12 after isolated padding.
3. Investigate whether each factor-critical complement forces many disjoint
   block pairs (the perfect matching after deletion), producing enough cost
   slack/incidence separation to restrict possible hypergraph embeddings.
4. Use the perfect-pair colorings as certificate objects: for each critical
   graph type, store the deletion-witness perfect matchings rather than the
   generation history.
