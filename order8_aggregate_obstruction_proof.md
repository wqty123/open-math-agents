# Order8 obstruction compressed through aggregate clique shapes

## Result

The order8 geometric exclusion can be compressed from the 8,284-node exact-cover DFS to a small
shape arithmetic proof:

```text
aggregate shape solutions: 52
after exact incidence lower bounds and cost/support arithmetic: 1 shape class
remaining class eliminated by a C5 adjacency argument: yes
```

Thus no order8 terminal geometric realization exists.  This does not replace the already generated
O8T1 certificate, but it is a much smaller mathematical proof target.

## Shape equations

Write the complement decomposition as `H=C5+3K1`, so `G=C5 join K3`.  Let `A` be the five C5
vertices and `B` the three join clique vertices.  Since `G[A]` is itself a C5 and `G[B]=K3`,
every intersection clique has one of the shapes

```text
aa, bb, ab, aab, abb, aabb, abbb
```

Exact edge coverage gives only three integer equations:

```text
aa+aab+aabb              = 5    (AA edges)
bb+abb+aabb+3abbb        = 3    (BB edges)
ab+2aab+2abb+4aabb+3abbb = 15   (AB edges)
```

There are exactly52 nonnegative integer solutions (`audit_order8_aggregate_obstruction.py`).

## Exact incidence lower bounds

Two structural lower bounds were missing from the first aggregate filter:

1. Every `A` vertex has incidence at least2.  It has two incident AA edges in the C5, and no
   intersection clique can cover both, because that would require a triangle in `G[A]` while
   `G[A]=C5` is triangle-free.
2. Every `B` vertex has incidence at least3.  It has five incident AB edges, while any clique
   contains at most two `A` vertices and hence covers at most two of those five edges.

Therefore all `x_A≥2` and all `x_B≥3`.  In particular `Σx_B≥9`.

Applying these bounds before the usual cost/support arithmetic leaves only one shape class:

```text
(aa,bb,ab,aab,abb,aabb,abbb) = (2,0,3,0,0,3,0)
q=8, XA=13, XB=9
```

The only terminally viable incidence pattern is, up to permutation of `A`,

```text
x_A=(5,2,2,2,2),  x_B=(3,3,3),  lcost=23, lsup=12
```

The other three originally reported classes fail even arithmetic once the exact lower bounds are
imposed:

- `(0,1,1,3,0,2,0)` has `q=7,XA=11,XB=10`; minimum-valid incidences give `lsup≤11`.
- `(1,0,1,1,0,3,0)` already has `XB=8<9`.
- `(1,0,1,2,1,2,0)` has `q=7,XA=12,XB=9`; minimum-valid incidences give `lsup≤10`.

## Final C5 orientation contradiction

In the sole remaining class there are no `aab` cliques.  Hence the five AA edges are covered by two
`aa` cliques and three `aabb` cliques.  Any three edges of a C5 contain two adjacent edges.  At the
shared `A` vertex of two adjacent `aabb` edges:

- each covering clique contains that `A` vertex and two `B` vertices;
- if their two `B`-pairs intersect, some `B` vertex lies in both cliques, so the same AB edge is
  covered twice, contradicting exactness;
- therefore the two `B`-pairs must be disjoint;
- but two 2-element subsets of the 3-element set `B` cannot be disjoint.

Contradiction.  Therefore the sole remaining aggregate class cannot occur.

## Consequence

The order8 terminal obstruction no longer needs an 8,284-node search as its primary mathematical
proof.  A kernel proof can instead check:

1. the finite shape equations and52 aggregate solutions;
2. exact incidence lower bounds;
3. the small arithmetic table leaving one class;
4. the final C5 adjacency/disjointness contradiction.

O8T1 remains useful as an independent computational cross-check, but the aggregate proof is the
preferred formalization route.
