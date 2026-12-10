# Handwritten classification of PBD(6)

This note replaces brute-force PBD enumeration by a short structural proof.  A PBD(6) here means
a decomposition of the edges of `K6` into cliques of size at least2.  In the clique-core application,
the six indices are the six pairwise-intersecting large blocks and each design block is one
intersection point.

## Canonical representatives for the labels

The labels refer to the following designs, writing `012` for the triple `{0,1,2}` and `01` for
the pair `{0,1}`:

```text
D0  01 02 03 04 05 12 13 14 15 23 24 25 34 35 45
D1  01 02 03 04 05 12 13 14 15 23 24 25 345
D2  01 02 03 04 05 12 13 14 15 2345
D3  01 02 03 04 05 12 13 145 234 25 35
D4  01 02 03 04 05 12345
D5  01 02 03 045 12 134 15 235 24
D6  01 02 03 045 123 14 15 24 25 34 35
D7  01 02 03 045 1234 15 25 35
D8  01 023 045 124 135 25 34
D9  012345
```

## 1. Reduction by maximum design-block size

Let `r` be the maximum size of a design block.

### `r=6`

The unique block is a sextuple.  This is the single-block design **D9**.

### `r=5`

After relabeling, the large block is `{1,2,3,4,5}`.  The only uncovered pairs are those joining
vertex `0` to the five internal vertices.  No further block of size at least3 is possible: such a
block would contain at least two internal vertices and repeat an already covered pair.  Hence the
five remaining pairs are singleton design edges.  This is **D4**.

### `r=4`

Let the quadruple be `Q={1,2,3,4}` and let the two outside vertices be `a,b`.  Every later block
contains at most one vertex of `Q`, since pairs inside `Q` are already covered.  Therefore the only
possible non-pair residual block is a triple `{a,b,x}` with `x∈Q`.

There can be at most one such triple, because every such triple contains the same pair `ab`.
Thus there are exactly two cases:

1. no residual triple: all remaining pairs are design edges, giving **D2**;
2. one residual triple `{a,b,x}`: after relabeling `x`, the rest are pairs, giving **D7**.

### `r≤3`

Then every design block is a pair or a triple.  The triples form an edge-disjoint triangle packing
in `K6`, and all edges not in triangles are pair blocks.  It therefore remains to classify
edge-disjoint triangle packings on six vertices.

## 2. Triangle packings in `K6`

At a vertex of `K6`, every triangle uses two of the five incident edges.  Hence a vertex lies in
at most `⌊5/2⌋=2` triangles.  If there are `t` triangles, counting triangle incidences gives

```text
3t ≤ 6·2,
```

so `t≤4`.

### `t=0` and `t=1`

`t=0` is the all-pair design **D0**.  All single triangles are equivalent under relabeling,
giving **D1**.

### `t=2`

Two edge-disjoint triangles cannot share an edge, so they either:

1. are vertex-disjoint; or
2. share exactly one vertex.

Each case is unique up to relabeling.  These are **D6** and **D3**, respectively.

### `t=3`

Let `r_v∈{0,1,2}` be the number of triangles through vertex `v`.  Then

```text
Σ_v r_v = 9.
```

Every vertex with `r_v=2` accounts for exactly one intersecting pair of triangles.  Since there
are only three pairs of triangles in total, at most three vertices can have replication2.  The
degree-sum equation therefore forces exactly:

```text
three vertices of replication2, three vertices of replication1.
```

Consequently every pair of triangles intersects, but no vertex lies in all three.  Hence the
three intersection vertices are distinct.  After relabeling the triangles must have the form

```text
{x12,x13,u1}, {x12,x23,u2}, {x13,x23,u3}.
```

Thus the three-triangle packing is unique up to isomorphism.  This is **D5**.

### `t=4`

Now `Σ_v r_v=12`.  Since every `r_v≤2`, every vertex has replication exactly2.  Each vertex
therefore accounts for one intersecting pair of triangles, giving six intersecting triangle-pairs.
But there are exactly `C(4,2)=6` pairs of triangles, so every pair of triangles intersects exactly
once.

Fix one triangle `{1,2,3}`.  No other triangle can share the same vertex of it with another
triangle, because that vertex would then have replication at least3.  Therefore the other three
triangles use vertices `1,2,3` respectively, one in each.  Their remaining six incidences must use
the three outside vertices `4,5,6`, and pairwise intersection of those three triangles forces each
outside vertex to occur exactly twice.  Up to relabeling they are uniquely

```text
{1,4,5}, {2,4,6}, {3,5,6}
```

or an isomorphic permutation equivalent to the Pasch configuration.  Hence the four-triangle
packing is unique.  This is **D8**.  (Equivalently, the leave graph is a perfect matching.)

## 3. Census conclusion

The exact census is therefore:

```text
maximum6:  D9                         (1 type)
maximum5:  D4                         (1 type)
maximum4:  D2,D7                      (2 types)
maximum3:  D0,D1,D3,D5,D6,D8          (6 types)
total:                               10 types
```

This agrees with the exact-cover computation but gives a short independently checkable
mathematical proof.

## 4. Why this helps the Lean bridge

The Lean formalization no longer needs a general exact-cover reflection theorem for PBD(6).
It only needs:

1. elementary linearity/pair-disjointness arguments;
2. the bounded replication count `r_v≤2` for triangle packings;
3. finite relabeling/uniqueness arguments for at most four triangles;
4. the small private-filler arithmetic table.

The handwritten census also isolates the exact design structures needed to explain the filler
solutions, rather than treating canonicalization as a black-box computation.
