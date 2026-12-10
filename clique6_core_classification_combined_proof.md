# Complete proof package: classification of the fifteen six-clique cores

## Theorem statement (finite core classification)

Let six distinct large blocks `B0,...,B5` of a reduced Erdos19 terminal leaf be pairwise
intersecting, where each `|Bi|∈{3,4,5}`, total cost is at most23, and every large block meets the
ambient support constraints of the reduced leaf.  Then the induced six-block core is isomorphic to
exactly one of the fifteen reconstructed core representatives.  More precisely, the proof below
first classifies the intersection geometry into ten types, then classifies private padding into
eighteen joint orbits, and finally excludes exactly three orbits by ambient support viability.

## 1. Exact PBD reduction

For each primal vertex `x`, set

```text
Q_x = { i : x ∈ B_i }.
```

The sets `Q_x` of size at least2 decompose the fifteen pairs of `K6`: linearity prevents overlap,
and pairwise intersection of the six blocks forces coverage.  Thus they form a pairwise balanced
design `PBD(6)`.  Vertices with `|Q_x|=1` are private padding of a single block and do not affect
the intersection geometry.

If `d_i` is the number of design blocks containing index `i`, and `p_i` is the number of private
vertices of `B_i`, then

```text
|B_i| = d_i+p_i,     0≤p_i,     3≤|B_i|≤5,
support = q+Σp_i,
cost = Σ (binom(d_i+p_i,2)-1).
```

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

## 2. Handwritten classification of PBD(6)

Let `r` be the maximum design-block size.

### `r=6`

The unique block is a sextuple: type **D9**.

### `r=5`

The quintuple covers all internal pairs.  The sixth vertex can join it only by five pair blocks;
no larger residual block is possible.  Unique type **D4**.

### `r=4`

Let the quadruple be `Q` and the outside vertices be `a,b`.  Every residual block contains at most
one vertex of `Q`; hence the only possible non-pair residual block is `{a,b,x}` with `x∈Q`.
There is at most one such triple because all of them contain the same pair `ab`.  Therefore exactly
two types occur:

* no residual triple: **D2**;
* one residual triple: **D7**.

### `r≤3`

All remaining design blocks are pairs or triples, so it suffices to classify edge-disjoint
triangle packings in `K6`.  At a vertex each triangle consumes two of five incident edges, hence
the replication number is at most2.  If there are `t` triangles, then `3t≤12`, so `t≤4`.

* `t=0`: unique all-pair type **D0**.
* `t=1`: unique type **D1**.
* `t=2`: two edge-disjoint triangles are either disjoint or meet in one vertex.  These are
  respectively **D6** and **D3**.
* `t=3`: incidence sum is9.  Since there are only three pairs of triangles, at most three vertices
  can have replication2, so the replication multiset is forced to be `{2,2,2,1,1,1}`.  Every pair
  of triangles intersects and no point is in all three.  Thus, up to relabeling, the triangles are

  ```text
  {x12,x13,u1}, {x12,x23,u2}, {x13,x23,u3},
  ```

  giving unique type **D5**.
* `t=4`: incidence sum is12, so every vertex has replication2.  The six vertices account for six
  intersecting pairs of triangles, exactly all `C(4,2)` pairs.  Hence every pair of triangles meets
  once.  Fixing one triangle `{1,2,3}`, the other three use `1,2,3` separately; their intersections
  must be the three outside vertices, forcing the unique Pasch configuration **D8**.

Therefore the unlabeled PBD(6) census is exactly ten types:

```text
D0,D1,D2,D3,D4,D5,D6,D7,D8,D9.
```

This replaces the353-labeled exact-cover computation by a short structural proof.  The computation
remains useful as an independent check, but is no longer the mathematical completeness bottleneck.

### Minimum-cost prefilter

Before padding, each design type already forces a minimum block size `max(3,d_i)` at index `i`.
The resulting minimum costs are:

```text
D0 54   D1 42   D2 26   D3 31   D4 19
D5 21   D6 30   D7 18   D8 12   D9 12
```

Hence `D0,D1,D2,D3,D6` cannot satisfy total cost≤23, regardless of private padding.  Only
`D4,D5,D7,D8,D9` enter the filler table.  This is a proof-level arithmetic elimination, not a
search heuristic.

## 3. Incidence vectors and finite padding search space

For each type, `q` is the number of intersection points/design blocks and `d` its incidence vector
(up to permutation).  Each coordinate `p_i` is constrained by
`max(0,3-d_i)≤p_i≤5-d_i`.

```text
type  q   incidence d                    padding tuples before cost/support
D0    15  (5,5,5,5,5,5)                  1
D1    13  (5,5,5,4,4,4)                  8
D2    10  (5,5,3,3,3,3)                  81
D3    11  (5,4,4,4,3,4)                  48
D4    6   (5,2,2,2,2,2)                  243
D5    9   (4,4,4,3,3,3)                  216
D6    11  (4,4,4,4,4,4)                  64
D7    8   (4,3,3,3,2,4)                  324
D8    7   (3,3,3,3,3,3)                  729
D9    1   (1,1,1,1,1,1)                  729
```

The total labeled padding search is therefore only2444 tuples before arithmetic filtering.
Cost/support filtering leaves eighteen joint `(design,private-vector)` orbits.  Joint canonicalization
is essential: private positions must be quotiented by the automorphism group of the design, not just
sorted as raw multiplicities.

## 4. Exact filler table

The eighteen solutions, indexed as in `clique6_pbd_solutions.txt`, are:

```text
0 sizes[5, 3, 3, 3, 3, 3] cost19 support11 private(0, 1, 1, 1, 1, 1)1 sizes[5, 3, 3, 3, 3, 4] cost22 support12 private(0, 1, 1, 1, 1, 2)2 sizes[4, 4, 4, 3, 3, 3] cost21 support9 private(0, 0, 0, 0, 0, 0)3 sizes[4, 3, 3, 3, 3, 4] cost18 support9 private(0, 0, 0, 0, 1, 0)4 sizes[4, 3, 3, 3, 3, 5] cost22 support10 private(0, 0, 0, 0, 1, 1)5 sizes[4, 3, 3, 3, 4, 4] cost21 support10 private(0, 0, 0, 0, 2, 0)6 sizes[4, 3, 3, 4, 3, 4] cost21 support10 private(0, 0, 0, 1, 1, 0)7 sizes[3, 3, 3, 3, 3, 3] cost12 support7 private(0, 0, 0, 0, 0, 0)8 sizes[3, 3, 3, 3, 3, 4] cost15 support8 private(0, 0, 0, 0, 0, 1)9 sizes[3, 3, 3, 3, 3, 5] cost19 support9 private(0, 0, 0, 0, 0, 2)10 sizes[3, 3, 3, 3, 4, 4] cost18 support9 private(0, 0, 0, 0, 1, 1)11 sizes[3, 3, 3, 3, 4, 5] cost22 support10 private(0, 0, 0, 0, 1, 2)12 sizes[3, 3, 3, 4, 4, 3] cost18 support9 private(0, 0, 0, 1, 1, 0)13 sizes[3, 3, 3, 4, 4, 4] cost21 support10 private(0, 0, 0, 1, 1, 1)14 sizes[3, 3, 3, 4, 5, 3] cost22 support10 private(0, 0, 0, 1, 2, 0)15 sizes[3, 4, 3, 3, 4, 4] cost21 support10 private(0, 1, 0, 0, 1, 1)16 sizes[3, 4, 3, 4, 3, 4] cost21 support10 private(0, 1, 0, 1, 0, 1)17 sizes[3, 3, 3, 3, 3, 3] cost12 support13 private(2, 2, 2, 2, 2, 2)
```

The three terminal-inviability exceptions are exactly solutions `4,11,14`; all have
`cost22/support10`.

## 5. Support-viability exclusion

In the reduced terminal leaf, ambient large-block support is at least12.  The three extra solutions
cannot occur:

1. their core cost is22;
2. the total cost budget leaves only1;
3. every additional large block has size at least3, hence cost at least2;
4. therefore no additional large block can be added;
5. the support remains10, contradicting support≥12.

Equivalently, a cheap filter is

```text
support(C) + 3 floor((23-cost(C))/2) ≥ 12,
```

because triples are the most support-efficient possible additional large blocks.  This filter accepts
all fifteen true cores and rejects exactly solutions `4,11,14`.

## 6. Recovered fifteen-core map

The exact solution-index/core map is:

```text
core0→7   core1→12  core2→10  core3→2   core4→3
core5→16  core6→15  core7→13  core8→9   core9→8
core10→1  core11→5  core12→6  core13→17 core14→0
```

Consequently the fifteen reconstructed cores are not merely an empirical anchored-enumeration
artifact: they are exactly the terminal-viable joint orbits of the handwritten ten-type PBD census
and the finite padding table.

## 7. Lean formalization shape

This proof suggests avoiding a general exact-cover reflection theorem.  A practical formalization
can be organized as:

1. derive the PBD edge-partition property from linearity and pairwise intersection;
2. formalize the elementary maximum-block-size cases and triangle-packing census;
3. prove the small bounded padding enumeration by finite interval arithmetic;
4. use a kernel certificate/table only for joint automorphism-orbit canonicalization;
5. prove the three exclusions by the one-line support argument;
6. map the remaining fifteen orbits to the concrete core representatives.

The remaining genuinely computational component is much smaller than the original anchored DAG or
a general exact-cover semantics proof.
