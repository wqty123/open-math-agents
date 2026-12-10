# Compressed order8 terminal obstruction certificate

## Result

The corrected aggregate-shape route compresses the order8 obstruction to:

```text
63 integer shape vectors
+ small capacity/incidence tables
+ three orientation contradictions
+ three exact intersection arguments
+ residual exact-cover replay of only 194+325=519 nodes
```

This replaces the 8,284-node monotone exact-cover scan as the preferred mathematical proof target.
O8T1 remains a useful independent cross-check.

The earlier incomplete 52-solution draft is withdrawn: it omitted `bbb` and `aabbb`.

## Shape system

For `G=C5 join K3`, write the C5 vertices as `A` and the K3 vertices as `B`.  Every clique has one
of nine shapes:

```text
aa, ab, bb, aab, abb, bbb, aabb, abbb, aabbb
```

Tuple order in all tables is the order above.  Exact edge coverage gives

```text
aa+aab+aabb+aabbb                     = 5    AA edges
bb+abb+aabb+3bbb+3abbb+3aabbb         = 3    BB edges
ab+2aab+2abb+4aabb+3abbb+6aabbb       = 15   AB edges
```

There are exactly63 nonnegative integer solutions.  Reproducer:
`audit_order8_compressed_certificate.py`.

## Cost signatures and capacity orbits

For eight core blocks, cost≤23 leaves only

```text
8 triples                 cost16
7 triples + 1 quadruple   cost19
6 triples + 2 quadruples  cost22
7 triples + 1 quintuple   cost23
```

The automorphism group is transitive within `A` and within `B`, so the nontrivial capacity cases
reduce to

```text
one4A/one4B, two4AA/two4AB/two4BB, one5A/one5B.
```

Every A block has incidence at least2: its two AA edges cannot be covered by one clique because
`G[A]=C5` is triangle-free.  Every B block has incidence at least3: it has five AB edges and one
clique covers at most two of them.  Incidence is bounded above by actual block size.

Filtering the63 shape vectors by these incidence totals gives:

```text
all3, one4A, two4AA, one5A: only B,C,D below
one4B, two4AB:              only A--H below
two4BB, one5B:              those 8 plus five support<=10/11 vectors
```

The eight key vectors are

```text
A=(0,1,1,3,0,0,2,0,0)
B=(1,1,0,2,1,0,2,0,0)
C=(1,3,0,3,0,0,0,0,1)
D=(2,3,0,0,0,0,3,0,0)
E=(0,2,0,5,0,0,0,1,0)
F=(1,1,0,3,2,0,1,0,0)
G=(2,3,0,1,1,0,2,0,0)
H=(2,5,0,2,0,0,0,0,1)
```

## Why low-cost signatures have no exact cover

### Orientation impossibility: C,D,E

- **C** `(aa1,aab3,aabbb1)` on the C5 edges: an `aabbb` edge contributes all three B incidences at
  each endpoint, so both neighboring edge cliques would have to be `aa`; there is only one `aa`.
- **D** `(aa2,aabb3)`: two `aabb` edges cannot be adjacent, but three edges in C5 cannot be
  pairwise nonadjacent.
- **E** `(aab5, ab2, abbb1)`: every vertex is incident to two `aab` edge cliques, leaving residual
  AB capacity1.  The single `abbb` clique has B-weight3 wherever it is placed, impossible.

### Exact intersection contradiction: A

Up to the dihedral symmetry of C5 the AA-edge types are

```text
aab,aab,aabb,aab,aabb   (edges e0,...,e4)
```

Let `P2,P4` be the B-pairs of the two `aabb` cliques and `b3` the singleton B of the middle `aab`
edge `e3`.  At the two endpoints of `e3`, exactness forces `b3` to be the complement of both `P2`
and `P4`.  Hence `P2=P4`.  But the two `aabb` B-pairs and the unique `bb` pair must be the three
distinct edges of K3, contradiction.

### Exact intersection contradiction: B

Up to symmetry the AA-edge types are

```text
aa,aab,aabb,aab,aabb
```

and the single-A cliques are forced: `ab` at the vertex between `aabb+aa`, and `abb` at the vertex
between `aa+aab`.  Let the first `aab` singleton be `x`, the neighboring `aabb` pair be `P`, and
the `abb` pair be `Q`.  At the other endpoint of that `aab` edge, exactness gives `x=comp(P)`.
At the `aa+aab` vertex, exactness then gives `Q=comp(x)=P`.  Thus the `abb` and `aabb` cliques cover
the same BB edge, contradicting exact BB coverage.

### Incidence contradiction for H in one4B

Vector H has AA types `aa2,aab2,aabbb1` and five `ab` cliques.  Both neighbors of the `aabbb` edge
must be `aa`.  The endpoints of `aabbb` already have all three AB edges covered, so no `ab` can be
anchored there.  The remaining three A vertices have residual AB capacities `2,1,2`; the five `ab`
cliques therefore occupy exactly `2,1,2`.  Two A vertices then have total incidence4.  In `one4B`
all A blocks are triples, so their incidence cap is3: contradiction.

### Residual replay for F,G

The remaining low-cost vectors are rejected by a small shape-count constrained exact-cover replay:

```text
F: 194 nodes, 0 solutions
G: 325 nodes, 0 solutions
```

Positive controls validate the same scanner: it finds the real covers for the two actually occurring
support10/11 vectors.

Consequently there are **no exact covers at all** in the cost16 or cost19 signatures.

## High-cost signatures

For both high-cost signatures the total core block size is26:

```text
6*3+2*4 = 7*3+1*5 = 26.
```

Thus support depends only on the aggregate vector:

```text
support = q + Σ(s_v-x_v) = q + 26 - (XA+XB).
```

Among incidence-feasible vectors, support12 occurs exactly for A,B,C,D; all others have support≤11
and none has support13.  A,B are impossible by exact-intersection contradictions and C,D by the
orientation arguments above.  Hence every realizable high-cost core has support at most11.

Finally, cost22/23 leaves no budget for even one additional triple block (cost2), since that would
already exceed the total cap23.  Therefore order8 cores cannot contribute terminal support12/13
rows, bare or extended.

## Audit output

`order8_compressed_audit_output.txt` currently reports:

```text
aggregate vectors63
orientation viability: C,D,E zero
relaxed scans: F 194 nodes/0 solutions, G 325 nodes/0 solutions
positive controls: 30 and90 solutions
```

## Remaining certificate engineering

1. Serialize deterministic proof trees for the 194- and 325-node F/G scans.
2. Kernel-check the63-case integer table and incidence-capacity filtering.
3. Formalize the three short C5 orientation/intersection arguments.

This is substantially smaller and more structural than replaying the full 8,284-node O8T1 tree.
