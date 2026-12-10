# Order-8 monotone exact-cover scan audit

## Independent reproduction

Using the explicit graph semantics `H=C5+3K1`, equivalently `G=K3 join C5` with23 edges, the
monotone-pruned exact-cover scan reproduces the claimed values exactly:

```text
search nodes:       8,284
pruned nodes:       3,073
surviving covers:      60
(lcost,lsup):       (22,11) x30, (23,10) x30
```

The reproducer is `audit_order8_monotone_scan.py`.

## Soundness of the scan semantics

Vertices of `G` are the eight large blocks.  Edges of `G` are intersecting pairs of blocks.  A
primal intersection point lying in `r` blocks forms an `r`-clique in `G`; conversely, exact-cover
cliques are candidate intersection points.  Because exact covers cover every edge exactly once,
two blocks cannot share two distinct candidate points, so linearity is enforced automatically.

Clique sizes2–5 are sufficient here because `G` itself has no `K6`; no external lowclique
assumption is needed for this fixed order8 type.  Singleton incidences are deliberately omitted
and represented later as private points.

The incidence cap `x_v≤5` is sound: `x_v` is the number of nonsingleton intersection points
inside original block `v`, and the block size is at most5.

## Soundness of monotone pruning

For incidence vector `x`, define

```text
lcost(x) = Σ cost(max(3,x_v))
lsup(q,x) = q + Σ max(0,3-x_v)
```

where `cost(3)=2`, `cost(4)=5`, `cost(5)=9`.  During the scan every `x_v` is monotone
nondecreasing.  Hence `max(3,x_v)` and each cost term are monotone nondecreasing, so `lcost` is
monotone nondecreasing.  Therefore pruning any partial node with `lcost>23` cannot remove a
valid completion with total cost≤23.

## Terminal exclusion arithmetic

The 60 surviving covers satisfy `lcost=22 or23` and `lsup≤11`.

If the order8 core has an additional large block (`m≥9`), that block costs at least2.  Since the
core cost is at least `lcost≥22`, total cost is at least24, contradicting the cost cap23.

If the order8 core is the whole configuration (`m=8`), total cost≤23 leaves at most one unit of
slack above `lcost`.  Every upgrade from the incidence-minimal block size costs at least3:

```text
size3→4: cost2→5, increase3
size3→5: cost2→9, increase7
size4→5: cost5→9, increase4
```

Therefore no upgrade is possible.  Actual support is exactly `lsup≤11`, contradicting the
terminal reduced-leaf support requirement12/13.

This closes the arithmetic side of the earlier order8 soundness gap without any unjustified
incidence4/c4 cap and without exact-support dynamic programming.

## Remaining certificate obligation

The remaining completeness obligation is only the kernel-checkable exact-cover DFS/trace for the
8,284-node scan and validation of the60 leaf arithmetic rows.  This is small enough for a
finite certificate, but the trace must encode the first-uncovered-edge branching rule or an
equivalent complete branching rule.
