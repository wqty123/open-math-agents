# Connected order10 exact5-critical generation census

Canonicalization-free support-connected generation of order10 maxdegree5 graphs reproduces the
complete candidate universe:

```text
attempts  33,767,745
viable    22,478,636
scans     69,611,575
iso tests 55,025,788
fulltotal  1,156,842
```

Filtering by exact5-criticality of the complement gives:

```text
connected exact5-critical order10 types: 2707
```

Layer critical counts:

```text
e15 4
e16 76
e17 392
e18 867
e19 881
e20 410
e21 71
e22 5
e23 1
```

No nauty or canonical labeling is used.  Representatives are deduplicated by a simple invariant
bucket plus exact backtracking graph isomorphism.  `fulltotal` is itself an exact reproduction of
the independently measured order10 maxdegree5 census, so the additional criticality filter does
not affect generation completeness.

Structural note: unlike order9 exact5 factors, the triangle-free branch is impossible here.  If
the complement factor graph is triangle-free, the exact-critical primal graph has independence
number at most2; deleting a vertex would leave9 vertices to be covered by4 independent color
classes, hence at most8 vertices, contradiction.  Thus all connected order10 exact5-critical
factors are triangleful in the complement representation.

## Positive-factor cross-match

The eight geometrically positive exact5/order10 factors extracted from disconnected order11 rows
are all present verbatim in this 2707-type census (`8/8` raw graph6 match).  Thus the positive
terminal cases occupy only a small subclass of the abstract exact-critical census.

Census structural distribution in the complement representation:

```text
edges:       full census 15x4,16x76,17x392,18x867,19x881,20x410,21x71,22x5,23x1; positive types 16x1,17x1,18x4,19x2
triangles:   full census 2..10, none triangle-free
             positive types 3x1, 4x5, 5x2
clique omega: full census 3 for 2637 types, 4 for70; all positive types omega3
```

The geometric terminal branch is therefore much narrower than abstract criticality: positive
examples have low triangle count and no K4 in the complement representation.
