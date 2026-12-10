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
