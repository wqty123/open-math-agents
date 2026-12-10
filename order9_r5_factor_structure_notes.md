# Exact5-critical order-9 factor structure

For a triangle-free complement `H` of an exact5-critical order-9 graph `G`, the same
perfect-matching argument as the order11/exact6 case applies: independent sets in `G` have size
at most2, and deleting any vertex leaves8 vertices to be colored with4 colors.  Hence every
color class has size exactly2, so `H−x` has a perfect matching.  Thus exact5-criticality is
equivalent to factor-criticality in the triangle-free branch.

Computational validation on the exact5-critical order-9 catalog:

```text
exact5-critical order9 abstract types: 228
triangle-free types:                  170
triangle-free factor-critical types:  170
triangle-count distribution all:      0:170, 1:43, 2:13, 3:1, 4:1
```

The 85 exact5/order9 factors hit by geometrically positive lowclique order10 types have the
smaller distribution:

```text
triangle-free: 60
one triangle:  23
two triangles:  2
```

Consequences:

1. 60/85 positive factor types fall into the triangle-free/factor-critical branch, where small
   graph generation is especially tractable.
2. Only25 positive factor types are triangleful, and all have at most two triangles.
3. Geometric realizability appears to rule out the exact-critical triangle3/4 cases; this is a
   small structural arithmetic target rather than a broad graph-generation problem.
