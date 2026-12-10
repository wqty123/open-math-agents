# Order9 geometric classification: universal residual contexts

## Result

The connected-complement order9 exact5 abstract catalog (`228` types) was scanned in the three
terminal geometrically distinct universal-residual layers.  The scan exactly matches observed
positive types with terminal support12/13 in every layer:

| layer | terminal positive types | scan feasible | exact match |
|---|---:|---:|---|
| residual triple, factor contains unique quad | 47 | 47 | yes |
| residual quad, factor all triples | 28 | 28 | yes |
| residual triple, all blocks triples | 2 | 2 | yes, subset of first layer |

The first two layers overlap in12 types; their union is63 terminal order9 factor types.

```text
factor-quad residual-triple feasible:
0,5,7,15,22,24,29,42,50,55,58,63,65,66,83,92,96,104,115,128,134,137,139,141,148,149,151,153,154,156,157,161,175,176,178,185,195,196,200,201,203,207,209,210,217,224,225

residual-quad feasible:
11,42,54,55,56,72,80,110,130,134,136,139,147,156,157,162,165,176,178,182,195,202,209,210,216,219,221,224

overlap:
42,55,134,139,156,157,176,178,195,209,210,224
```

Search sizes after canonical restricted-growth color-partition deduplication:

```text
all-triple residual-triple:   20,671 nodes,   5,286 colorings
factor-quad residual-triple: 175,365 nodes,   4,712 colorings (early exit at first witness)
residual-quad:               297,605 nodes,  65,672 colorings
```

## Why there are three layers

A depth10 cost≤23 composition is either:

1. ten triples (`cost20`), or
2. nine triples plus one quad (`cost23`).

In the order9+one-residual decomposition:

- if the residual is a quad, it is necessarily the unique quad, so all factor blocks are triples;
- if the residual is a triple, either all blocks are triples (`cost20`) or the unique quad lies
  inside the order9 factor (`cost23`).

Thus a uniform capacity2 scan is insufficient for the residual-triple layer.  The initial version
found only the two all-triple types; adding the factor-quad capacity3 vertex gives the exact47-type
terminal layer.

## Geometric model

Let the residual block be `X` of size `s∈{3,4}`.  Since `X` is H-isolated, it is universal in the
factor intersection graph.  Assign to every factor vertex the point of `X` through which it meets
`X`.  This is a proper `s`-coloring of the complement factor graph `H`; unused color points are
represented naturally by color partitions with fewer than `s` nonempty classes.

Same-color pairs already intersect through `X`, so direct factor-factor intersection cliques must
be transverse to the color classes.  Every cross-color edge of the factor intersection graph `G` is
covered exactly once.  A factor triple has two non-X positions, hence direct incidence capacity2;
a factor quad has three non-X positions, hence direct incidence capacity3.

## Support/excess arithmetic

For residual quad or residual triple plus one factor quad:

```text
base support = 22
support = 22 - Σ(|C|-1)
terminal support12/13 ⇔ excess10/9
```

For all-triple residual triple:

```text
base support = 21
support = 21 - Σ(|C|-1)
terminal support12/13 ⇔ excess9/8
```

Here `C` ranges over direct intersection-point cliques.  Exactness is required by linearity.

## Completeness argument

For each proper color partition, the scanner branches on a first uncovered direct edge with fewest
currently legal cliques.  Every exact cover must cover that edge by one of those cliques, so the
branching is complete.  Incidence and excess are monotone downward, making cap pruning sound.
Color partitions are generated in restricted-growth canonical form, which removes only color
permutation duplicates and does not remove geometrically distinct partitions.

## Observed comparison

Observed positive contexts extracted from `critical_filter_cert.bin`:

```text
residual triple: 59 positive types total, 47 with support12/13
residual quad:   45 positive types total, 28 with support12/13
```

The scan matches the terminal subsets exactly.  Positive types occurring only at support10/11 are
correctly rejected under the terminal arithmetic.  This mirrors the order10 result.

## Files

```text
scan_order9_geom_contexts.py        canonical color scan, all-triple/residual-quad layers
scan_order9_factorquad.py           factor-quad residual-triple scan
analyze_order9_contexts.py          observed context/support comparison
order9_geom_positive_witnesses.json witness colorings and direct clique masks
```

## Caveats

- This is terminal geometry only, not context-free factor geometry.
- Low-support positive types can still be relevant through extension paths; they are outside the
  terminal direct geometric layer.
- The scan is not yet serialized as a deterministic binary trace.  Total size is small enough that
  such a trace is realistic.
- The abstract connected-complement order9 catalog remains an external finite input, though it is
  now independently cross-validated by odd-ear generation.
