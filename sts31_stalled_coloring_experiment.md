# STS(31) stalled-coloring experiment

## Purpose

Test whether the numerical hard-core gates correspond to actual 0/1-move stalls in a concrete
large STS. This is experimental evidence only, not a proof.

## Model

Use the projective STS(31): points are nonzero vectors in `F_2^5`, and triples are

```text
{x,y,x xor y},  x<y<x xor y.
```

It has 155 triples, replication15, and each triple intersects42 others. Remove one triple `T`
and greedily/randomly recolor the remaining 154 triples with31 colors, then use local search to
minimize colors that do not touch `T`.

## Observed behavior

Across ten random restarts, local search always found colorings in which **every** one of the31
colors touched `T` (so no 0-move). Example for `T=(1,4,5)`:

```text
color-hit cardinality counts against T:
0 hits: 0 colors
1 hit :20 colors
2 hits:11 colors
3 hits:0 colors
```

Thus the total incidence count is exactly `20+2*11=42`, as required. In general, if
`n1,n2,n3` are the hit-count color numbers and all31 colors hit `T`, then

```text
n1+n2+n3=31
n1+2n2+3n3=42
⇒ n1−n3=20.
```

So `(20,11,0)` is only the observed solution, but at least20 singleton-hit colors are forced.
Nevertheless, the same coloring had:

```text
one-move recoloring opportunities: 16
two-move (α,γ,B,E) patterns:          48
```

Other runs had 16–19 one-move opportunities and 38–54 two-move patterns. No example was found
that was simultaneously 0-move-stalled and 1-move-stalled, even after explicitly biasing local
search toward zero free colors.

## Interpretation

This supports the interface-gap diagnosis:

- The arithmetic stall inequality may hold tightly for STS, but actual partial colorings still
  appear to have recoloring leverage.
- Requiring all colors to touch `T` forces many singleton-hit colors (20 of31 in the example).
  Those singleton colors create many potential one-move recolorings.
- Even when one-move opportunities are artificially suppressed in the objective, the explicit
  two-move pattern is abundant.

This is not evidence that the theorem is easy in general: the experiment uses the highly regular
projective STS(31), and local search is not a proof. It does suggest that retaining color-class
semantics is essential; the bare `(D,m)` numerical existential misses exactly the constraints
that make real colorings escape the arithmetic worst case.
