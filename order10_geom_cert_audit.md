# O10G1 deterministic geometric certificate audit

Independent local replay:

```text
VERIFY OK rows2707 positives [1347,1992,2209,2254,2463,2581]
stats: nodes14513 branch10205 dead4304 colorings3854 positive6 excess4
rawsha fd1418133031eb929a574fc71445f4c52ea35b8b964486a87f3d651d88df8a4f
```

## Soundness audit

The certificate design is sound for the fixed terminal context.

- Restricted-growth coloring exactly quotients color permutations relative to the stored vertex
  order; no geometric coloring partition is lost.
- Direct candidates are transverse pairs/triples.  Size at most3 is forced by the three X-points.
- Exact edge disjointness correctly enforces linearity.
- Direct incidence cap2 is exact for all-triple factor blocks after one position is used for X.
- Excess is monotone and terminal support is exactly `23-excess`, so `>11` pruning and rejection
  of terminal success leaves in negative rows are sound.
- Low-excess complete covers are correctly failure for this terminal layer: they would give
  support>13, outside the ambient thirteen vertices.
- Branch masks are recomputed rather than trusted, and children are consumed in increasing
  candidate-index order.  Exact end-of-file is checked.
- Positive witnesses are independently validated for proper coloring, transverse cliques, exact
  coverage, incidence and support arithmetic.

## Caveats

- The certificate depends on the embedded abstract order10 catalog rows as input data; abstract
  completeness is a separate layer.
- It is still a computational tree certificate, not yet a Lean kernel checker.
- Nonmaximal direct cliques are allowed in the search.  This enlarges the search but does not hurt
  completeness: every geometric realization also has its maximal-clique representation, and any
  exact clique cover can conversely be realized by distinct points.
- The verifier default input path is machine-specific, but passing the certificate path explicitly
  works.
