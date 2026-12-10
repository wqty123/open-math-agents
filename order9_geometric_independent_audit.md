# Independent audit: order9 universal-residual geometric classification

## Result

I independently implemented the three-layer terminal scan over the 228-row connected-complement order9 exact5 catalog and reproduced the exact type counts and type sets:

```text
all-triple residual triple:      2 feasible, exact isomorphism match
factor-quad residual triple:    47 feasible, exact isomorphism match
residual quad:                  28 feasible, exact isomorphism match
```

Because the locally available generated catalog is ordered differently from the coordinator catalog, indices are not directly comparable. I compared types up to graph isomorphism. In every layer every scanned feasible type matched exactly one witness type, and every witness type was matched exactly once.

The witness JSON itself also validates with zero errors in all three layers.

## Factor-quad/capacity3 correction

The capacity correction is mathematically necessary and correct.

Depth10 cost≤23 permits only:

```text
10 triples, cost20
9 triples + 1 quad, cost23
```

Therefore, in an order9-factor+one-universal-residual decomposition:

1. if the residual is a quad, it is the unique quad and all factor vertices are triples;
2. if the residual is a triple, either all blocks are triples or the unique quad is inside the factor.

A uniform capacity2 scan is incomplete in case2. The unique factor quad has size4, uses one position to meet the universal residual block, and therefore has exactly three positions available for direct factor-factor/private incidences. Hence its direct incidence cap is3. All factor triples have cap2.

The scan must existentially quantify the position of the unique quad: the abstract intersection graph does not encode block sizes. My independent scan tried all9 possible quad vertices. The witness JSON correctly records `quadVertex`, and validated witnesses use several different quad positions. Any certificate format must preserve this field.

## Support arithmetic audit

The support arithmetic is correct:

```text
residual triple, factor contains quad:
  outside-X positions = 8*2 + 3 = 19
  plus 3 positions of X gives base22
  support = 22 - excess
  terminal support12/13 ⇔ excess10/9

residual quad, factor all triples:
  outside-X positions = 9*2 = 18
  plus 4 positions of X gives base22
  same terminal excess10/9

all-triple residual triple:
  outside-X positions = 9*2 = 18
  plus 3 positions of X gives base21
  terminal support12/13 ⇔ excess9/8
```

Here excess is `Σ(|C|-1)` over nonsingleton direct cliques. Singleton/private positions fill the remaining positions, so the formula is exact.

## Geometric model audit

The coloring model is sound:

- an H-isolated residual block is universal in the factor intersection graph;
- linearity makes every factor block meet it in exactly one point;
- the incidence point in `X` gives a proper `s`-coloring of complement `H`, with `s=3` or4;
- same-color pairs already intersect through `X`, so direct cliques must be transverse;
- every cross-color intersection edge is covered exactly once;
- direct clique sizes are at most `s` because there are only `s` color classes.

Restricted-growth canonical color partitions are legitimate because the points of `X` are unlabeled: any proper coloring can be relabeled by a color permutation without changing the direct-cover problem. This removes permutation duplicates only.

## Witness validation

Independent checks passed for all witnesses:

```text
allTripleResidualTriple: 2/2 valid
factorQuadResidualTriple:47/47 valid
residualQuad:           28/28 valid
```

Checks included proper coloring, transverse G-cliques, exact edge coverage, no overlaps, correct size range, cap2/cap3 incidence arithmetic, excess/support consistency, and terminal support12/13. Residual-quad witnesses correctly include size4 direct cliques; residual-triple witnesses use only sizes2/3.

## Independent scan statistics

My implementation used independent candidate generation and exact-cover recursion, with the same canonical-coloring idea but different ordering details:

```text
alltriple:   23,393 nodes,  5,323 colorings, 2 successes
factorquad: 197,743 nodes, 42,604 colorings,47 successes
resquad:    313,603 nodes, 64,315 colorings,28 successes
runtime:    about4.3s using8 processes
```

These node counts are not expected to equal the coordinator's counts because quad-vertex iteration, tie-breaking and early-exit details differ. The exact isomorphism-class agreement in all three layers is the significant audit result.

## Caveats

- This is terminal geometry only; support10/11 positive types are outside the terminal layer.
- The abstract order9 catalog remains an external finite input.
- A kernel certificate must encode the existential quad vertex and per-layer base/capacity parameters explicitly.
- A deterministic scan certificate needs fixed tie-breaking and a reproducible canonical coloring order.

## Bottom line

The factor-quad/capacity3 correction is sound and necessary. I consider the order9 three-layer geometric model validated, with exact independent type-set agreement in every layer.
