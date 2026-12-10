# Kernel-oriented PBD exact-cover certificate design

## Why this branch is kernel-scale

Unlike graph/census generation, the clique-index PBD enumeration is small enough for a kernel
certificate.  Independent exact-cover node counts using first-uncovered-pair branching are:

```text
PBD(6), intersection clique sizes2..6:
  search nodes:       1,573
  labeled complete designs: 353
  unlabeled design types:    10

PBD(7), intersection clique sizes2..7 plus incidence≤5:
  search nodes:      33,328
  labeled complete designs: 6,436
  unlabeled arithmetic types after filler: 7
```

The PBD(7) incidence≤5 prune is sound because incidence in distinct intersection-point cliques
cannot exceed the original block size, and all large blocks have size at most5.  High-order
intersection cliques themselves are not forbidden: for PBD(6), allowing sextuple intersection
points is necessary because the selected six blocks themselves may share one point, and PBD(7)
likewise retains subset sizes2..7.

## Certificate shape

A kernel-checkable certificate can avoid trusting the Python generator.  It should contain:

1. an exact-cover branching trie keyed by the bitmask of covered index pairs;
2. at each node, the first uncovered pair and the list of allowable intersection cliques;
3. leaf design blocks;
4. for each leaf, enough permutation/orbit data to place it in one of the finite unlabeled design
   types;
5. filler arithmetic tables for private counts `p_i`, with block sizes `s_i=d_i+p_i`;
6. the joint canonical `(design, private-vector)` keys.

The crucial semantic point is that `(design, size multiset)` is insufficient.  Private positions
must be canonized jointly with the design.  In PBD(6), solutions10 and12 have the same size and
private multisets but distinct joint orbits; in PBD(7), the two three-block paddings of the Fano
plane correspond to collinear versus noncollinear padded index triples.

## Exact PBD(6) arithmetic map

Using solution indices from `clique6_pbd_solutions.txt`:

```text
core0→7   core1→12  core2→10  core3→2   core4→3
core5→16  core6→15  core7→13  core8→9   core9→8
core10→1  core11→5  core12→6  core13→17 core14→0
excluded solutions: 4,11,14 (all cost22/support10)
```

The terminal support premise is essential.  Without support≥12, those three solutions are valid
isolated counterexamples.  With cost22 and residual budget1, no additional large block can be
added, so their support remains10 in the reduced terminal leaf.

## Exact PBD(7) arithmetic map

Seven unlabeled isolated types remain before terminal filtering.  The three excluded types are:

```text
cost23 support9:   non-Fano mixed pair/triple design
cost23 support10:  padded Fano, three padded indices noncollinear
cost23 support10:  padded Fano, three padded indices collinear
```

A cost23 core leaves zero cost budget, hence admits no additional large block.  Therefore these
supports cannot rise to the terminal threshold12 in a reduced leaf.  The viable seven-cliques are
exactly the padded Fano types:

```text
cost14 support7: seven triples
cost17 support8: one quadruple
cost20 support9: two quadruples
cost21 support9: one quintuple
```

## Remaining formal proof obligation

The missing formal step is not large computation; it is the exact-cover correctness theorem:
every pairwise-intersecting block clique yields a PBD leaf in the trie.  Once that theorem is
kernelized, the arithmetic tables are small enough for direct finite checking.
