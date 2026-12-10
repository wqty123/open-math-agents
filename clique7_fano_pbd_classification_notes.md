# Seven-clique classification and the Fano special case

## PBD reduction

The same dual intersection-point reduction used for six cliques applies to seven pairwise
intersecting large blocks.  Their intersection pattern is a PBD(7): a partition of the 21 pairs
of `K7` into intersection-point cliques.  If `d_i` is the number of design blocks containing
index `i`, then the corresponding original block size is `d_i+p_i`, where `p_i` counts
core-relative private points.  Since original block sizes are at most5, necessarily `d_i≤5`; this
is a sound generation prune because incidence never decreases during exact-cover completion.

The exhaustive enumerator `enumerate_clique7_pbd.py` therefore enumerates all pair partitions,
already pruning partial incidence above5.  It then applies exactly the same filler arithmetic as
in the six-clique classification.

## Isolated census result

```text
labeled complete PBD(7) designs passing incidence≤5: 6,436
labeled design+private arithmetic solutions:          2,340
unlabeled design+private solutions:                      7
```

The seven unlabeled isolated types are:

```text
A  cost23 support9   sizes 4,4,4,3,3,3,3   non-Fano mixed pair/triple design
B  cost14 support7   sizes 3,3,3,3,3,3,3   Fano design
C  cost17 support8   sizes 3,3,3,3,3,3,4   Fano design + one padded block
D  cost21 support9   sizes 3,3,3,3,3,3,5   Fano design + one size5 padded block
E  cost20 support9   sizes 3,3,3,3,3,4,4   Fano design + two padded blocks
F  cost23 support10  sizes 3,3,3,3,4,4,4   Fano design + three padded blocks
G  cost23 support10  sizes 3,3,3,3,4,4,4   Fano design + three padded blocks, different placement
```

Here “Fano design” means that the seven intersection-point cliques are the seven lines of the
Fano plane on the seven block indices.  Type B is exactly the Fano plane: seven triple blocks,
seven intersection points, cost14, support7.

For the two cost23/support10 padded-Fano types F/G, the distinction is the Fano geometry of the
three padded block indices: in solution5 the padded indices `{4,5,6}` are noncollinear, while in
solution6 the padded indices `{2,4,5}` form a Fano line.  They are therefore different
`(design,private)` joint orbits even though all size/support/cost statistics agree.

## Terminal-viability filter

As in the six-clique classification, the rooted reduction has the ambient large-block support≥12
assumption.  A cost23 seven-clique core leaves zero cost budget, so no further large block can be
added.  Types A,F,G, whose supports are only9/10, therefore cannot occur in the reduced terminal
leaf.  They are valid isolated linear configurations and must not be omitted if the proposition is
stated without the support/terminal-viability premise.

The remaining four types are exactly B,C,D,E.  All four have the same Fano-plane intersection
design; they differ only by core-relative private padding of blocks:

```text
cost14 support7:  seven triples
cost17 support8:  one quadruple
cost20 support9:  two quadruples
cost21 support9:  one quintuple
```

Thus, inside the reduced terminal leaf, every seven-clique is a padded Fano plane.  This is the
sharp form of the expected “Fano special case”.

## Empirical cross-check

A scan of the dominant reconstructed proofcert cores core0/core9 found actual seven-cliques only
in the following size compositions:

```text
core0: 7 triples, 6 triples+quad, 6 triples+quintuple
core9: 6 triples+quad, 5 triples+2 quads
```

Representative examples from every one of those compositions all had intersection-design size
multiset `[3,3,3,3,3,3,3]`, i.e. the Fano design.  This is supporting evidence only; the
completeness claim rests on the PBD enumeration and terminal-viability arithmetic.

## Caveat

As in the six-clique note, `p_i` private points are private only relative to the selected seven
clique blocks.  They may belong to external blocks in the ambient configuration.  Also, the
support≥12 terminal premise is essential; without it the three cost23 low-support isolated types
are counterexamples to a padded-Fano-only theorem.
