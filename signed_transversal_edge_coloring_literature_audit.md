# Signed-transversal edge-coloring literature audit

## Question

Can the universal-star signed-transversal subsystem be edge-colored by an existing theorem,
thereby avoiding the exact rank-3 generalized-Vizing core?

## Findings

No such exact theorem was found.

1. **Obszarski–Jastrzębski 2016, edge-coloring of 3-uniform hypergraphs.**  They state the
   generalized-Vizing-type conjecture `χ′(H)≤2Δ(H)+1` explicitly and note that it remains open
   for larger degrees.  Their elementary greedy bound is only about `3Δ−2` (or `N(H)+1`).
   This confirms that exact edge-coloring of arbitrary triple systems is the open core rather
   than a solved subroutine.

2. **Vance Faber 2017, linear hypergraph list edge coloring.**  The paper conjectures the rank3
   list form `q_list≤2Δ+1` and proves only sufficiently-large-rank/degree asymptotic results.
   It does not give exact finite thresholds.

3. **Recent k-partite k-graph list-coloring results.**  These are vertex/list-coloring theorems,
   not hypergraph edge-coloring theorems.  Moreover a signed-transversal system over arbitrary
   petals is not automatically 3-partite: a triple may use any three petal coordinates, so there
   is no fixed partition of petal coordinates/vertices into three parts guaranteed by the model.

4. **Signed-graph edge-coloring literature.**  This concerns signed ordinary graphs and is
   unrelated terminology; it does not apply to signed transversals of triple systems.

## Clique/Reed compression checkpoint

The elementary clique argument reported by R1 is sound as an upper-bound proof:

- a linear intersecting 3-uniform family with no common point has at most7 edges;
- hence for maximum vertex replication `D`, the line graph clique number is at most
  `max(D,7)`;
- for `D≥7`, if a Reed-type bound held for these line graphs, then
  `χ≤ceil((Δ_L+1+ω)/2)≤2D−1`, two below the generalized-Vizing target `2D+1`.

The equality-case assertion “essentially Fano” still requires separate proof, and `Δ_L≤3(D−1)`
is an inequality rather than equality.  Neither caveat affects the upper-bound compression.

## Conclusion

The universal-star/signed-transversal reduction is a genuine structural simplification, but it
does not bypass the mathematical difficulty.  It reframes exact generalized Vizing into a more
structured class: linear triple systems whose vertices are paired into petals and whose blocks
use at most one endpoint per petal.  The precise hard subproblem is list edge coloring with
large but correlated palettes inherited from the star colors.
