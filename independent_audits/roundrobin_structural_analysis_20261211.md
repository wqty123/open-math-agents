# Round-robin structural analysis, 2026-12-11

This note isolates the mathematical structure behind the round-robin terminal lane.  It is an
analysis artifact, not a completeness proof.

## Correct terminal semantics

The terminal large-block coloring problem is **ordinary proper list coloring**, not injective
SDR.  Large blocks may share a color when they are disjoint.  This matters quantitatively:

* random depth11/support13 rows: ordinary round-robin hit within 300 random templates in
  100/100 sampled rows, mean first hit 3.01, max 18;
* injective-SDR hit in the same experiment: 99/100 rows, mean first hit about 53.8.

Thus injective SDR is a strong sufficient compression mode, but should not be the mathematical
target.

## Vertex-safe-color reformulation

Fix the cyclic round-robin coloring of pairs, where the cyclic partner of `x` in color `c` is
`c-x`.  A vertex `x` is safe for color `c` when either:

1. `x` is the loop/fixed vertex of color `c`, so `c-x=x`; or
2. the pair `{x,c-x}` is covered inside some large block.

For a large block `B`, color `c` is allowable exactly when every `x∈B` is safe for `c`.
Equivalently, if `S(x)` denotes the set of safe colors at `x`, the block list is

```text
L(B) = ⋂_{x∈B} S(x).
```

For pure-triple rows, if `rep(x)` is the number of large triples through `x`, then

```text
S(x) = {2x} ∪ {x+y : y is a covered neighbor of x},
|S(x)| = 1 + 2 rep(x).
```

For depth11 pure-triple rows and depth10 rows with nine triples plus one quadruple, there are 33
covered pairs.  Hence the total vertex/color safe-incidence budget is

```text
13 loop incidences + 2*33 covered-pair incidences = 79.
```

This is a compact exact-cover/list-coloring formulation of the terminal problem.

## Generalized Lean glue

`LowcliqueCyclicRoundRobinGlue.lean` now contains the exact cross-block shielding interface:

* `cyclicCoveredSafeColor L B c` allows the partner `c-x` to be covered together with `x` in
  **any** large block, not necessarily in `B`;
* `exists_coloring_of_cyclicCoveredSafe_largeColors` proves the full proper-coloring glue under
  ordinary proper large-block coloring;
* the file compiles with axioms `[propext, Classical.choice, Quot.sound]`.

The older `cyclicSafeColor` same-block condition is strictly stronger.  It is insufficient as a
universal terminal form: in a 100-row sample, ideal/same-block-only ordinary list coloring found
no successful template within 300 random templates for any row.

## Anchor-restricted algebraic form

For a triple `T={x,y,z}`, choose one vertex `z` as the apex and use the internal pair `x,y` as an
anchor.  Its candidate cyclic color is `x+y` (in the vertex labeling).  The third vertex is safe
exactly when

```text
w := x+y-z
```

is either `z` itself (the arithmetic-progression/ideal case) or a covered neighbor of `z` (the
cross-block shielding case).  Thus each triple has at most three anchor candidates, one per apex.

Computational evidence on depth11/support13 pure-triple rows:

* restricting the lists to these anchor candidates still gave hits for 100/100 random rows within
  200 random templates;
* mean first hit was 26.16 templates, max 153;
* in a 2000 row-template sample, 127 templates were fully colorable;
* every successful template had minimum anchor-list size exactly 1;
* 1592/2000 failing templates had at least one empty anchor list, and only 281 failed with all
  anchor lists nonempty.

The successful colorings are usually **not injective**.  In 50/50 sampled first-hit colorings,
some colors were reused on disjoint blocks.  Typical color-class size patterns were dominated by
pairs and triples, so a proof must exploit reuse and cannot be reduced to injective orientation.

This is currently the strongest structural compression: existence of a labeling in which every
triple has a valid apex anchor, followed by ordinary proper coloring of a tiny three-choice list
problem.

## Minimal obstruction statistics

For unrestricted ordinary list coloring, inclusion-minimal failing subsets up to size 4 had the
following approximate expectation per random row-template in one depth11 sample:

```text
size1 empty list:       0.770
size2 obstruction:      0.177
size3 obstruction:      0.125
size4 obstruction:      0.095
total size≤4:           1.167
```

Templates with no size≤4 obstruction were colorable in 181/198 sampled cases (about 91%).  The
remaining failures are sparse size≥5 interactions.  This supports a finite-local-obstruction plus
LLL/alteration proof strategy, but a bare first-moment argument is not yet sufficient.

## Negative/control results

* Completion to a full Steiner triple system is not a universal route: only 29/100 sampled
  depth11 pure-triple rows were completable to STS(13) in a quick exact-cover test.
* Same-block ideal shielding alone is far too strong; it misses nearly all successful terminal
  assignments.
* Fixed balanced class-uniform coloring is also too strong: in a 100-row test, no row found a
  class-uniform solution within 30 random templates.

## Recommended proof route

1. Use the vertex-safe-color/common-color formulation as the structural interface.
2. Prove existence of apex anchors.  The key algebraic unit is the parallelogram relation
   `x+y=z+w`, with the degenerate AP case `x+y=2z`.
3. Treat large-block coloring as an ordinary proper coloring of a hypergraph intersection graph
   with lists of size at most 3 in the anchor-restricted model.  Reuse on disjoint blocks is
   essential.
4. Analyze empty-anchor avoidance and singleton conflicts probabilistically.  LLL/alteration is
   more plausible than a direct expectation `<1` proof because the unconditional defect
   expectation is near or above 1.
5. Keep ordinary proper coloring as the kernel/checker semantics; injective SDR is only optional
   compression metadata.


## Linear-system refinement, later on 2026-12-11

The anchor equations are homogeneous linear equations over `Z13`.  For a cross-shielded apex they
have the form

```text
x+y-z-w=0,
```

and for an ideal arithmetic-progression apex they have the form

```text
x+y-2z=0.
```

Thus a choice of one apex anchor for every one of the 11 triples gives an 11-equation homogeneous
linear system in the 13 vertex labels.  Because every equation has coefficient sum zero, the
constant vector is always in the solution space.  If the system has rank 11, the solution space is
two-dimensional; when it contains an injective labeling, every injective solution in that space is
an affine reparameterization of one labeling.  This exactly matches the affine invariance of the
round-robin coloring.

Computational evidence now strongly supports this refinement:

* in 30 sampled successful anchor-restricted colorings, 28 had rank exactly 11 and the remaining
  2 had rank 10;
* a follow-up sample of 30 successful assignments all had rank 11;
* naive random spanning-tree equations rarely have injective solutions (2 row hits in 50 random
  rows over 50 random tree/orientation choices each), so the correct orientation equations are
  highly structured and cannot be chosen arbitrarily;
* successful orientation maps form functional digraphs with several self-loops (ideal anchors)
  and small directed cycles of length 2–4 (cross-shielding cycles).

This is currently the best precise mathematical formulation of the remaining existence problem:

> Prove that every admissible exact-five partial triple system admits a choice of apex anchors
> whose homogeneous `Z13` linear system has an injective solution, and whose induced anchor colors
> admit an ordinary proper coloring of the block-intersection graph.

The proper-coloring step remains nontrivial, but the successful lists have size only 1–3 and color
reuse on disjoint blocks is essential.


## Exact-five critical-core split

The exact-five chromatic hypothesis is essential.  In the reduced all-geometric scan, cyclic
round-robin is not universally necessary: rare non-exact rows fail even large finite template
libraries.  Thus a structural proof must use the exact-five/critical core, not merely linearity and
support.

For depth11/support13 pure-triple rows, the block-intersection graph is always exactly
5-chromatic.  In a 200-row sample, 122 contained a `K5` block-intersection clique and 78 had clique
number 4 with a larger 5-critical core.  In another 100-row sample, minimum 5-chromatic core sizes
were:

```text
size5: 61
size7: 11
size8:  8
size9:  13
size10:  6
size11:  1
```

The size5 cores have only two observed replication types, and both appear structurally rigid:

1. star type `(5,1^10)`: all five triples share one vertex;
2. nonstar type `(3,3,2,2,2,2,1)`: all sampled examples canonically reduce to the unique pattern

```text
{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,6}.
```

This gives a promising case split:

* prove anchorability for K5-containing rows by exploiting the rigid star/nonstar core and the
  absence of K6;
* classify the larger 5-critical cores in the K4-only branch; their orders are only 7–11.

A caution: once a K5 core exists, exact five-chromaticity imposes little on the remaining blocks.
Every additional block must miss at least one core block (otherwise K6), so it can reuse that core
block's color in the abstract intersection-graph coloring.  Therefore the anchor proof cannot rely
on additional chromatic constraints outside the core; it must use the core as an algebraic hub and
treat attachments flexibly.

