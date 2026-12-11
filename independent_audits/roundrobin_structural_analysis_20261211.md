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


## Star-K5 finite pairing construction

The star case has a concrete finite algebraic reduction.  Let the common center of the five core
triples have label `0` after affine normalization.  The two vertices outside the star core receive
nonzero labels; by scaling, call them `1` and `r` with `r∈{2,…,12}`.  The ten star-leaf labels are
therefore exactly `X=Z13\{0,1,r}`.

If the five star-leaf pairs can be labeled so that each pair sum either is `0` or lies in `X`, and
the five sums are distinct, then every core triple is safely apex-anchored at the center:

* sum `0` is the ideal loop case at the center;
* a sum in `X` is itself the label of a leaf, hence the center's partner is covered with the
  center in that leaf's core block;
* distinct sums give proper colors on the pairwise intersecting core.

All eleven residue cases have explicit solutions:

| r | five leaf-label pairs and sums mod 13 |
|---:|---|
| 2 | 3+4≡7; 5+6≡11; 7+9≡3; 8+10≡5; 11+12≡10 |
| 3 | 2+4≡6; 5+6≡11; 7+8≡2; 9+11≡7; 10+12≡9 |
| 4 | 2+3≡5; 5+6≡11; 7+8≡2; 9+10≡6; 11+12≡10 |
| 5 | 2+4≡6; 3+6≡9; 7+9≡3; 8+12≡7; 10+11≡8 |
| 6 | 2+3≡5; 4+5≡9; 7+9≡3; 8+12≡7; 10+11≡8 |
| 7 | 2+3≡5; 4+5≡9; 6+10≡3; 8+9≡4; 11+12≡10 |
| 8 | 2+3≡5; 4+5≡9; 6+7≡0; 9+10≡6; 11+12≡10 |
| 9 | 2+3≡5; 4+6≡10; 5+7≡12; 8+12≡7; 10+11≡8 |
| 10 | 2+3≡5; 4+5≡9; 6+7≡0; 8+11≡6; 9+12≡8 |
| 11 | 2+3≡5; 4+5≡9; 6+7≡0; 8+12≡7; 9+10≡6 |
| 12 | 2+3≡5; 4+5≡9; 6+7≡0; 8+9≡4; 10+11≡8 |

Thus the five star-core blocks are no longer obstruction-theoretic: they have a finite constructive
round-robin coloring.  This argument uses no randomness and no properties of the attachment blocks.

The remaining star-case problem is the six attachment triples.  They never contain the center
(otherwise they would intersect all five core blocks and form `K6`), so they lie on the twelve
noncenter vertices.  Computational evidence is encouraging: in a sample of 27 star rows, fixing the
core colors by the table above and then randomly assigning the finite label-pair/orientation choices
completed the attachment ordinary proper list coloring within 500 trials for **27/27 rows**.  This
is not yet a proof, but the sparse six-block attachment system now looks like the right place for a
probabilistic/alteration argument or a small structural lemma.


### Star attachment statistics

For the finite star-core construction, a random choice of residue case/table pairing, assignment of
label pairs to the five core blocks, orientation within pairs, and swap of the two outsider labels
had the following behavior in one 24-row star sample (100 trials/row):

```text
per-trial success probability range: 8%–39%
mean over rows: about 20%
rows with zero observed successes: 0/24
```

Thus star attachments are empirically easy, but a bare first-moment obstruction argument is still
insufficient.  In a second sample, the expectation of empty attachment lists plus singleton color
conflicts was about `1.32` per trial, and even defect-free trials succeeded only about half the
time.  The correct proof likely needs to use the sparse six-block attachment intersection graph
directly (pre-colouring extension/degeneracy), not just local empty-list avoidance.

A key structural restriction may help: no attachment triple can contain both leaves of any star
core pair, because then it would intersect that core triple in two vertices and violate linearity.
Hence the six attachment triples form a sparse linear triple system on twelve vertices that is a
partial transversal of the leaf-pair matching.


## Nonstar-K5 parametric core construction

The unique nonstar canonical core

```text
A={0,1,2}, B={0,3,4}, C={0,5,6}, D={1,3,5}, E={1,4,6}
```

has an exact parametric round-robin anchor construction.  Use the five cross-shield equations

```text
a0+a2=a1+a6
a3+a4=a0+a1
a5+a6=a0+a3
a3+a5=a1+a4
a4+a6=a1+a2.
```

After affine normalization `a0=0`, `a1=t`, their solution is

```text
(a0,a1,a2,a3,a4,a5,a6) = (0,t,9t,12t,2t,4t,8t)  in Z13.
```

For every nonzero `t`, the seven coefficients `0,1,9,12,2,4,8` are distinct, so the core vertices
receive distinct labels.  The induced anchor colors are

```text
(9t, t, 12t, 3t, 10t),
```

which are also distinct.  Thus the entire nonstar K5 core is anchored internally, without using
attachment blocks.  This is a finite algebraic proof, not a probabilistic experiment.

Preliminary extension evidence is strong: in a 17-row nonstar sample, fixing this core construction
and randomly assigning only the remaining six labels completed the attachment ordinary proper
coloring within 500 trials for **17/17 rows**, with mean first hit 6.24 and max 37.  As in the
star case, this is not yet an extension proof, but the remaining problem is now clearly isolated:
a sparse attachment system outside a rigid algebraically anchored K5 core.


## Nonstar attachment structure: negative finite-pattern result and first-moment data

The nonstar core has trivial automorphism group.  Nevertheless, quotienting attachment triples by
arbitrary permutations of the six outside vertices does not collapse the problem to a small finite
catalogue: in one sample all 35 nonstar rows had distinct canonical attachment patterns.  A finite
case analysis solely by core-stabilizer type is therefore unlikely to close the extension step.

Useful quantitative evidence for a probabilistic or alteration argument:

```text
expected empty attachment lists per random nonstar extension: about 0.64
expected singleton color conflicts: about 0.55
combined simple-defect expectation: about 1.19, with worst sampled rows near 1.9
```

Thus empty-list avoidance alone is plausibly below the first-moment threshold, but simple properness
defects push it back above one.  This suggests a proof using a weighted defect score, alteration,
or algebraic constraints rather than a bare union bound.  The attachment intersection graph is
sparse on average but not universally low-degree: sampled nonstar rows often had maximum attachment
degree 4 or 5, so a simple degeneracy/greedy proof is insufficient.

The Lean interface now contains kernel-clean formal statements of the nonstar construction:

```text
nonstarCoreCoeff_injective
nonstarCoreLabel_injective
nonstarCoreColor_injective
nonstarCore_crossShieldEquations
```

with axioms only `[propext, Classical.choice, Quot.sound]`.  A direct finite `decide` proof of the
full canonical `apexAnchoredRoundRobinColoring` instance hits recursion/classical-decidability
limitations, so the remaining Lean step should instead decompose the five anchors manually.


## K4-only size7/size8 finite core breakthrough

The full K4-only canonical census is much more concentrated than generic attachment patterns:

```text
size7: 1 canonical type, 104080 rows
size8: 7 canonical types, 105652 rows
combined: 209732 rows = 52.8% of K4-only rows = 22.9% of all depth11/support13 rows
```

For the unique size7 type and all seven size8 types, explicit finite witnesses now exist.  Each
witness gives:

- an injective cyclic labeling of the core support;
- an apex/internal-anchor choice for every core triple;
- loop or cross-core shielding for every apex;
- distinct colors on intersecting core blocks.

Moreover, for each of the eight representative rows, the witness was chosen so that the remaining
four (size7) or three (size8) attachment triples also complete to a full ordinary proper
round-robin coloring of all eleven large blocks.  Independent audit of the exported representatives
found no errors in large-large properness, residual-pair mixed avoidance, injectivity, or core
anchor consistency.

Artifact:

```text
independent_audits/k4_size7_size8_extendable_core_witnesses_20261211.json
```

This does **not** yet prove the extension theorem for every row of these types: attachments vary
within a canonical core type.  It does, however, show that the finite core constructions have enough
slack to complete real rows, and reduces the remaining size7/8 problem to only four/three sparse
attachment triples per row.  This is currently the most promising route to a large unconditional
structural closure.


### Parameter-space structure of the finite witnesses

The exported size7/size8 witnesses are not isolated accidents.  Extracting the homogeneous
`Z13` anchor equations from each witness gives:

```text
size7 rank1:  support12, 7 equations, rank7, solution dimension5
size8 rank2:  support13, 8 equations, rank8, solution dimension5
size8 rank3:  support13, 8 equations, rank8, solution dimension5
size8 rank4:  support12, 8 equations, rank8, solution dimension4
size8 rank5:  support12, 8 equations, rank8, solution dimension4
size8 rank6:  support12, 8 equations, rank8, solution dimension4
size8 rank7:  support13, 8 equations, rank8, solution dimension5
size8 rank18: support13, 8 equations, rank8, solution dimension5
```

Translation and scaling of all labels are symmetries of the cyclic round-robin coloring, so these
families still have roughly two to three essential degrees of freedom after quotienting affine
symmetry; support12 types additionally leave one outside-support label to assign.  This is exactly
the right order of magnitude to absorb the three size8 or four size7 attachment triples.  The next
structural step is therefore not more random searching: it is a triangular linear-system theorem.
First solve the finite core subsystem, then choose the remaining parameters so that each attachment
triple receives one internal-edge anchor whose apex is either a loop or is shielded by the already
anchored core.


## Lean finite-classification and triangular-extension interfaces

`lean_interfaces/LowcliqueCyclicRoundRobinGlue.lean` now also contains compiled interface definitions for:

- canonical K5 star/nonstar cores;
- canonical representatives of the twelve K4-only hypertypes (one size7 type and eleven size8 types);
- hypergraph isomorphism by explicit vertex permutation;
- exact five-critical intersection-core and minimum-critical-subfamily predicates;
- `smallCriticalCoreClassificationStatement`, the precise finite-classification proposition for
  size5/7/8 minimum critical cores in depth11/support13 exact-five rows;
- homogeneous `ZMod 13` linear forms and ideal/cross anchor equations;
- `triangularLinearExtensionWitness`, with unknown injective labeling `x : Fin13 → ZMod13`,
  explicit equation satisfaction, cross-shield ambient-cover correctness, injectivity, and proper
  color separation on intersecting blocks;
- `triangularLinearSystemExistenceStatement`, the hard existence proposition to be proved.

These are interfaces rather than completed proofs, but they pin down the exact mathematical target.
The file compiles with no warnings and the proved glue/nonstar lemmas retain only
`[propext, Classical.choice, Quot.sound]`.


## Triangular branch validation and exact finite witness formalization

Using R1's same-version reference package, random triangular branches were tested for the first five
rows of each of the twelve K4 hypertypes.  For every one of the sixty rows, an injective core
labeling satisfying a self-anchored/proper core branch and a full attachment completion was found
within at most 316 random trials.  Conditional completion after a core hit was often immediate.
This is strong evidence for the triangular extension theorem, but remains computational validation,
not proof.

The correct canonical core witnesses have small affine solution dimensions:

```
hypertype: core-support vertices / equations / rank / affine solution dimension
1:  10/7/7/3
2:  12/8/8/4
3:  11/8/7/4
4:  11/8/8/3
5:  11/8/8/3
6:  11/8/8/3
7:  12/8/8/4
8:  11/8/8/3
9:  11/8/8/3
10: 10/8/7/3
11: 10/8/8/2
12: 10/8/8/2
```

Since translation and scaling consume two of these dimensions, some types have little or no continuous
freedom for a fixed orientation system.  Type-uniform proofs therefore need orientation branching and
the attachment structure, not merely dimension counting.

`lean_interfaces/LowcliqueCyclicRoundRobinGlue.lean` now includes machine-verified finite witness
theorems for all twelve canonical K4 hypertype cores.  For each type there are explicit extended
labels, small kernel `decide` theorems for injectivity, each ideal/cross-shield anchor relation, and
proper color separation on intersecting canonical core blocks.  The witnesses are therefore available
as exact Lean facts rather than JSON search metadata.


### Correction: strict all-block anchor validation

An earlier triangular validation script fixed only the core colors and allowed attachment blocks to
use arbitrary ordinary list colors.  That was *not* a validation of the triangular anchor theorem.
A corrected strict test now requires every attachment block to use one of its own ideal/cross
apex-anchor colors, then verifies properness and residual-pair completion.

Using the same-version reference package, the strict test was run on the first five rows of each of
the twelve K4 hypertypes.  All sixty rows produced a strict full witness within at most 521 random
trials.  Thus the triangular extension theorem remains empirically plausible even in the strong
all-block anchored form.  This is still computational evidence, not a proof.

Important qualitative observations from the strict run:

- some core hits fail because at least one attachment has no anchor at all;
- some orientation combinations fail properness/list completion;
- nevertheless every tested row had a successful branch;
- the search often succeeds within tens to hundreds of trials, suggesting a nontrivial positive-density
  branching phenomenon rather than an isolated coincidence.


### Core-shielded strengthening

An even stronger validation disallowed attachment cross-shields outside the critical core: every
attachment had to be either ideal or cross-shielded by a core block.  All sixty sample rows
(first five rows in each of the twelve K4 hypertypes) still produced complete witnesses, with at
most 341 trials in this sample.  Thus the relevant theorem is not a long dependency chain but a
true two-level triangular system:

1. realize/anchor the finite critical core;
2. attach each remaining triple either by an ideal AP equation or by a cross equation whose shield
   pair lies inside the core.

`coreShieldedTriangularLinearSystemExistenceStatement` in the Lean interface now states this strong
form precisely.


### Final corrected core-shield validation

Two validation-script bugs were found and corrected: first, both the apex and shield partner must be
core vertices; second, they must occur together in one core block.  The exact criterion is therefore
`{apex,partner}` is an edge of a core triple.

Under this final exact criterion:

- the first five rows of each K4 hypertype still all had witnesses after sufficient search;
- hypertype5 row258 initially looked like a candidate obstruction but a witness was found after 123
  trials under a different seed;
- a compiled validator checked all 209,732 size7/8 K4-only rows.  209,720 hit within the first
  5,000-trial cap, and the remaining 12 hypertype1 rows all hit in a second pass within 3,816 trials.
  Thus row-level validation is 209,732/209,732, with zero avoidance-audit failures.
- success is still randomized computational evidence, not a type-uniform proof.

Artifacts:

- `validate_coreshield.cpp`: exact validator source;
- `coreshield_validation_combined.jsonl.gz`: per-row hit/trials data, with 12 `second_pass` rows;
- `exact_coreshield_examples.json`: one strict witness example per K4 hypertype.

The example witnesses use 7–10 cross anchors out of 11 blocks, so cross-shields are not merely rare
corrections in the random witnesses.  This should be compared with the loop-AP backbone experiment:
rank/injectivity may be easy for loop-only systems, but the successful core-shield branches currently
still use many cross equations.

### Deterministic nonstar finite-parameter witnesses

Because the nonstar K5 core is projectively rigid, its core labels can be enumerated as a finite
affine family rather than sampled randomly.  For six rows that were hardest under random
core-shielded search (`20,22,23,25,26,27`), deterministic enumeration over

```
canonical-core isomorphism × affine core parameter (a,b) × outside-label permutation
```

found exact core-shielded witnesses for all six rows.  The witnesses are exported in
`nonstar_deterministic_witnesses.json`.  This is a much stronger finite-parameter signal than random
representative witnesses, though still not yet a uniform proof over all attachment patterns.


### Loop-AP backbone versus cross budget

A local replication of the loop-only orientation scan on the first fifty reference rows gave
`rank11` in 49/50 rows, an injective nonzero null direction in 33/50, and full properness in 5/50.
Among the injective rows the best conflict counts were `0:5, 1:22, 2:5, 3:1`.  This supports the
mother session's observation that loop-only backbones are often one properness conflict away.

However, a labels-first exact minimum-cross search paints a cautionary picture.  For the first ten
rows, 100 random injective labelings per row were tested; whenever a complete anchored/proper choice
existed, the exact minimum number of cross anchors for that labeling was usually 5–8 (best observed
4).  Low-cross witnesses therefore do not occupy the generic part of labeling space.  This does not
refute the hybrid backbone theorem, because loop-AP solutions are highly structured and rare, but it
means random strict witnesses cannot be used as evidence for a small cross budget.

The Lean interface now contains `hybridLoopCrossTriangularSystemExistenceStatement budget`, so
budgets 0,1,2,... can be attacked or refuted as precise propositions.


## Corrected loop-backbone alteration audit (2026-12-11)

The first one-cross scanner had an implementation error unrelated to the mathematics: the apex coefficient was written to the outer row-index variable rather than the local apex variable.  After correction, the scanner agrees with the independent modular-RREF audit on loop backbones.

Corrected exhaustive alteration results:

- Rows 0--19: every rank-11 injective loop orientation with at most two properness conflicts was tested.  Replacing any one block equation by any valid covered cross-shield equation never produced an injective proper witness.
- Rows 0,1,2,4: the same exhaustive test for unordered pairs of two altered blocks also never produced an injective proper witness.
- For the fixed row-0 backbone orientation code 17951, there are 492 legal two-cross alterations.  An independent Python modular-RREF audit reproduced the C++ result exactly: rank histogram `{11:491,10:1}`, injective alterations `0`, proper alterations `0`.

This is negative evidence for the simple local theorem

> choose a low-conflict rank-11 injective loop-AP backbone, then repair it by changing at most two equations to cross-shield equations.

It does **not** disprove the broader hybrid triangular system with one or two cross anchors, because such a hybrid need not be reachable by altering a low-conflict loop backbone while keeping all other orientations fixed.  The evidence instead suggests a threshold phenomenon: low-cross witnesses are algebraically rigid or nonexistent, whereas the validated strict witnesses use substantially more cross anchors (typically five or more).

Reproducibility files:

- `test_loop_alter_corrected.cpp`
- `test_two_cross_alter.cpp`
- `check_fixedbase_twocross.py`
- `loopalter_corrected_first20.txt`
- `twocross_first5.txt`

## Apex-SDR separation theorem (2026-12-11)

A further structural simplification separates the loop-backbone problem into a trivial combinatorial
part and a genuinely algebraic part.

For a loop/AP anchor `x+y=2z`, the induced color is `2label(z)`.  Since multiplication by two is
injective in `ZMod 13`, injective labels make loop-color properness exactly a combinatorial
distinct-apex condition.  In particular, if the eleven triples have a system of distinct
representatives chosen as apices, every loop-only properness requirement is automatic.

There is a short counting proof that such an apex-SDR always exists for the depth-eleven/support-
thirteen rows, using only linearity and full support.  Suppose a Hall violator consists of `k`
triples whose union has at most `k-1` vertices.

* For `k≤8`, linearity gives `3k` distinct internal pairs, so `6k≤(k-1)(k-2)`, impossible.
* For `k=9`, pair counting forces union size exactly eight.  In a linear triple system on eight
  vertices every vertex has degree at most three, so nine triples would have only `27` incidences
  against a maximum of `8·3=24`, impossible.
* For `k=10`, the union has at most nine vertices, leaving at least four support vertices to be
  covered by the one remaining triple, impossible.
* For `k=11`, the union has at most ten vertices and there is no remaining triple to cover the at
  least three outside support vertices, impossible.

Hence no Hall violator exists.  The matching audit confirms this end-to-end: all `915889/915889`
reference rows have an eleven-block vertex-SDR (`apex_sdr_audit.txt`).

Consequences:

1. Loop-only properness is never the real combinatorial obstruction.
2. The rarity of loop-only witnesses is entirely algebraic: most proper apex orientations produce
   homogeneous AP systems with no injective nonconstant null direction.
3. Cross anchors should not be viewed as repairing a properness defect in an otherwise valid loop
   coloring.  They are needed to change the algebra itself.  This explains the negative one/two
   cross local-alteration result above and weakens the motivation for a low-cross loop-backbone
   theorem.

The Lean file now contains the proved kernel-level separation lemma
`loopApexColorsProperOfDistinct` and `loopApexBackbonePropernessStatement_proved`; multiplication
by two is proved injective directly through its inverse `7` in `ZMod 13`.  The SDR existence
proof itself is currently recorded mathematically here rather than formalized through a Hall
matching development.

## Generalized safe-color lists and vertex sumsets (2026-12-11)

The terminal-safe colors for a block factorize through vertices.  For a fixed injective labeling
`ℓ`, define the closed coverage neighborhood `N[v]` using the union graph of the large blocks.
Then the colors locally safe at `v` are exactly

```
S_v = { ℓ(v)+ℓ(y) : y ∈ N[v] }.
```

A color is safe for a triple `B={u,v,w}` exactly when it lies in `S_u∩S_v∩S_w`.  Thus the terminal
problem after choosing a labeling is a list-coloring problem whose lists are intersections of
algebraically structured vertex sumsets.  This is broader than the apex-anchor interface: a safe
color need not be the sum of an internal pair of the block.  In validated colorings, several
blocks indeed use such “external” safe colors.

Lean now contains this factorization interface: `labeledVertexSafeColor`,
`labeledCoveredSafeColor`, `labeledCoveredSafeColor_iff_vertexwise`,
`generalizedSafeListColoring`, and `generalizedSafeListColoringExistenceStatement`.

Independent replication on the first twenty rows used loop-AP rank-11 injective affine labelings.
Up to twenty emitted injective labelings per row were tested.  Rows without any injective loop
labeling are absent; for the eleven rows having such labelings, every row had at least one
safe-list-colorable labeling.  Per-label success rates were high (12/20 to 19/20 depending on
row).  Lists often have size one to four, but singleton constraints are usually consistent rather
than immediately contradictory.

Important structural observations:

* If a vertex has incidence one, its closed coverage neighborhood is just its unique block.  Hence
  that block's safe list is constrained to the three internal pair-sum colors.  Private vertices
  therefore restore part of the anchor structure even in generalized safe-list semantics.
* Incidence-two vertices have closed neighborhoods of size five, so their sumsets have at most
  five colors and still impose strong local constraints.
* Blocks can nevertheless receive externally generated safe colors.  These are essential in some
  successful list colorings and cannot be captured by apex anchors alone.

## Direct one-cross hybrid witness for row 0

Direct mixed-radix exhaustive search over all systems with at most one cross anchor found a row-0
witness after `1,060,411` systems (`subsetMask=2`, flat encoding `52122`), with no skipped
nullspaces.  The single cross equation is on block 1:

```
block [0,3,4], internal pair (3,4), apex 0, shield partner 1
```

The shield pair `{0,1}` is covered by block `[0,1,2]`.  The independent audit verifies all eleven
linear equations, injectivity, and properness.  In fact all eleven induced colors are distinct:

```
labels = [6,10,2,11,5,12,9,8,7,4,3,1,0]
colors = [12,3,5,1,8,7,11,2,6,4,10]
```

Thus one-cross hybrids can exist even when no low-conflict loop backbone can be locally altered
into them.  The correct interpretation of the earlier negative experiment is narrower: small-cross
witnesses are not reached by preserving a prechosen loop backbone, but they can arise globally in
the hybrid linear system.

Reproducibility files:

* `audit_apex_sdr.py`, `apex_sdr_audit.txt`
* `search_hybrid_budget2.cpp`
* `decode_hybrid_hit.py`, `hybrid_hit_audit.txt`
* `emit_loop_labels.cpp`, `emit_loop_labels20.cpp`
* `analyze_safe_lists20.py`, `aggregate_safe_colorability.py`
* `safe_success_examples.json`, `safe_analysis20.txt`

## First-twenty-row one-cross hybrid audit (2026-12-11)

A direct exhaustive search over all hybrid linear systems with zero or one cross anchor found a
witness for each of the first twenty reference rows.  The independent audit
`hybrid_hits_audit.txt` rechecks every witness directly from the reference row data:

* all loop/cross linear equations hold in `ZMod 13`;
* every cross-shield partner is genuinely covered with its apex;
* labels are permutations;
* no intersecting pair of large blocks has the same induced color.

The first twenty rows split into three zero-cross loop-only witnesses and seventeen one-cross
witnesses.  Some witnesses have rank ten rather than rank eleven, so restricting loop-only scans
to rank eleven misses valid solutions.  Several witnesses reuse a color only on disjoint blocks,
which is allowed by intersection-graph properness.

For row 0, a complete count over all zero/one-cross systems found exactly ten proper injective
witnesses among `8,207,811` systems: nine rank eleven and one rank ten.  Thus the witnesses are
rare inside the orientation/configuration space, but they exist broadly across rows.

This evidence supports the exact structural target

```
hybridLoopCrossTriangularSystemExistenceStatement 1
```

but with an important mechanism correction: the successful one-cross systems are generally not
obtained by locally altering a rank-11 low-conflict loop backbone.  They are global hybrid
linear-system solutions.  Dropping or replacing one loop equation changes the algebraic solution
space itself; it is not a small repair of a fixed loop labeling.

## Random thirty-row one-cross hybrid audit (2026-12-11)

To avoid row-order/type bias in the first-twenty test, thirty deterministic pseudo-random rows were
sampled uniformly from the `915889` reference rows.  All thirty rows have a zero/one-cross hybrid
linear-system witness.  The independent audit rechecked every equation, shield coverage,
label injectivity, and intersection properness: `30/30` pass (`hybrid_hits_rand30_audit.txt`).

This is strong row-level evidence for the exact structural proposition

```
hybridLoopCrossTriangularSystemExistenceStatement 1
```

across the full depth-eleven/support-thirteen exact-five census.  The evidence is not yet a proof:
the search is still finite-configuration enumeration, and hit density inside the orientation space
is low (row 0 has ten witnesses among about 8.2 million zero/one-cross systems).  A structural
proof must explain why at least one of these rare global linear-system configurations always lies
in the injective/proper region.

## Finite projective-line model of the one-cross extension (2026-12-11)

The successful witnesses have a clean finite-geometry interpretation.  All anchor equations have
coefficient sum zero, so their solution spaces contain the constant labeling and are invariant
under affine transformations `x ↦ a x + b`.  Properness and injectivity are invariant under these
transformations.

Choose the ten loop equations in a one-cross system.  In the generic rank-ten case their null
space `U` has dimension three.  Quotienting by the constant direction gives a two-dimensional
vector space, whose projectivization is a projective line with exactly fourteen points over
`F13`.  Each point is one affine-equivalence class of vertex labelings.  An eleventh anchor
equation also contains the constant direction; if independent, it cuts `U` in a plane and hence
selects exactly one point of this projective line.

Thus the one-cross triangular theorem can be reformulated as follows:

> Find a ten-loop orientation whose solution line contains an injective/proper affine labeling
> class, and a legal cross-shield equation selecting that point of the projective line.

For the row-0 witness, the ten-loop subsystem has rank ten.  Its affine solution classes consist
of the constant class plus exactly fourteen nonconstant projective classes.  Precisely one of the
fourteen is a permutation labeling; the cross equation selects exactly that class.  The raw counts
are `156 = 12·13` injective vectors, corresponding to one affine class.

This explains both the rarity of witnesses and why local alteration was the wrong model:

* a cross equation is not a small perturbation of a fixed loop solution;
* it is a projective-line selector inside the larger solution space of the ten-loop subsystem;
* rank-ten loop-only witnesses fit the same model when the final loop equation is dependent and
  leaves multiple affine classes available.

This finite projective-line selection problem is now the sharpest structural formulation of the
one-cross theorem.

## Properly edge-colored shadow-graph reformulation (2026-12-11)

The vertex-sumset safe-list structure has an equivalent graph-theoretic form.  Let `G` be the
shadow graph of the large-block family: an edge is present exactly when its two vertices are
covered together by some large block.  Under an injective labeling `ℓ`, give every shadow edge
`uv` the round-robin color `ℓ(u)+ℓ(v)`.  Because each round-robin color class is a matching, this
is a proper edge-coloring of `G` using thirteen round colors.

A round color `c` is safe for a large triple `B` exactly when every vertex of `B` is either

* the idle/fixed vertex of round `c`, or
* incident to a shadow edge of round `c`.

Thus terminal large-block coloring becomes:

> color each constituent triangle of the shadow graph by a round whose matching/loop covers all
> three vertices, with distinct round colors on intersecting triangles.

External safe colors are essential.  Restricting to colors of internal edges makes most successful
sample rows uncolorable, even though those rows are colorable in the full generalized semantics.
Hence apex-anchor-only constructions are inherently too narrow for the AP-list-coloring theorem.
The extra power comes exactly from outward matching edges in the properly edge-colored shadow
graph.

Bounded-round tests further caution against a simple five-class reduction: successful sample rows
typically need at least seven or eight distinct round colors in their list coloring, even though
the abstract block-intersection graph is five-colorable.  Any proof of the AP-list-coloring theorem
must therefore use the algebraic/matching structure rather than only abstract five-colorability.

## Independent AP safe-list replication and no-pure rows (2026-12-11)

An independent C++ implementation scanned all `3^11` loop orientations for a fresh deterministic
sample of one hundred reference rows.  For every rank-11 injective loop-AP affine labeling it
computed generalized safe-color lists directly from the reference coverage graph and ran exact
backtracking list-coloring.

Results:

```
96/100 rows have a rank-11 injective pure loop-AP labeling
96/96 of those rows have at least one injective loop-AP pattern whose safe lists are colorable
0 counterexamples to the AP-list-coloring implication in this sample
```

One example (row `377310`, orientation code `242`) was independently re-audited in Python: rank,
all eleven AP equations, safe lists, list coloring, and intersection properness all pass
(`ap_safelist_example_audit.txt`).

The four rows in this sample with no rank-11 pure-loop injective labeling are

```
707425, 161663, 610770, 308900
```

Each has a rank-ten one-cross hybrid witness, independently audited in
`hybrid_hits_nopure_audit.txt`.  Thus the exceptional pure-AP rows do not obstruct the broader
one-cross hybrid theorem in this sample.  This motivates a two-case structural architecture:

1. pure loop-AP case: prove the AP-list-coloring theorem;
2. exceptional case: prove a finite/low-cross hybrid extension theorem, with rank-ten systems
   explicitly included.

## Exact Lean interfaces for the two-case architecture (2026-12-11)

The Lean interface file now states the sharp propositions directly:

* `pureLoopAPLabelingWitness`: injective labeling plus valid ideal/AP anchors and equations for
  every block;
* `apListColoringTheoremStatement`: every pure loop/AP witness induces a generalized safe-list
  coloring;
* `pureLoopAPRow`: the pure-row predicate;
* `pureOrOneCrossHybridArchitectureStatement`: pure rows are handled by AP-list-coloring, while
  non-pure rows have a triangular hybrid witness with cross budget at most one.

These are interfaces, not proved theorems, but they now exactly match the experimentally isolated
architecture and compile cleanly.

## Rank-ten pure-loop completion and corrected SDR audit (2026-12-11)

The rank-11 restriction was too strong.  Because the anchor equations are homogeneous, rank ten
(nullity three) leaves a larger solution space that can still contain injective permutations.  An
exhaustive nullspace enumeration up to dimension four was run for the four rows that had no
rank-11 pure-loop witness in the independent hundred-row sample:

```
707425, 161663, 610770, 308900
```

All four rows have rank-ten pure loop-AP injective labelings, and all four have colorable
generalized safe-color lists.  Therefore the independent random-hundred sample currently gives:

```
100/100 rows have a pure loop-AP injective, safe-list-colorable witness
```

when rank ten is allowed.  Row `707425`, orientation code `3775`, was independently re-audited in
Python: rank ten, nullity three, all AP equations, injective labeling, safe lists, and proper list
coloring all pass (`ap_lowrank_example_audit.txt`).

This materially simplifies the structural target: cross anchors may not be needed as an exception
branch at all.  The central pure proposition is now exactly `apListColoringTheoremStatement`,
while the one-cross hybrid theorem remains a stronger/backup structural route and a compact
certificate format.

The vertex-sumset Lean interface was also sharpened: `closedCoverageNeighborhood`,
`vertexColorSumset`, `vertexColorSumsetCardinalityStatement`, and
`vertexColorSumsetMembershipCorrect` now expose the exact incidence/cardinality structure.  The
apex-SDR computational audit script was corrected to use the proper scipy matching orientation;
the corrected audit still confirms `915889/915889` rows have an apex-SDR, matching the independent
counting proof.

## AP13 interface and direct labeled terminal glue (2026-12-11)

The Lean interface now states the central pure embedding conjecture exactly:

```
arithmeticProgressionEmbeddingStatement
```

namely that every depth-eleven/full-support/exactly-five-chromatic linear triple row is a
`pureLoopAPRow`.  A direct labeled-coordinate terminal bridge is now proved:

```
exists_zmod_coloring_of_generalizedSafeListColoring
```

This theorem takes:

1. an injective vertex labeling `x : Fin 13 → ZMod 13`;
2. a generalized safe-list coloring of the large-block intersection graph;
3. residual pair edges colored by `cp {u,v} = x u + x v`;
4. the usual no-covered-pair-residual condition;

and returns a proper coloring of the whole large/pair union in `ZMod 13`.  The proof is kernel
elaborated and depends only on `[propext, Classical.choice, Quot.sound]`; no `native_decide` or
unverified reflection is involved.  Thus the remaining mathematical gap is exactly the existence
of AP embeddings plus the safe-list coloring theorem—not a semantic glue gap.

First successful-orientation statistics across the independent hundred-row sample show rank eleven
for 96 rows and rank ten for the four formerly exceptional rows.  Midpoint-multiplicity sequences
are highly nonuniform but fall into a small set of patterns, with maximum midpoint multiplicity
between two and five.  These statistics are a clue for orientation-selection structure, not yet a
proof.

## Canonical-color obstruction and AP correlation clue (2026-12-11)

The successful safe-list colorings are genuinely non-canonical.  For the first colorable pure-AP
orientation in each of the hundred independent rows, the canonical midpoint colors
`2ℓ(midpoint)` always had at least one intersecting conflict; the conflict-count distribution was

```
1:2, 2:8, 3:20, 4:17, 5:27, 6:10, 7:8, 8:2, 9:3, 10:1, 11:1, 12:1
```

Thus the AP-list-coloring theorem is not a disguised apex-distinctness theorem.  External/internal
noncanonical rounds are essential.

A useful probabilistic microstructure for the AP embedding problem was also computed exactly.  For
a random injective labeling, one specified orientation equation of a triple has probability `1/11`;
the event that a triple is AP in some orientation has probability `3/11`.  For two disjoint
triples the exact joint correlation ratio is `44/45`, independent of orientation.  For two triples
intersecting in one vertex the any-orientation joint correlation ratio is exactly

```
143/135 ≈ 1.059259
```

and orientation-resolved ratios are only `44/45`, `11/10`, or `11/9`; the strongest positive case is
when the shared vertex is the midpoint in both blocks.  These small rational correction factors are
a concrete explanation for why dense/intersecting exact-five rows have many more AP embeddings than
a naive independence estimate.  They suggest a possible graphical-correlation proof of AP13, though
they are not yet such a proof.

The orientation data support a unified mechanism.  Across the first successful orientations of the
hundred rows, intersecting block pairs have midpoint-role distribution

```
MM 14.94%, ME+EM 41.50%, EE 43.56%
```

whereas independent random orientations would give `MM 11.11%`, `ME+EM 44.44%`, `EE 44.44%`.
Thus successful AP embeddings are enriched exactly in the positively correlated shared-midpoint
(`MM`) case.  But shared midpoints are precisely the pairs whose canonical AP colors collide.  This
explains the otherwise surprising tension in the data:

1. positive correlation favors shared-midpoint orientations for existence of the AP embedding;
2. those same orientations make canonical midpoint colors highly improper;
3. generalized safe-list coloring supplies the additional flexibility needed to repair the coloring
   without changing the embedding.

This is currently the clearest structural narrative for why the pure-AP and safe-list-coloring
theorems should be true together.

### Exact shared-midpoint star amplification

There is a simple exact counting explanation for positive correlation in the extreme star case.  Let
`r` triples share one vertex `a`, be otherwise vertex-disjoint, and orient `a` as midpoint in every
triple.  After affine normalization `ℓ(a)=0`, each equation says that the other two vertices of a
block have labels `d` and `-d`.  The twelve nonzero residues split into six antipodal pairs.
Consequently the number of injective label assignments on the `2r+1` star vertices satisfying all
`r` equations is exactly

```
13 · (6)_r · 2^r,
```

where `(6)_r` is the falling factorial.  Since the total number of injective label assignments is
`(13)_{2r+1}`, the ratio of the true joint probability to the independent-equation baseline
`(1/11)^r` is

```
R_r = 22^r (6)_r / (12)_{2r}.
```

Numerically:

```
r=1  1
r=2  11/9       ≈ 1.222
r=3  121/63      ≈ 1.921
r=4  1331/315    ≈ 4.225
r=5  14641/945   ≈ 15.493
r=6  161051/945  ≈ 170.424
```

Thus shared-midpoint star constraints are strongly mutually reinforcing rather than independent.
The first successful row orientations show a matching aggregate trend: the fraction of incident
blocks in which a vertex is midpoint rises with incidence degree (about `0.196` at degree one,
`0.445` at degree five, versus `1/3` under random orientation).  The mechanism is therefore real in
aggregate, although actual witnesses are not pure one-center stars; mixed intersections and low-rank
dependencies still need a full theory.

## Rare pure-AP counterexamples and nearly-AP backbone (2026-12-11)

The pure-AP embedding conjecture is false in full generality.  The three reported rows were
independently rechecked with an exact CP-SAT model here and all are `INFEASIBLE`:

```
7 25 98 392 1568 2177 2320 577 5121 4132 2088
7 25 98 392 1568 2177 2320 577 5121 4132 4610
7 25 98 140 800 1344 2177 5152 2568 4240 2068
```

Deleting any one block makes every one of the three rows AP-feasible (33/33 deletion tests), so
they are block-deletion-minimal obstructions rather than containers of a smaller fixed forbidden
subconfiguration.

The first two rows share a ten-block prefix.  There are exactly 62 linearly compatible candidate
triples completing that prefix.  Exact CP-SAT classification gives 58 feasible completions and only
four infeasible completions:

```
(1,9,12), (2,6,10), (3,5,11), (4,5,7)
```

This is a very narrow exceptional family.  Relative to the natural center-0 star matching

```
A=(1,2), B=(3,4), C=(7,11), D=(6,9), E=(10,12), F=(5,8),
```

the fixed noncenter blocks have pair types `ADF, BCF, DEF, BCF, AEF`, while the hard candidates have
pair types `ADE, ADE, BCF, BCF`.  Thus the first two complete the fourth face of an
`ADEF` sign-tetrahedron, and the last two complete a triple of same-pair `BCF` sign faces.  Exhaustive
finite algebraic checks confirm that the corresponding sign-tetrahedron configurations cannot have
all required faces simultaneously AP.  This is currently the best candidate obstruction invariant,
although it only explains the center-star branch; nonstar embedding branches still need a complete
classification.

A second, possibly more important phenomenon appeared in exhaustive max-distinct scans.  For all
three infeasible rows, the best pure loop-AP labeling has exactly twelve distinct labels and exactly
one colliding noncovered pair:

```
ex1 collision (0,8), ex2 collision (1,3), ex3 collision (2,10)
```

Thus the exceptional rows are only one collision away from a pure AP permutation.  This motivates
the new Lean interface `nearlyInjectiveLoopAPEmbeddingStatement`: every exact-five row should have a
pure loop orientation whose labeling has at most one colliding pair.  If pure AP fails, one local
alteration may separate that collision.  The strict shielded hybrid scanner independently found
rank-ten one-cross witnesses for the first two counterexamples, but found no zero/one-cross witness
for the third under the strict coverage-shield semantics; whether the third needs two strict crosses
or whether the main-session CP-SAT cross model allows a weaker cross equation must be resolved.

A separate scanning experiment shows that all hundred random pure-AP rows have at least one
full-star-centered AP witness (some vertex is midpoint in every incident block), with highest
full-star center degree distribution `5:32, 4:56, 3:11, 1:1`.  However this is not a necessary
property of AP embeddings: CP-SAT explicitly finds no-full-star witnesses for several rows.  Hence
full-star compression is a useful sufficient branch/family, not a complete classification.

## Kernel-checked sign-tetrahedron obstruction lemmas (2026-12-11 later)

The finite orientation algebra underlying the repeated-pair obstruction has now been converted
from a Python audit into actual Lean kernel theorems in
`lean_interfaces/LowcliqueCyclicRoundRobinGlue.lean`:

- `zmodBCFSignFaceObstruction`
- `zmodADEFSignFaceObstruction1`
- `zmodADEFSignFaceObstruction2`

Each is proved by finite `decide` over `ZMod 13`; the file compiles `rc0` and `#print axioms` for
all three is exactly `[propext, Classical.choice, Quot.sound]`.  These are small but genuinely
proved forbidden-sign configuration lemmas.  They do **not** yet prove a full row obstruction,
because one still has to eliminate non-full-star orientation branches or connect every branch to
one of these sign configurations.

## Automorphism-group clue for the three rare counterexamples

A new independent NetworkX incidence-graph automorphism computation gives:

- counterexample 1: exactly 12 automorphisms;
- counterexample 2: exactly 12 automorphisms;
- counterexample 3: exactly 24 automorphisms.

By contrast, the first ten rows of `biglines_K5_d11.txt` have automorphism counts
`1,1,1,1,1,1,1,1,1,2`.  Element-order counts are also suggestive:

- counterexample 1: `{1:1, 2:7, 3:2, 6:2}`, the order distribution of the order-12 dihedral group;
- counterexample 3: `{1:1, 2:9, 3:8, 4:6}`, exactly the element-order distribution of `S4`.

Thus the rare AP-infeasible rows appear to be highly symmetric exceptional systems rather than
generic exact-five rows.  This is presently only a strong empirical/structural clue, not a proof:
an AP embedding need not itself respect every hypergraph automorphism.  But it suggests a plausible
classification direction: obstruction arises when the automorphism group forces incompatible
antipodal/sign structure (explaining the tetrahedral sign patterns) or cannot be represented by
affine transformations of `ZMod 13` acting on a sufficiently rigid solution space.

Raw automorphism enumeration is in `independent_audits/counterexample_automorphisms.txt`.

## Status of the third counterexample's two-cross scan

The earlier local two-cross scan output for counterexample 3 was invalid because the scanner still
selected row 0.  After correcting `zrow` to 2, the exhaustive local scan did not finish within a
240-second timeout.  Consequently there is still **no valid exhaustive local two-cross conclusion**
for the third counterexample from this scanner.  The only trustworthy current facts remain the
CP-SAT pure-AP infeasibility of all three rows and the main session's exact min-cross optimization
for the first two rows.

## Wedge matrix-tree reformulation of the minor criterion (2026-12-11 latest)

The rank-11/minor criterion suggested by the main session has a useful exact combinatorial
expansion.  For an oriented block with midpoint/apex `z` and endpoints `x,y`, its row is

```
e_x + e_y - 2e_z = (e_x - e_z) + (e_y - e_z).
```

Thus the row is the sum of the incidence vectors of two directed half-edges `z→x` and `z→y`.
Write `A = M N`, where `M` chooses the two half-edges in each block and `N` is the ordinary directed
edge-vertex incidence matrix.  Cauchy–Binet then expands every 11×11 minor indexed by deleting two
vertices `{r,s}` as a signed sum over choices of exactly one half-edge from each block.

Empirically and algebraically, each nonzero term is `±1` precisely when the selected eleven edges
form a two-component spanning forest in which `r` and `s` lie in different components.  Therefore:

> deleting-pair minor = signed number of one-edge-per-block two-forests separating the deleted pair.

This was independently checked exactly.  For reference row0 orientation `17951`, deleting `(0,1)`:

```
minor = -56 = 40 positive terms - 96 negative terms; valid forest selections = 136.
```

For the first pure-AP counterexample orientation `1`, examples of zero minors are not caused by
absence of forests but by exact sign balance:

```
delete (0,1): minor 0 = 12 positive - 12 negative, 24 valid
delete (0,2): minor 0 = 24 positive - 24 negative, 48 valid
delete (1,2): minor 0 = 12 positive - 12 negative, 24 valid
```

This gives a sharper obstruction invariant than “minor vanishes”: the exceptional/symmetric rows
appear to have a sign-reversing cancellation structure in their two-forest enumerator.  Since the
counterexamples have unusually large automorphism groups (12/12/24 versus mostly 1 in ordinary
rows), a natural proof target is now:

> find an automorphism-induced sign-reversing involution on valid one-edge-per-block forests for
> some deleted pair, forcing the corresponding minor to vanish for every orientation.

If such an involution can be classified, it would explain both the sign-tetrahedron algebra and the
rare exceptional family.  Conversely, in generic rows the signed forest counts have an imbalance,
so the minors are nonzero and the nullspace is MDS/injective.

Audit implementation: `independent_audits/audit_wedge_forest.py`.

## Exact Lean leaf-peeling interfaces (2026-12-11 latest)

The labeling/orientation layer of leaf extension now has kernel-proved components in
`lean_interfaces/LowcliqueCyclicRoundRobinGlue.lean`:

- `zmod13_two_mul_seven`: in `ZMod 13`, multiplication by `7` is division by `2`;
- `leafTargetDisjunction`: the three possible leaf labels are
  `7*(xa+xb)`, `2*xa-xb`, and `2*xb-xa`;
- `injective_update_leaf`: updating the leaf to a label unused by all non-leaf vertices preserves
  injectivity (axioms only `[propext]`);
- `leaf_extension_ap`: if the unused label is one of those three targets, the leaf triple becomes
  an AP in one of its three midpoint orientations;
- `leaf_protected_color_not_reduced_safe`: in the reduced family with the leaf absent, the color
  `x v + x a` cannot be safe at `a`, because its partner would be the missing leaf;
- `leaf_safe_color_one_of_three`: if every block through `v` is the same leaf triple `{v,a,b}`,
  every color safe at `v` is one of only `2*xv`, `xv+xa`, `xv+xb`.

Thus leaf list-coloring extension is reduced to a precise three-color local obstruction problem.
Two of those colors are automatically protected on one side of the leaf by the missing-leaf lemma.
The file compiles `rc0`; all new leaf theorems have only the standard three axioms or fewer.

Important missing piece: `leaf_extension_ap` does **not** show that the smaller witness can always
be chosen so that its unique unused label lies in the three-element target set.  That choice/rigidity
problem is the real induction obstruction.

A quick peeling audit of the first100 reference rows also warns against overclaiming: simultaneous
leaf stripping usually removes only 1–5 triples and leaves a residual core of about 4–10 triples;
no row fully peels.  Thus leaf-peeling is an outer-layer reduction, not a complete hypertree proof.
Its value is that it isolates the smaller no-leaf core and gives exact local extension conditions.

## Completion-level automorphism separation (2026-12-11 latest)

For the common ten-block prefix shared by the first two pure-AP counterexamples, all 62 linearly
compatible single-triple completions were classified by automorphism count.  The distribution is:

```
all completions:   aut1×24, aut2×24, aut4×6, aut8×3, aut12×4, aut24×1
hard AP-infeasible: exactly the four aut12 completions
```

The unique aut24 completion is `(0,5,8)`, but it has chromatic number 6, so it lies outside the
exactly-five-chromatic terminal class.  The three aut8 completions are feasible and their
automorphism groups are elementary abelian `(C2)^3` (element orders only 1/2).  The four hard
completions split into two group types:

- `(1,9,12)`, `(2,6,10)`: abelian order12 with element-order distribution `{1:1,2:3,3:2,6:6}`,
  hence `C6×C2`;
- `(3,5,11)`, `(4,5,7)`: nonabelian order12 with distribution `{1:1,2:7,3:2,6:2}`, the dihedral
  distribution.

Thus within this prefix family, AP-infeasibility correlates exactly with order-12 automorphism
groups containing 3-torsion/6-torsion, not merely with “large automorphism count”.  This is a much
sharper classification clue than the initial “high symmetry” observation.  It also cautions that a
simple affine-rigidity argument cannot be universal: feasible aut8 `(C2)^3` rows already cannot act
faithfully through a unique affine AP witness, so their witnesses must use lower-rank/higher-nullity
freedom or multiple independent solution families.

Raw enumeration: `independent_audits/prefix_completion_automorphisms.txt`.

## Orientation fixed-point structure of automorphisms

A further computation counted how many midpoint-orientation patterns are fixed by each automorphism.
The sharp distinction is:

- in the two abelian hard completions `(1,9,12)` and `(2,6,10)`, every order-3 and order-6
  automorphism has **zero fixed orientations**;
- in the two nonabelian hard completions `(3,5,11)` and `(4,5,7)`, order-3 elements fix 2187
  orientations and order-6 elements fix 81;
- the feasible aut8 completion `(1,8,10)` has only involutions, with fixed counts up to 19683.

This suggests a two-branch classification rather than a single symmetry argument:

1. abelian hard rows: 3/6-torsion acts without fixed orientations, so orientation patterns occur in
   larger forced orbits;
2. nonabelian hard rows: invariant orientations exist and may be exactly the branch captured by the
   sign-tetrahedron/forest-cancellation obstruction.

A simple affine-rigidity argument is still insufficient by itself: an automorphism usually maps one
orientation pattern to a different one, and feasible high-symmetry rows often use rank9/10 witnesses
rather than rigid rank11 affine families.  Independently scanned symmetric reference rows confirm
this: row24 (aut24) has rank9 witnesses, row26 (aut8) rank10, rows65/92 rank9, and all are pure-AP
feasible and list-colorable.

Raw fixed-count summary: `independent_audits/orientation_fixed_counts.txt`; symmetric scan output:
`independent_audits/ap_symmrankout`.

## Concrete row0 leaf-color example

For reference row0 and valid orientation code `17951`, the independent leaf analysis gives:

- leaf vertex `12`, unique leaf block `[0,10,12]`;
- labels `V=label(12)=1`, `A=label(0)=11`, `B=label(10)=4`;
- the three leaf-critical colors are `2V=2`, `V+A=12`, `V+B=5`;
- the leaf block's generalized safe list is exactly `{2,5}`;
- the independently found proper safe-list coloring assigns color `2`, but protected color `5` is
  also safe and unused by all neighboring blocks.

Thus the canonical AP color need not be the color used in the terminal coloring; the backup
leaf-protected color can matter.  In this example the actual unused label satisfies the first leaf
target branch (`V=7(A+B)`), so the leaf is the AP midpoint, yet the coloring layer still has an
alternative protected safe color.  This supports treating labeling extension and list-coloring
extension as separate but interacting steps.

Audit script: `independent_audits/analyze_leaf_row0.py`.

## Exact min-cross optimization for all three counterexamples (2026-12-11 latest)

An independent CP-SAT optimization model (all-different labels; each block chooses exactly one loop
or shielded-cross anchor equation; minimize number of cross blocks) now proves for **all three**
pure-AP counterexamples:

```
counterexample 1: OPTIMAL objective 1
counterexample 2: OPTIMAL objective 1
counterexample 3: OPTIMAL objective 1
```

Thus “loop-AP plus at most one cross-shield anchor” is exact at the labeling/linear-system layer for
all currently known exceptions, not only the first two.  Witnesses were independently decoded and
audited: in each row exactly one block lacks a loop-AP anchor, and that block has valid shielded
cross anchors.  The third row's witness uses a cross in block `[2,3,7]` and has mixed-equation
rank10.

Crucial caveat: the CP-SAT model proves labeling/anchor existence only; it does not optimize or
enforce safe-list coloring.  For the particular first-returned witnesses:

```
counterexample 1: generalized safe lists colorable
counterexample 2: generalized safe lists NOT colorable
counterexample 3: generalized safe lists colorable
```

The counterexample-2 negative is not a row-level obstruction: earlier strict hybrid scans already
found a different proper one-cross witness for that row.  It does show that “min-cross=1” alone is
not a terminal proof and witness selection must include list-colorability.

The counterexample-3 witness is an especially clear demonstration of why generalized safe-list
coloring is essential.  Its first canonical anchor colors are

```
[8,4,1,12,12,12,7,1,4,6,8]
```

with four intersecting canonical-color conflicts, yet its generalized safe lists are still properly
colorable with assignment

```
[4,12,8,1,7,12,7,1,4,0,8].
```

Therefore the correct theorem is not “canonical anchor colors are proper”; it is “the induced safe
lists are list-colorable”.  This matches the already proved Lean terminal glue.

Artifacts:
`independent_audits/cpsat_mincross_ex.py`,
`independent_audits/mincross_ex{0,1,2}_out`,
`independent_audits/mincross_witness_audit.txt`,
`independent_audits/mincross_safelist_audit.txt`.

## Matrix-minor leaf completion criterion

The minor/MDS reformulation gives a much sharper leaf-peeling step than the naive “missing label in
three targets” argument.  Let `v` be the leaf vertex and let its unique triple have other vertices
`a,b`.  After fixing orientations for the reduced system, write the reduced matrix as `M` (10 rows,
12 columns).  If a full uniform/oriented witness exists, every 10×10 minor of `M` is nonzero:
minors of the full matrix that include leaf column `v` expand along that column exactly to these
reduced minors.

The only genuinely new constraints are the 12 full minors that exclude `v` (equivalently, delete
one of the other 12 vertices).  If the deleted vertex is `a` or `b`, the leaf row has only one
nonzero entry inside the minor, so nonzero reduction minors suffice.  For each of the remaining 10
deleted vertices `t`, the new determinant is a linear form in the two non-leaf coefficients of the
leaf triple row.  The three midpoint orientations give exactly three coefficient vectors

```
v midpoint:  (1,1)      row restricted to a,b is e_a+e_b
a midpoint:  (-2,1)     row restricted is -2e_a+e_b
b midpoint:  (1,-2)     row restricted is e_a-2e_b.
```

Thus leaf matrix completion is the following finite problem: choose one of these three vectors so
that the 10 resulting linear forms are all nonzero.  Failure means the corresponding 10 projective
lines cover all three coefficient vectors.  This is a precise matrix completion/line-cover
obstruction, much more structured than a generic satisfiability problem.

Reference row0 gives a clean example.  After removing leaf vertex12 from orientation17951, all 66
reduced 10×10 minors are nonzero.  The three possible leaf orientations have the following numbers
of zero critical minors:

```
leaf midpoint v: 0 zero minors  (the successful orientation)
midpoint a=0:    1 zero minor
midpoint b=10:   1 zero minor
```

So even when endpoint orientations fail, the failure is extremely sparse.  A structural leaf theorem
can now aim at showing that exact-five linear triple systems cannot realize the finite line-cover
pattern needed to make all three orientations fail.

Audit scripts: `independent_audits/test_leaf_ratio.py` (and `analyze_leaf_row0.py` for coloring).

## Complete terminal certificates for the three exceptional rows

`independent_audits/ap_exception_terminal_certificates.json` now contains complete independently
audited terminal witnesses for all three known pure-AP counterexamples.  Each certificate includes:

- the row masks;
- a permutation labeling of the 13 vertices;
- explicit loop/cross anchors (exactly one cross block in each row);
- assigned round-robin colors for all 11 large blocks.

The independent audit verifies, with zero errors for all three rows:

1. labels are permutations;
2. every loop/cross equation holds mod13;
3. every cross partner is genuinely shielded/covered with the apex;
4. every assigned large-block color is generalized cross-covered safe;
5. intersecting large blocks have distinct colors;
6. all 45 residual pairs use labeled pair-sum colors;
7. no large-block color conflicts with an intersecting residual pair;
8. no two intersecting residual pairs conflict.

Thus these rows are already closed at terminal semantics by finite certificates, independently of
the still-unproved general structural theorem.  The first two certificates use canonical anchor
colors directly; the third uses non-canonical safe-list colors, demonstrating why the generalized
list-coloring layer is necessary.

Builder/auditor: `independent_audits/build_exception_certificates.py`.

## Degree-one leaf minor recurrence (matrix-tree route)

The leaf step can now be stated as an exact algebraic recurrence.  Suppose the leaf triple is
`{v,a,b}` and it is oriented with leaf `v` as apex, so its row is

```
R_leaf = e_a + e_b - 2e_v.
```

Let `A` be the full 11×13 wedge matrix and let `M` be the reduced 10-row matrix after deleting this
leaf row.  Write `A[S]` for the square minor on a column set `S`, and write `R={r,s}` for the two
deleted columns.

### Nondeleted-leaf case

If `v ∉ R`, column `v` is present in the minor and has only the single nonzero entry `-2` in the
leaf row.  Laplace expansion therefore gives, up to a sign depending only on row/column ordering,

```
det A[V\R] = ± 2 det M[(V\{v})\R].
```

Consequently every minor with `v` nondeleted is nonzero exactly when the corresponding reduced
10×10 minor is nonzero.  No forest argument is needed here; this is exact linear algebra.

### Deleted-leaf case

If `R={v,q}`, define two bordered reduced minors `B_a(q)` and `B_b(q)`: rows are the ten reduced
wedge rows plus one boundary row `e_a` or `e_b`; columns are `V\{v,q}`.  Since the restricted leaf
row is `e_a+e_b`, multilinearity/Laplace expansion gives, again up to a single global ordering sign,

```
det A[V\{v,q}] = ± (B_a(q) + B_b(q)).
```

For reference row0 orientation17951 this was audited numerically with the exact sign `+` in the
chosen ordering: for every `q≠v`, `full = B_a(q)+B_b(q) mod13`.  Examples include `q=1`:
`full=12=2+10`, and `q=7`: `full=6=12+7`.  Audit:
`independent_audits/audit_leaf_minor_recurrence.py`.

### Forest meaning

By Cauchy–Binet, each wedge row is a sum of two directed edge-incidence rows.  The ordinary
incidence terms are signed two-component forests in which the two deleted vertices lie in different
components.  The bordered minors have the same interpretation except that the component not
containing deleted root `q` is rooted/marked at the boundary vertex `u∈{a,b}`.  Thus the two terms
`B_a(q)` and `B_b(q)` are exactly the two possible leaf-edge choices `v-a` and `v-b`.  This is the
promised leaf-peeling recurrence: nondeleted minors reduce directly, while deleted-leaf minors
reduce to a sum of two rooted-forest enumerators of the peeled hypergraph.

Relevant literature found: Chaiken, “A Combinatorial Proof of the All Minors Matrix Tree Theorem”
(SIAM 1982, DOI `10.1137/0603033`), which enumerates minors by signed forests/linkings, and the
oriented-hypergraph all-minors matrix-tree literature (notably DOI `10.1007/s10801-018-0831-5` and
`10.1016/j.laa.2021.10.023`).  These references support the signed-forest interpretation; the
two displayed recurrences above are independently justified directly by Laplace expansion.

This turns leaf-peeling into a genuine structural induction problem on signed rooted forest
enumerators.  The remaining hard mathematical content is to control cancellation in
`B_a(q)+B_b(q)` modulo13; exact-five density/linearity must enter there.

## Independent random-label safe-list replication

I independently replicated the main session's surprising random-labeling phenomenon.  No AP/anchor
equations are imposed: a uniform random permutation labeling already induces generalized safe-color
lists, which are then tested for proper list-colorability.

For the first five reference rows, 1000 random labelings each gave:

```
row0: hit318  overall0.318  nonempty-lists521  hit|nonempty0.610
row1: hit390  overall0.390  nonempty-lists613  hit|nonempty0.636
row2: hit370  overall0.370  nonempty-lists603  hit|nonempty0.614
row3: hit411  overall0.411  nonempty-lists634  hit|nonempty0.648
row4: hit338  overall0.338  nonempty-lists525  hit|nonempty0.644
```

Thus conditional list-coloring success once every list is nonempty is remarkably stable around
`0.61–0.65`, at least on these leafy rows.  This is exactly the kind of regularity that may support
conditional-expectation or probabilistic arguments.

Initial-leaf vertices have a large effect.  Small 300-trial comparisons:

```
leaves2 row1:   overall0.380  conditional0.630
leaves2 row3:   overall0.437  conditional0.662
leaves2 row5:   overall0.387  conditional0.678
leaves0 row92:  overall0.170  conditional0.486
leaves0 row191: overall0.147  conditional0.367
leaves0 row214: overall0.130  conditional0.364
```

So leaf presence increases both the probability that all lists are nonempty and the conditional
colorability probability.  Even no-leaf rows still have substantial random-label success
(`13–17%` overall in this small sample), so the phenomenon is not limited to leaf rows.

This strengthens the probability-method target, but also refines it: separate mechanisms seem to
control (i) empty-list avoidance and (ii) conditional list-colorability.  Leaf-peeling may explain
both.  Audit/replication script: `independent_audits/test_random_label_listcolor.py`.

## Complete random-label terminal certificates for all depth11/support13 rows

A deterministic-seeded randomized search found a generalized safe-list terminal certificate for
**all 915,889/915,889** depth11/support13 rows.  No AP, loop, or cross-anchor equations are used:
uniform random injective vertex labelings already induce safe-color lists, and a small backtracking
list-coloring search succeeds quickly.

Runtime/data facts:

```
rows 915889 hit 915889 miss 0
average labeling tries about 4.32/row
search time about 12.3 seconds single-threaded
certificate size 12 bytes/row, total 10,990,668 bytes
```

Certificate format: rows are in exactly the same order as the input support13-filtered
`biglines_K5_d11.txt`; each 12-byte record packs 24 nibbles, first 13 vertex labels then 11 large-block
colors.  Generator: `independent_audits/gen_random_label_certs.cpp`.

A separate auditor independently checked every record:

```
rows 915889 bad 0 time 1.12 seconds errors:none
```

It verifies that labels are permutations, every assigned block color is generalized-safe at every
vertex of its block, intersecting large blocks receive distinct colors, and the fixed complement of
internal large-block pairs has the expected 45 residual pair edges.  Auditor:
`independent_audits/audit_random_label_certs.cpp`.

Important semantic correction from an earlier audit draft: safe-list coloring does **not** make the
large blocks themselves cover additional pairs.  In the proved Lean terminal bridge, residual pair
edges are already present in `P` and have canonical labeled round-robin colors `x u+x v`; generalized
safety is exactly what prevents conflict between a large-block color and incident residual pair-edge
colors.  Therefore a coverage-count test for pairs generated by large blocks is not the right audit.
Once corrected to the actual theorem semantics, the full certificate audit passes with zero errors.

Package: `independent_audits/random_label_terminal_certs_20261211.tar.xz`, sha256
`718dc6b8521b3324afb74db5b42f8e018c2759360a069d3103084306777043f6`.

This does not prove the structural theorem, but it is a complete finite terminal-certificate layer for
the depth11/support13 case.  It may substantially reduce the need for millions of AP/cross terminal
certificates: only enumeration completeness/transport still has to connect rows to this exact row order.

## Transported terminal certificates in exact aligned-closure row order

The filtered random-label certificates have now been transported from the reference
`biglines_K5_d11.txt` support13 filtered order into the exact row order of
`aligned_closure_d11.rows.bin`.

Method:

1. canonicalize every filtered biglines triple row with the independent WL+tie refinement canonicalizer;
2. canonicalize every support13 row of `exact5_closure_d11.rows.bin` with the same canonicalizer;
3. match canonical keys — exactly `915889/915889` keys hit, no duplicate collision;
4. use the canonicalizing permutations to construct an explicit biglines→closure vertex isomorphism;
5. compose it with the released canonical→aligned 16-byte witness for the same closure row;
6. permute the 13 vertex labels and 11 block colors accordingly.

Outputs:

```
transport hit 915889 miss 0 transbad 0
aligned dense rows 1127335: support13 certificates 915889, nonsupport rows zero-filled 211446
independent aligned semantic audit: bad 0, errors none, runtime 0.53s
```

Files in `independent_audits/aligned_terminal_certificates_20261211.tar.xz` sha256
`b7727ec0e6ffbdbfcd7dd6af98bf157141d41b346f3c9912c5102077e05d9790`:

- `random_label_terminal_certs_aligned_dense.bin`: 12 bytes per depth11 closure row, in exact
  `aligned_closure_d11.rows.bin` order; zero record for nonsupport13 rows;
- `d11s13_certrow_to_closure.bin`: uint32le per original filtered support13 reference row giving
  the matched exact closure row index;
- generator/auditor source and audit log.

Thus the terminal certificates are now directly compatible with the aligned parent-prefix
construction backbone.  This is still a finite certificate layer, not a structural proof, but it
removes the row-order/isomorphism transport gap for depth11/support13.

## Anchored weight certificates for all residual≤8 leaf-core types

Using an independently written CP-SAT model for the anchored loop/cross semantics, all
**122/122** canonical residual types of size at most8 have explicit anchored weight certificates.
Every certificate independently audits clean for injective weights, homogeneous loop/cross equations,
shield coverage, canonical endpoint-sum colors, and properness on intersecting residual blocks.

```
types by residual size: m4=1, m5=1, m6=2, m7=13, m8=105
status: 122/122 OPTIMAL
cross-count distribution: 0:1, 3:6, 4:10, 5:30, 6:44, 7:18, 8:13
audit errors: 0
runtime: 5.3 seconds total
```

The unique residual4/Pasch type42 has a pure loop/AP (`0-cross`) solution, supporting the dual-K4
structural observation.  Package:
`independent_audits/residual_le8_anchor_weight_certs_20261211.tar.xz`, sha256
`9804ec03235358b33bca0356144d809c7b7c34c290443cf9829d49827e5a43c3`.

This is finite type-level evidence, not yet a leaf-extension proof.  It is precisely the finite-core
input needed by the proposed “residual nullity2 + reverse peel fills weight holes” induction route.

## Hierarchy-aware anchored witnesses respect reverse leaf peeling

A direct criticism of ordinary anchored CP witnesses is that cross-shields often depend on leaf
blocks that are only inserted later.  I therefore added explicit hierarchy constraints: for a cross
anchor of block `B`, at least one shield block `D` covering `(apex,shield)` must already be present
when `B` is reinserted in reverse leaf-peeling order.  Core blocks have insertion time0; peeled
blocks are inserted in reverse deletion order.

Independent results:

```
random100: 100/100 OPTIMAL, explicit certificates audit 0 errors
random500 feasibility scan: 500/500 OPTIMAL, no failures
average about0.06s/row in the first100 scan
```

The audit checks injectivity, exact modular loop/cross equations, shield coverage, canonical
endpoint-sum colors, intersection properness, and the insertion-time hierarchy.  Package:
`independent_audits/hierarchical_anchor_certs_random100_20261211.tar.xz`, sha256
`62ac55266957b039f08cef468164ce17fadb12162bccc636a74c83d6502fc825`; solver:
`independent_audits/cpsat_hierarchical_anchor_test.py`.

This removes the immediate objection that direct CP witnesses cannot respect leaf order.  It does
**not** yet prove the leaf-extension theorem: a global hierarchical witness restricts to a valid
chain, but an inductive proof still needs a local/affine-hole extension theorem showing that such a
chain can be constructed without knowing future blocks.  In particular future properness constraints
are exactly the remaining nonlocal content.

## Literature bridge: strong coloring, EFL, and orientation/Nullstellensatz methods

The dual terminal object can be viewed as a strong vertex coloring problem: dual vertices are the
primal blocks, dual hyperedges are the primal support vertices, and intersecting primal blocks must
receive distinct colors.  In isolation this is ordinary coloring of the clique/2-section graph, but
round-robin adds rigid additive constraints: pair-block colors are sums of incident hyperedge labels,
while large-block colors must be safe and are preferably witnessed by loop/cross anchors.

A useful literature anchor is Janzer–Nagy, *Coloring linear hypergraphs: the Erdős–Faber–Lovász
conjecture and the Combinatorial Nullstellensatz*.  That paper encodes strong coloring of linear
hypergraphs by Vandermonde-type polynomials and relates nonzero coefficients to signed bounded-degree
orientations of auxiliary graphs.  The numerical EFL bound itself is not sufficient here — our colors
have cyclic additive structure and degree3–5 anchor constraints — but the proof technology is closely
aligned with the current matrix-minor/forest approach:

1. injectivity of the 13 hyperedge labels is a Vandermonde nonvanishing condition;
2. properness of intersecting large blocks adds further linear difference factors;
3. loop/cross anchor equations restrict labels to an affine-linear solution space;
4. Cauchy–Binet minors expand as signed forest/orientation sums;
5. degree-one leaf peeling should triangularize or factor most of these signed sums.

This suggests a precise structural programme: encode anchored round-robin colorability as nonvanishing
of a product of linear forms restricted to the anchored solution space, then use leaf peeling to reduce
the relevant coefficient/orientation sum to the small residual core.  The key difference from classical
EFL is that anchor orientations themselves are part of the choice; a proof may choose them to make the
signed forest sum nonzero, rather than orientations being fixed in advance.

## Status caveat on online reverse-extension experiments

A small experiment stripped hierarchical witnesses to their residual-core restriction and then greedily
reinserted leaf blocks using only already-present shields.  The first50 sample rows all extended with
very little backtracking, and extracted witnesses semantically audited clean.  This is useful evidence
that one-new-vertex hole constraints are usually easy **after a compatible core/orientation has been
chosen**, but it is circular as an existence proof: the initial core restriction was taken from a global
hierarchical witness and may already encode future-compatible orientation choices.  It should not be
cited as a leaf-extension theorem.

## Independent full residual11 hierarchical anchored scan

All **28,955/28,955** initial-nodeg1/residual11 depth11/support13 rows were independently solved by the
hierarchical anchored loop/cross CP model (`OPTIMAL` every row).  Since residual11 rows have no leaf
peeling at all, insertion-time constraints are vacuous; this is the full anchored problem on the hardest
triple-only cores.  No infeasible/unknown row occurred.  Total wall time about1101s using8 workers.
The scan pickled row/status/time records but not witness certificates, so it is independent feasibility
evidence rather than a certificate package.

Package `independent_audits/residual11_hier_scan_independent_20261211.tar.xz`, sha256
`f5bd24af7672c6eefde1300153ad94e3a65229c7587c3cd77803776fc4f70e6e`.

## Sharp one-new-triple extension algebra

For the dominant generalized-residual0 pattern, after a two-triple seed every reverse addition of a triple
introduces exactly one new vertex `v` and two old vertices `a,b`.  Because both old vertices are already
active, each belongs to at least one earlier block.  For fixed weights `A=w_a`, `B=w_b`, the possible
anchor types collapse to a small finite family:

1. center loop/AP: `v` is the midpoint,
   `w_v=(A+B)/2`, block color `A+B=2w_v`;
2. endpoint loop at `a`:
   `w_v=2A-B`, block color `2A`;
3. endpoint loop at `b`:
   `w_v=2B-A`, block color `2B`;
4. endpoint cross at `a` with a backward shield `s` co-covered with `a`:
   `w_v=A+w_s-B`, block color `A+w_s`;
5. endpoint cross at `b` with a backward shield `t` co-covered with `b`:
   `w_v=B+w_t-A`, block color `B+w_t`.

A cross whose apex is `v` cannot be backward-temporal, because no earlier block contains the new vertex.
Thus these are genuinely all local possibilities.  A one-new extension step succeeds iff at least one of
these finitely many candidates has (i) its induced `w_v` outside the currently used weights and (ii) its
induced color outside the colors of already-present blocks intersecting the new triple.

This gives a precise finite obstruction calculus.  Failure means that every candidate is killed either by
a used-weight equality or by a forbidden-color equality.  Since both sides are linear forms over `Z13`,
all obstruction equations are simple additive identities among old vertex weights.  The remaining theorem
is to prove that, for a linear exact-five leaf-addition chain and a proper anchored coloring of the
present prefix, these additive equalities cannot simultaneously eliminate all candidates.  Existing
properness/injectivity constraints must be essential here: arbitrary finite configurations can certainly
be obstructed.

### Seed specialization observed in residual0 certificates

In 200 independently audited residual0 temporal witnesses, the first seed triple was always pure loop/AP
(it has no earlier shield infrastructure).  The second seed triple was either loop/AP or a rigid chain
cross whose apex is the shared seed vertex and whose shield is a nonshared vertex of the first triple.
When both seed triples are loop/AP, the shared vertex cannot be the apex in both, since both colors would
be `2w_shared`; observed role distributions were endpoint/endpoint 72, apex/endpoint35, endpoint/apex33,
apex/apex0.  Later one-new triple orientations in that sample were endpointCross808, endpointLoop330,
centerAPloop205.

These observations reduce the structural problem to a very concrete induction: construct the finite
two-triple seed chain, then extend one vertex at a time using the five-family candidate algebra above.

## Compatible-pair endpoint: exact completion formulation and scan caveat

The exact Lean endpoint in `CompatiblePairColoringEndpoint.lean` is weaker than cyclic round-robin but
stronger than the older residual pair-list endpoint.  It requires:

1. `pc` proper-colors **all 78 unordered vertex pairs** with13 colors;
2. large blocks receive a proper color `cl`;
3. if `pc{x,y}=cl B` and `x∈B`, then the pair `{x,y}` must be covered inside some large block.

Consequently the all-row `solveFixed` scan that colors only the uncovered residual pair edges does **not**
directly close this endpoint.  It closes the residual pair-list layer and is strong evidence, but the
covered internal edges still require a proper completion.  The full-K13 CP samples are the only direct
endpoint witnesses so far.

### Missing-color / near-matching formulation

Fix a residual uncovered-pair coloring `p` compatible with the large-color unions.  At vertex `x`, let
`miss(x)` be the colors not used by residual edges incident to `x`.  Since every vertex of a proper
13-edge-coloring of `K13` sees12 distinct colors,

```
|miss(x)| = coveredDegree(x)+1.
```

Thus completion is a tight slack-one list-edge-coloring problem on the covered graph `H` (the linear
union of the large-block cliques): a covered edge `uv` may only use a color in `miss(u)∩miss(v)`.

There is an even sharper color-class formulation.  If `r_c` residual edges have color `c`, then in the
final near-one-factorization color `c` must contain exactly `6-r_c` covered edges.  The vertices not
already incident to residual color `c` number `13-2r_c`; the covered color-`c` edges must form a
near-perfect matching covering all but one of them.  Compatibility with large colors is then automatic:
residual color-`c` edges already avoid `U_c`, while all completion edges are covered by construction.

Hence the entire completion gap can be stated without cyclic arithmetic:

> Decompose the edges of the covered graph `H` into color classes `M_c`, where `M_c` is a near-perfect
> matching on the currently color-`c`-missing vertices, respecting the prescribed cardinality
> `|M_c|=6-r_c` and the missing-color lists.

### Evidence about the obstruction

R1's fixed-residual completion tests show that arbitrary greedy residual colorings cannot be expected to
complete: in one sample40/100 completed but60/100 were exactly infeasible.  However, individual large
blocks are almost never the obstruction (199/200 all locally colorable); the difficulty is global coupling
at shared vertices.  Stratified full-K13 CP remains very strong:40 rows each from generalized residual
0,4,5,6,7,8,9,10,11 all solved,360/360.

This rules out two naive routes: patching an arbitrary residual certificate, and starting from a canonical
round-robin template.  The promising theorem is instead a cooperative/joint construction of the residual
coloring and the internal completion, perhaps through local coverage matchings or symmetric-Latin-square
completion.

### Color-class statistics in full-K13 witnesses

In500 explicit full-K13 witnesses, every fixed large color class `U_c` had at most one vertex not
incident to a color-`c` edge (991 zero-hole,1509 one-hole,none worse).  Color classes split between
covered/internal and residual edges as follows across all6500 color/classes:

```
(covered,residual): (0,6):512 (1,5):1396 (2,4):1625 (3,3):1157
                    (4,2):971  (5,1):673  (6,0):166
```

Thus compatibility colors often use several covered edges but rarely become entirely internal.  This is
consistent with the near-matching formulation and suggests that any proof should track exact color-class
sizes, not merely vertex-level lists.

## Exact counting structure for five compatibility colors

Use the fixed-large-5 specialization, with colors `0..4` called special and `5..12` unrestricted.  Every
edge list contains all unrestricted colors, so the compatibility problem is a highly structured list
edge-coloring problem rather than an arbitrary one.  Häggkvist–Janssen proves that the list-chromatic
index of an odd complete graph `K_n` is at most `n`, but that theorem cannot be applied directly here:
residual edges may have only8–12 allowed colors, while the theorem requires13-lists.  The common-colors
structure below is therefore essential.

In any proper13-edge-coloring of `K13`, every vertex is incident to12 distinct colors and misses exactly
one.  If only colors `0..4` have compatibility restrictions, then at every vertex at least4 incident
edges must use special colors.  Let `s_v` be the number of special colors incident at `v`.  Counting the
five near-perfect special color classes gives

```
Σ_v s_v = 5·12 = 60.
```

Since `s_v≥4` and there are13 vertices, necessarily:

- exactly8 vertices have `s_v=5`;
- exactly5 vertices have `s_v=4`;
- those5 vertices are precisely the holes of the five special color classes, one hole per color.

Thus the special-color incidences form a rigid `13×5` zero-one pattern: column sums12, row sums4/5,
with exactly five rows of sum4.  After deleting the five special matchings, the remaining graph has
degree8 on the five special-hole vertices and degree7 on the other eight vertices.  A completion by the
eight unrestricted colors is therefore equivalent to decomposing that remaining graph into eight
near-perfect matchings whose holes are exactly the eight degree7 vertices.

This gives a clean two-stage structural target:

1. construct five edge-disjoint near-perfect matchings for the special colors, each compatible with its
   forbidden union `U_c` and with distinct hole vertices;
2. prove/choose them so the remaining degree `(8,7)` graph factors into the eight unrestricted colors.

Compatibility imposes a sharp local condition on each special matching `M_c`: every non-hole vertex of
`U_c` must be matched by an edge of the coverage graph `H`; edges wholly outside `U_c` are unrestricted.
This is exactly the observed “at most one hole in `U_c`” phenomenon in the full-K13 witnesses.

Although arbitrary completions need not exist, this counting refinement may make a constructive proof
possible: the special matchings are only5 of13 color classes, and the remaining8 colors are completely
unrestricted.  Any fan/Kempe/symmetric-Latin completion argument should use this degree-sequence rigidity
rather than treating all13 colors symmetrically.

## K14 one-factorization reformulation

There is a standard exact reformulation of the proper13-edge-coloring of `K13`: add one infinity vertex
`∞` and join it to the unique hole of every color class.  This gives a one-factorization of `K14`.
Under the fixed-five-special-color split, the preceding counting argument shows that the five special
near-matchings on `K13` must have distinct holes.  Hence each becomes a perfect matching of `K14` after
adding its distinct hole edge to `∞`.

Deleting those five perfect matchings from `K14` leaves an **8-regular graph on14 vertices**.  Completing
the remaining eight unrestricted colors is exactly the problem of one-factorizing that 8-regular graph.
Thus the compatible-pair endpoint has the following purely factorial form:

> choose five edge-disjoint perfect matchings of `K14` (the special colors), subject to the coverage
> compatibility conditions, so that their holes at `∞` are distinct; equivalently, arrange that the
> complementary 8-regular graph is 1-factorable.

A striking experimental fact is that the second condition may not be the real obstruction.  In100 random
tests, five arbitrary edge-disjoint near-perfect matchings of `K13` with distinct holes always left an
8-colorable complement.  In30 random connected 5-regular graphs on14 vertices that were themselves
1-factorizable, their 8-regular complements were also always 1-factorizable.  This suggests the small-order
extension statement

> every five edge-disjoint perfect matchings of `K14` with distinct infinity edges extend to a
> one-factorization of `K14`

may actually hold.  Proving it in general is a finite but apparently nontrivial instance of the
one-factorization/overfull problem; it is not currently a theorem we can cite.  Nevertheless, even if the
general statement fails, the matchings arising from exact-five coverage have much more structure, so this
reduction is sharper than the original slack-one list-coloring formulation.

The overfull route explains why the statement is plausible but not trivial.  The complement is 8-regular
on14 vertices; the deletion of any one vertex leaves exactly48 edges, which is only Δ-full rather than
strictly overfull.  General high-degree/overfull theorems do not cover degree8 on14 vertices, and the
one-factorization conjecture is only known asymptotically/for small orders below14.  Thus this finite
extension statement is either a small independent computational theorem or must use the special geometry
of the five prescribed matchings.

## Matching-first endpoint witnesses independently audited

R1's matching-first pipeline is currently the cleanest certificate-generation route:

1. fix a proper5-coloring of the large blocks;
2. sequentially choose edge-disjoint coverage-graph matchings `M_c` by weighted matching, allowing at
   most one uncovered vertex of `U_c` (the forced color-`c` hole);
3. preassign those edges color `c` and complete all78 `K13` edges properly with compatibility.

Stratified evidence is very strong: greedy simultaneous matching succeeded with deficit≤1 in1800/1800
samples across residual0,4,5,6,7,8,9,10,11 (only five color classes needed deficit1), and completion
succeeded900/900.  I independently audited all900 stratified witnesses plus another100 random witnesses
under the exact Lean endpoint semantics: full `K13` properness, proper large-block colors, and the exact
compatibility condition.  Result: **1000/1000 audit clean** (`audit_matchingfirst_exact_endpoint.py`).

The correct general saturation statement must allow one hole per color.  Strict outside-hole saturation
for every `U_c` is false already for fixed large colorings; e.g. a size9 union whose maximum coverage
matching covers only8 vertices.  This is not a problem: near-one-factorization has exactly one hole per
color anyway.

### Kernel/certificate significance

A complete endpoint witness is small and regular:

- large colors: one 3-bit value per large block (or fewer bits if canonicalized);
- pair colors:78 4-bit values per row, i.e.39 bytes before compression/bitplane packing.

Thus row-level semantic content is simple, even though generation uses CP.  If finite terminal closure is
the goal, this is much more kernel-friendly than cyclic anchor/orientation witnesses.  A kernel checker
need only evaluate boolean edge predicates and finite conjunctions; no modular arithmetic, anchors, or
weight equations are required.  The remaining mathematical/computational issues are compression,
compilation cost, and connecting terminal-row indexing to the forward-scan artifact.

### Remaining theoretical compression

The route isolates two precise lemmas:

**(A) simultaneous almost-saturation.**  For every fixed proper large5-coloring, there exist
edge-disjoint coverage matchings `M_c` covering all but at most one vertex of each union `U_c`.

**(B) matching extension.**  These preassigned low-color matchings extend to a proper13-edge-coloring
of `K13`; equivalently, after adding hole edges to an infinity vertex, five prescribed perfect matchings
extend to a one-factorization of `K14`.

Even if(B) is difficult as a general theorem, the highly structured matchings from(A) may make it easier;
and for the finite prize problem explicit certificate generation may bypass a general proof.

## Internal-factorization hole SDR: exact proof for depth-11 triple rows

The internal-factorization route first needs a system of distinct block-hole vertices.  For an odd
large block (size3 or5) the hole must lie inside the block; for size4 it can lie outside.  The hardest
case is therefore the depth-11 all-triple lane: choose a distinct vertex inside each of the11 triples.

There is a short exact proof under only the linear/support hypotheses.  Suppose a Hall violator `T`
exists: a set of `t` triples whose union `U` has `u<t` vertices.

1. A linear triple system with more blocks than vertices needs at least9 vertices.  Indeed, for `u≤7`
   the pair count gives at most `u` triples; on8 vertices every vertex has degree at most3, so at most
   `8·3/3=8` triples.  Hence `u≥9`.
2. Since there are only11 triples total and `u<t≤11`, the only numerical possibilities are
   `(u,t)=(9,10),(9,11),(10,11)`.
3. The triples outside `T` number `11-t`, hence the full large-block support has size at most
   `u+3(11-t)`.  In all three cases this is at most12, contradicting the support-13 hypothesis.

Therefore no Hall violator exists, and the hole-SDR always exists for depth-11 support13 linear triple
rows.  This does not rely on cyclic labels, anchors, exact cost, or high-pair degree.  I independently
confirmed the computation on the reference population: all **915,889/915,889** depth-11 support13 rows
have such an SDR; the 28,955 residual11 rows are included (`test_hole_sdr_residual11.py`,
`holesdr_res11_out`).

For generalized size3–5 rows the size4/5 cases should be easier rather than harder: size5 blocks have
larger inside neighborhoods and size4 blocks have nine outside-hole candidates.  A complete proof still
needs a finite mixed-size Hall analysis, but the depth11 argument removes the densest and most rigid
case.  Crucially, pairing the non-hole vertices inside each block imposes no additional global constraint:
linearity prevents the same pair from occurring in two blocks, and distinct block colors make shared
vertices harmless.  Thus internal precoloring existence is exactly equivalent to this hole-SDR.

## Strategic pivot: direct split-colored completions cover every exact-five row

R1's independent exact DSATUR/MRV scanner (faithful Theorem8.3 semantics, not a CP black box) has now
scanned the complete exact-five census:

```text
rows 2371480 success 2371480 fail 0
hit 0:2035334  1:278123  2:49666  3:7144  4:1034  5:152  6:23  7:4
wall21.57s user144.35s avgnodes86.4
```

The semantic rule is exactly `color < minpos(A)` or `color >= maxpos(A)` in one-based positions.
The first1000 exported certificates were independently audit-clean.  This evidence is much stronger
than random sampling and covers every depth/support stratum, all r2-only rows, and all seven
internal-factorization hole-SDR failures.

### Internal-factorization boundary

The full hole-SDR scan found exactly7 failures out of2,371,480 rows.  Five are genuine support13
rows: nine triples plus one size4 whose four vertices are untouched by the triples, forcing ten distinct
holes into only nine eligible vertices.  Two are support12 depth11 rows and do not contradict the
support13 depth11 Hall proof.  Thus the distinct-color internal endpoint is **not universal** even for
support13 exact-five rows.  It remains structurally interesting, and direct no-cross CP completed
1000/1000 random rows where holes existed, but it can no longer be the primary terminal closure route.

### Consequence for route selection

Direct split coloring should now be primary:

* it colors the entire completed linear space, so it trivially restricts to the required proper
  large-block coloring;
* it avoids covered-edge completion, missing-hole SDR, internal near-matchings, and compatible
  boundary constraints;
* it does not require an r1 high-pair vertex;
* full witness generation is computationally cheap.

The remaining work is kernelization rather than existence search: choose a compact explicit
permutation+colors certificate format (or a deterministic permutation library whose replay semantics is
simple), implement a fast computation-only checker, prove reflection once, and exploit the155,727
canonical row types to avoid storing/compiling2.37m independent certificates.  Hit-depth alone is not a
good certificate unless the exact row-order/PRNG/permutation-library replay is part of the trusted kernel.

## Endpoint-cyclic split backbone and small-patch reformulation

There is a clean exact reason split colorings are close to round-robin colorings.  Label positions
`1,...,13` and color every unordered pair `A={x,y}` by

```text
base(A) = (minpos(A)+maxpos(A)-1) mod 13.
```

For `x<y`, if `x+y-1<13` then `base=x+y-1≥y`, so the pair is Low; if `x+y-1≥13` then
`base=x+y-14<x`, so the pair is High.  Thus **every pair line automatically satisfies the split
inequality**.  This is just the shifted cyclic 1-factorization of `K13`; in particular it is a proper
coloring of all 78 pair edges.  The same endpoint formula also gives a canonical split-legal color for
any large block, because it depends only on the block's two endpoint positions.

This does **not** make the pure template a universal normal form.  In100 random sample rows×100 random
permutations, the pure endpoint construction still had at least1–4 color conflicts.  Identity-label
samples average about6 conflicts.  The conflicts are small and structured, however:

* minimum CP patch distance from the endpoint template was only2–12 lines in the first30 samples;
* over the nine fixed library labelings,100 samples had best patch distance mean5.42/max9;
* most optimal patches recolor pair lines rather than large blocks;
* large-large endpoint conflicts average about one per row and are absent in20.5% of the sample.

The first inspected row had patch lines `[31,36,39,41,48]`, exactly the conflicting pair lines.  Hence
a sharper structural target is:

> prove that endpoint-template conflicts in exact-five/dense cost≤23 rows can always be eliminated by
> a small fan/Kempe recoloring patch, mostly on pair lines, possibly after choosing one of a few fixed
> vertex labelings.

Even before a proof, this gives a much smaller certificate format candidate: `hit index` plus a list of
`(lineIndex,newColor)` overrides.  Five to nine patched lines need roughly7–12 bytes/row rather than35,
before entropy/framing optimizations.  Kernel checking remains simple: compute the endpoint base color
arithmetically, apply explicit overrides, and validate split+properness.  See
`test_endpoint_minpatch.py`, `test_endpoint_patch_library2.py`, and
`analyze_endpoint_patch_structure.py` in this audit directory.

## Exact reflection/slack formulation of endpoint-template conflicts

For the endpoint-cyclic coloring, the conflict structure has an exact geometric description.  Let a
large block have endpoint positions `a=minpos(B)` and `b=maxpos(B)`, hence endpoint color
`c=a+b-1 mod13`.  At a vertex position `x`, the color-`c` partner in the cyclic pair factorization is

```text
r(x) = a+b-x mod13,
```

the circular reflection of `x` about the midpoint of the block endpoints.  A pair/large conflict at `x`
occurs exactly when this reflected partner is neither `x` itself nor covered with `x` inside a large
block.  Thus pair-side repair is a reflection-closure correction problem rather than arbitrary edge
coloring.

Large-large endpoint equality is a relaxed local antimagic labeling problem: intersecting large blocks
must receive distinct endpoint sums `min+max mod13`.  In the first200 sample rows, some member of the
small fixed nine-label library already eliminated all large-large conflicts in173 rows; all27 remaining
hard rows had zero large-large conflicts for many random labelings (27–56 successes out of200).  This
part therefore looks like an easy labeling existence layer, not the core obstruction.

The underlying edge-coloring slack is strong.  Let `r(v)` be the number of large blocks through `v` and
`deg_P(v)` the residual pair degree.  Since every large block through `v` covers at least two pairs at
`v`,

```text
deg_P(v) ≤ 12 - 2r(v).
```

In any proper 13-edge-coloring of the residual pair graph `P`, the number of missing colors at `v` is
therefore at least

```text
13 - deg_P(v) ≥ 1 + 2r(v).
```

Only `r(v)` of those missing slots are forced by incident large-block colors, leaving at least `r(v)+1`
additional slack colors at every vertex.  This is a substantial local fan/Vizing margin.  The difficult
part is not raw color count but simultaneous properness, reflection-structure constraints, and split
legality.

Patch color shifts in the full1000-row sample are highly local: cyclic ±1 accounts for55.5% of patched
line colors and ±2 for another26.9%.  This supports the fan/Kempe-chain interpretation: most repairs are
small cyclic rotations around the endpoint template rather than wholesale recoloring.

## Enumeration completeness: positive extension versus negative scan

R1's aligned-parent audit suggests an important semantic simplification.  Canonical isomorphism witnesses
need not enter the kernel if the theorem only requires one representative of each isomorphism type; the
aligned rows themselves can be those representatives.  The literal-prefix/max-score parent witness then
serves as a compression of the positive constructive backbone.

The remaining completeness obligation should be stated carefully.  Abstract inverse-extension induction
does **not** require proving that ungenerated rows are negative in the sense of a deterministic scan.
It requires only:

1. every depth-one type is represented;
2. for every represented parent row and every legal added block, some generated child representing the
   resulting extended isomorphism type is present;
3. each represented child has a verified parent link and max-score deleted block.

Then any abstract row is reached by deleting a maximum-score block (finite maximum), applying the
inductive hypothesis to the parent, transporting the deleted block through the parent isomorphism, and
using positive-extension coverage.  Thus the kernel target can be a positive extension-coverage stream,
not a negative no-hit scan over all unselected rows.  This distinction may substantially reduce the
certificate burden, although the extension stream itself still needs compression/orbit analysis.
