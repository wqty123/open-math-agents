# Highpair leaf/hub architecture audit (2026-12-11)

## Exact model

The strongest current compatible-coloring model is a leaf/hub exact cover:

- every rep1/A vertex has degree exactly3;
- every rep2/B vertex has degree exactly1;
- every low vertex has degree at most1;
- every selected pair edge receives at most one of five colors;
- colors are proper at every endpoint and are excluded by either endpoint's incident large blocks.

AA edges may exist, but all non-A vertices have capacity one.  Thus every component is either:

- part of a small AA-coupled hub core;
- an A-centered star whose leaves are non-A vertices;
- an isolated edge between two non-A vertices.

Independent audit confirms the compatibility experiment: under the lexicographic large coloring, the first300 mixed depth11 highpair rows all have such a compatible leaf/hub solution.  The uncolored version exists in the first500 rows.  Rows986/992, which were width-one bottlenecks for the older high-core-only width>=2 shape, are feasible in this model.  The h7 AAA missing-triangle example

```
ms=[7,25,224,290,74,545,146,321,7168,784,52]
```

is also feasible.  In one valid solution its three A vertices use all four high B vertices as leaves and fill the remaining five leaf ports with low vertices; every low vertex is a leaf.

## Counting constraints

Let `q` be the number of rep1/A vertices and `e` the number of selected AA edges.  Since every non-A vertex has capacity one,

```
3q - 2e <= 13 - q,
```

so

```
e >= ceil((4q-13)/2).
```

In particular:

- q<=3 permits e=0;
- q=4 requires at least2 AA edges;
- q=5 requires at least4 AA edges.

Thus a completely AA-free independent-star model cannot cover q4/q5.  For q3 with e=0 there are exactly `13-4q=1` unused non-A vertices after filling A leaf ports, so no nonA-nonA edge can fit.  Consequently every B must be covered as an A leaf.  The same tight all-B-as-leaves phenomenon occurs for the minimal AA-count constructions at q4/e=2 and q5/e=4.  Extra AA edges are not merely coloring complications: they free non-A capacity that can be used to match difficult B vertices outside the stars.

## q3 geometric complement case

The pure degree-only version of q3 bipartite leaf allocation is false: if all three A vertices miss the same mandatory B, that B cannot be used as a leaf.  Triple geometry supplies the rescue.  If a rep2/B vertex misses all three rep1/A vertices, its two triples must cover all three A vertices, so two of the A vertices share one triple and are missing each other.  The third A vertex, being rep1, cannot share another triple with either of those two; hence it is pair-adjacent to both.  Therefore a bad B forces usable AA edges.  Selecting one AA edge lowers the leaf-port count from9 to7 and frees three non-A vertices, enough to cover the bad B by a nonA-nonA matching edge.

Hence the correct q3 theorem is hybrid, not no-AA-only:

- if every B has an adjacent A, try the tight bipartite leaf allocation;
- if a bad B exists, use an AA edge guaranteed by the same obstruction and match the bad B in the freed non-A layer.

## Coloring reduction

The coloring problem is greatly simplified by the leaf/cap-one shape:

- isolated nonA-nonA edges are independent and only need one available color;
- leaf edges conflict only at their A hub;
- without AA edges, different hubs decouple completely and each hub needs only a three-edge list-SDR;
- AA edges reintroduce a small amount of coupling, but q<=5 keeps this core finite.

This is more faithful to the problem than direct Borodin–Erdos–Rubin–Taylor degree-choosability.  In arbitrary exact-degree solutions, width-deficient edges are systematic rather than accidental: different-color AA edges can have width3 versus line-graph degree4, and width2 A-B edges have line-graph degree3 when the B endpoint has degree2.  The leaf/hub shape removes most of those line-graph degree problems instead of trying to color a general subcubic graph.

## Large-coloring caveat

All fixed-lexicographic-coloring obstructions must be treated carefully.  Rows986/992 and the h6 row214 obstruction are rescued by other proper large five-colorings.  The endpoint allows an existential proper large coloring, so large-coloring choice is a genuine degree of freedom.  In first100 h>=7 rows, even one randomly generated proper large coloring sufficed for the older strict width>=2 shape in every case.  This does not prove the endpoint, but it indicates that fixed-lex failures should not be promoted to intrinsic counterexamples.

## Remaining proof problems

1. Prove the uncolored hybrid leaf/hub support theorem from the missing-degree/triple geometry, with q=0..5 finite cases.
2. Prove that the large coloring and leaf choices can be made simultaneously so every hub has a three-color SDR.
3. Classify the tight cases where every B must be an A leaf.
4. Treat q4/q5 separately because AA edges are forced by counting.

## q3 allocation proof and q4/q5 missing-quota tradeoff

R1's q3 tight-allocation proof is archived beside this file as `q3_tight_allocation_proof.md`.  Audit verdict: the no-bad-B Hall argument is essentially correct.  Minor additions needed are the trivial dummy-only case/nonemptiness of low vertices, explicit use of pure triple size three, and uniqueness of a bad B in the complementary case.

The bad-B reduction is also structurally sound.  If a B vertex misses all three A vertices, the relevant triples are forced to be `{A1,A2,beta}` and `{beta,A3,x}`; after deleting beta from the non-A universe it misses only `x`.  Choosing one of the forced AA edges lowers the number of leaf ports from9 to7, leaves two low vertices unused, and at least one of them is adjacent to beta.

For q4/q5 the key exact identity is

```
miss_U(a)=2-miss_A(a)
```

because every rep1/A vertex has pair degree10 and therefore exactly two missing neighbors among the other twelve vertices.  Thus internal A-density and external leaf availability exactly compensate.  In q5, five-vertex graphs of minimum degree2 fall into eleven isomorphism classes; all but three have a Hamilton cycle.  A Hamilton cycle gives five AA edges and reduces total leaf demand to five.  The three exceptional classes are close to `K2,3` or a butterfly and therefore have dense A-U adjacency instead.  In q4, a bad B missing all four A vertices forces the A-induced graph to be a four-cycle, again supplying more AA edges rather than causing an obstruction.  This makes a finite q=0..5 proof of the uncolored leaf/hub theorem plausible without invoking a general factor theorem.

## Dead-low correction and targeted stress tests

Rep5 low vertices are completely unusable in the colored problem: all five colors are forbidden at that endpoint, so every incident pair edge is dead.  They still count in the uncolored leaf-capacity calculation, which makes uncolored tight allocation potentially misleading.  If `r5` is the number of rep5 low vertices, the colored leaf-capacity inequality becomes

```
3q - 2e(AA) <= 13 - q - r5,
```

hence

```
e(AA) >= ceil((4q - 13 + r5)/2).
```

For q3, `r5=2` forces at least one AA edge.  Row85,

```
ms=[7,25,224,770,3073,1064,304,4130,1600,656,545],
```

is the canonical example: uncolored tight allocation exists, but all 64 omit-color rainbow tight matchings fail because a rep5 low vertex consumes the last leaf slot; the actual compatible solution uses the AA edge `(11,12)`.  In a scan of the first150 h>=7/q3 rows, all rows with two rep5 lows failed tight no-AA rainbow allocation; most one-rep5 rows still succeeded, but a visible minority did not, and even rare zero-rep5 rows can have purely chromatic tight obstructions.

Despite these tight-case caveats, the full hybrid leaf/hub compatible model remains experimentally robust under the lexicographic large coloring:

- first1000 mixed depth11 rows: 1000/1000 feasible;
- all 216 q5 rows: feasible;
- first200 q4 rows: feasible;
- first100 h9 rows: feasible;
- all92 h10 rows: feasible.

Thus the correct proof architecture is not a no-AA theorem.  It is a colored hybrid leaf/hub theorem in which AA edges are deliberately used to create slack when dead lows or chromatic obstructions make tight leaf allocation impossible.

## Canonical q3 AA-triangle allocation proof skeleton

For q3 rows whose three A vertices are pairwise pair-adjacent (aa-complete), there is now a concise proof skeleton for the uncolored B-covering layer.

1. Regard every rep2/B vertex as an edge between the two triples containing it.  A set of B vertices pairwise missing in the pair graph corresponds to a pairwise-intersecting family of two-element sets of triple labels.  Such a family is either a star or a triangle.  In the star case all the B vertices lie in one size-three triple; in either case the set has size at most three.
2. Take a maximum matching in the B-induced pair graph.  Its unmatched vertices are pairwise nonadjacent, since any adjacent pair of unmatched vertices could be added to the matching.  Hence at most three B vertices are unmatched.
3. In the aa-complete case every B is adjacent to at least one A.  Otherwise its two triples would have to cover the three distinct A-triples, forcing two A vertices to share a triple.
4. The unmatched set U automatically satisfies Hall's condition for injection into the three A vertices:
   - if two vertices of U had only the same single A neighbor, both would lie in the other two A-triples, giving those distinct triples two common vertices;
   - if three vertices of U had their neighborhood inside only two A vertices, all three would lie in the third A-triple, which has only two non-A positions.
5. Therefore the BB matching plus an injection of the unmatched B vertices as A-leaves covers every mandatory B.  This part is no longer merely experimental.

The remaining uncolored task is to fill the other `3-|U|` leaf slots (one per A after the AA triangle) by distinct adjacent low vertices.  The remaining colored task is the finite five-color compatibility lemma.  Rep5 low vertices cannot be used as colored fillers because all five colors are forbidden at them.

### Low-filler Hall closure

The low-filler step is also closed for q3 aa-complete rows.  Let `b` be the number of mandatory B vertices and `l=10-b` the number of low vertices.  If `f` A-slots remain after injecting the unmatched B set, their low neighborhoods satisfy Hall:

1. One A always has a low neighbor; otherwise all `l>=3` low vertices would miss that A, contradicting its missing quota at most two.
2. Two A vertices have at least two low neighbors in union.  Otherwise at least `l-1>=2` low vertices would miss both A vertices, but the two distinct A-triples intersect in at most one vertex.
3. Three slots remain only when the unmatched B set is empty.  Then `b` is even, so in the possible range this means `(h,b,l)=(7,4,6)` or `(9,6,4)`; in particular `l>=4`.  If the union had size at most two, at least `l-2>=2` low vertices would miss all three A vertices, impossible because three distinct linear triples have common intersection at most one.

Thus the uncolored canonical q3 aa-complete construction is fully reduced to proof:

- choose the AA triangle;
- take a maximum matching in the B-induced pair graph;
- inject the at most three unmatched B vertices as A-leaves;
- fill the remaining leaf slots with distinct adjacent low vertices.

Only the five-color compatibility lemma remains open in this branch.

## Full h/q census and q3 branch architecture

A fast bit-level census of all depth11 mixed highpair rows gives the high end:

| h | q counts |
|---|---|
| 8 | q1 71749, q2 38635, q3 3518, q4 34 |
| 9 | q1 8297, q2 1224 |
| 10 | q1 92 |

Thus there are no q3 rows with h9 or h10, and h10 has only q1.  The q3 canonical case split therefore only needs h7/h8:

- aaCount3 (AA triangle): use the triangle core, exactly three B leaves, and internal BB/BL matching for leftover B.  The only remaining geometric/color interface for h7 is the existence of one compatible B-low internal edge; h8 can use BB-only parity/breaking.
- aaCount2 (AA path): experiments indicate a leaf-only tree construction with center leaf-demand1 and endpoint leaf-demand2.  Its key geometric step is a capacitated B-to-A allocation; because the two endpoint A vertices share the same unique triple, any vertex missing one endpoint misses both, and at most one nonA vertex has this type.
- aaCount0 (AAA missing triangle): rare exception, to be handled separately.

This branch architecture is now much narrower than a general subcubic list-edge-coloring problem.

### aaCount2 leaf-only exception

A full fast scan of the 6177 q3/h7-8 rows with exactly one missing AA pair found exactly one row containing a bad B vertex adjacent in the pair graph to none of the three A vertices:

```text
ms=[7,25,42,84,194,97,140,328,3584,4616,385]
A=[10,11,12], bad B=9
```

Because every rep2/B vertex must have degree exactly one in the leaf/hub model, a leaf-only tree construction is impossible for this row.  The aaCount2 proof therefore needs a very small exceptional branch in which the bad B is covered by a nonA internal edge.  The main no-bad-B case remains much simpler: the two endpoint A vertices share the same unique triple, so at most one nonA vertex misses both endpoints, and capacitated leaf allocation is close to trivial.

### Explicit finite coloring table for triangle plus three leaves

The triangle-with-three-pendant-leaves coloring lemma can be checked with very small explicit tables.  Write a core coloring as `(c12,c13,c23)` and the singleton forbidden colors of the three A vertices as `(f1,f2,f3)`.  It suffices to test leaf lists of size exactly two, since larger leaf lists are easier.  Up to color and vertex permutation there are three equality types for `(f1,f2,f3)`.  In each type at least one listed core coloring avoids every leaf obstruction:

| forbidden-color type | sufficient candidate core colorings |
|---|---|
| `(0,0,0)` | `(1,2,3)`, `(1,3,4)`, `(2,3,1)`, `(3,4,2)` |
| `(0,0,1)` | `(1,2,3)`, `(1,2,4)`, `(1,3,2)`, `(2,3,4)`, `(3,4,2)` |
| `(0,1,2)` | `(2,1,0)`, `(2,3,4)`, `(3,1,4)`, `(3,4,0)` |

Each case has only `6^3=216` minimal leaf-list triples.  The verifier/table generator is archived as `independent_audits/finite_core_table.py`.  This reduces the aaCount3 coloring layer to a small kernelizable finite check.

### Tree-branch coloring caveat

For the aaCount2 AA-path tree, leaf width at least two alone does not imply list-edge-colorability.  A minimal abstract obstruction is:

- all three A singleton forbidden colors are `0`, so both AA core lists are `{1,2,3,4}`;
- the center leaf list is `{3,4}`;
- both leaves at each endpoint have list `{1,2}`.

The endpoint leaves force both core edges into `{3,4}`, while the center leaf consumes one of those colors, leaving only one color for two adjacent core edges.  Thus the tree finite lemma needs an additional leaf-list diversity hypothesis or must use the geometric freedom in leaf allocation to avoid such repeated/complementary lists.

### C4 core finite coloring theorem

Exhaustive verification of all 810000 minimal structured cases shows that a 4-cycle core with one pendant leaf at each vertex is list-edge-colorable whenever:

- each core edge `(i,j)` has list `C5\{f_i,f_j\}` for singleton endpoint forbidden colors `f_i`;
- each pendant leaf list has size two and avoids its endpoint's forbidden color.

Larger leaf lists only make the problem easier.  The verifier is archived as `independent_audits/test_c4_leaf_finite.py`.  Consequently, the coloring layer of h8/q4 canonical C4 constructions is already closed at the finite abstract level.  For h7/q4 the only additional color-sensitive input is diversity of the single low filler.

### BB-only triangle simplification and sparse negative baseline

R1's newer triangle allocation avoids the compatible BL/good-B interface in h7: use two B leaves plus one low filler, with the other two B vertices forming a BB internal edge.  The maximum-matching parity argument is elementary.  Fixed-lex scan: 38561/38735 h7/q3 triangle rows feasible, with only174 exceptions; the first exception was repaired immediately by one random proper recoloring.  Thus the remaining triangle interface is width/diversity of one low filler or a width1 finite coloring lemma, not the good-B edge.

Sparse-side caution: connector-only low-use is insufficient for h≤6/high-q types.  In the reported depth11 sample, `(6,3,3)` and `(6,4,2)` had no connector-only successes, so sparse cases require mixed high-high edges.
