# Leafless reduction, list coloring, and dual classification audit

Date: 2026-12-11
Scope: dense exact-five/bigline route at n=13.  This audit supersedes any reliance on positional mixed-size SMS counts.

## 0. Immediate correction

The fixed positional size-composition SMS encoding is completeness-unsafe for mixed size-4/5 cases.  Consequently:

- all mixed-size leafless counts, including the previously circulated 13/165-style counts, are **not usable**;
- pure-triple leafless rows are unaffected because all big-line sizes are equal;
- any future mixed-size enumeration must use permutation-invariant global size/count or cost constraints.

## 1. Exact leaf-stripping/insertion semantics

Let `B` be the explicit big-line core and let `v` have big-incidence one in a big edge `E∈B`, with `|E|=s`.

Stripping `v` means replacing `E` by `E\{v}` in the big-line core and then taking the ordinary uncovered-pair completion.  This is not merely deleting a vertex:

1. every pair `{v,x}` with `x∈E\{v}` becomes uncovered and therefore appears as a pair line;
2. `v` then has big-incidence zero and is incident with all twelve possible pair lines;
3. hence in any proper 13-coloring of the stripped completion, exactly one color `z` is missing at `v`.

For reverse insertion, coloring the enlarged edge `E` by `z` and removing the pair lines `{v,x}`, `x∈E\{v}`, is locally valid exactly when `z` is missing at **every** vertex of `E`.  Because `z` is already missing at `v`, the only obstruction is a `z`-colored line incident with some endpoint of `E\{v}`.  There is no exception needed for the soon-to-be-removed pair lines: they are incident with `v`, so none of them can already have color `z`.

Thus the required insertion lemma has the following exact form:

> For every coloring of the stripped completion, either the unique missing color at the stripped leaf is missing at all endpoints of the shrunken big edge, or there is a recoloring/fan/Kempe modification producing that situation without losing properness elsewhere.

No general arbitrary-leaf/arbitrary-coloring insertion theorem was found in Hindman, JSW, or Kang–Kelly–Kühn–Methuku–Osthus; however, Hindman does give the special color-zero insertion mechanism documented in Section 2B.

Important bookkeeping under stripping:

- if `|E|=s`, the cost contribution drops by `s-1`;
- for a triple `s=3`, the shrunken edge has size two and leaves the explicit big-line core, so `K` also drops by one;
- support may drop by one when the stripped vertex was the only big-incidence at that vertex, which is exactly the usual leaf case.  If support was twelve it may leave the enumerated support≥12 class, so the induction statement must either allow smaller support or handle this case separately.

## 2. Literature audit

### Hindman

Hindman's completion operation adds all currently uncovered pairs.  His split-coloring theorem extends a completion when the universe is enlarged, and his large-edge machinery handles vertices outside the support of large edges.  This is useful for support-12 one-point extension, but it does **not** prove reinsertion of a vertex into an existing big edge.

### Jackson–Sethuraman–Whitehead

JSW explicitly split a complete linear hypergraph into the large-edge partial hypergraph `S` and the pair graph `G`.  Their useful degree observations are exactly of the same shape as the present leafless arithmetic, but their positive extension theorem is for `Δ(S)≤3` and relies on special matching/Vizing/Fournier arguments.  The observed leafless K9/K10 cores have maximum big-incidence up to five or six, so JSW does not cover the general leafless core.

### Kang et al.

The Annals proof is asymptotic and uses nibble/absorption/regularity plus graph edge-coloring on leftovers.  It does not contain a finite exact leaf-insertion lemma applicable at n=13.

### 2026 AI-assisted small-n preprint

The Hughes preprint is relevant but is explicitly not journal-refereed and cannot be treated as a trusted theorem source.  Its useful structural ideas are greedy/list coloring of uniform linear hypergraphs, critical cores, Fano elimination, and STS(13) coloring.  It does not directly solve the present mixed big-edge/pair-completion problem and gives no leaf-insertion theorem.  It should be mined only for independently re-proved ideas, not cited as a black-box result.

## 2A. Revision: exact triple insertion is easier than first stated

The first version of the insertion analysis understated the available simplifications.
For a triple leaf, stripping turns the big triple into a pair line `A={a,b}` and adds the
two pair lines `va,vb`; reverse insertion merges **three pair lines** `ab,va,vb` into one
triple.  It is not insertion into an already-large edge.  Consequently, if the unique missing
color `z` at the stripped vertex already occurs on a pair line `ab`, insertion of `{v,a,b}`
is immediate.

More importantly, in the twelve-point restriction obtained by deleting the leaf vertex, the
shrunken edge `A` may keep its old color when enlarged.  It is the same line for coloring
purposes, and properness of the restriction already guarantees that no other line of that
color meets `A`.  Therefore the big edge does not need a common endpoint-missing color.  The
remaining problem is only a rainbow/SDR problem for the pair-star, with one universal new
thirteenth color available and with the inherited color of `A` forbidden at the new vertex.
This weakens the Hall requirement by one compared with forcing the enlarged edge to use the
new color.

## 2B. Hindman color-zero insertion route

Hindman's split one-point extension is more relevant than initially assessed.  In his
construction, old color-zero high lines move to the new top color `n`, while every new star
pair `{x,n+1}` receives an old color `x-1<n`.  Hence, if the shrunken edge `A` has color
zero in a split coloring of the residual completion, the Hindman extension colors `A` with
the new top color and colors the star pairs injectively with old colors.  The endpoint star
pairs can then be merged into `A` without any additional fan argument.

The exact boundary is sharp: a positive color `q>0` is shifted to `q-1`, which can collide
with the star permutation.  The clean direct insertion case is therefore precisely color
zero.  The weak leaf-reduction problem can accordingly be reformulated as:

> For every non-leafless dense configuration, there exists a leaf vertex and a split
> twelve-coloring of the corresponding twelve-point restriction in which the shrunken leaf
> edge lies in the color-zero class.

This is weaker than asking every leaf or every restriction coloring to extend.  It is also
closely aligned with the already formalized `HindmanSplitColoring.lean` shifting theorem.
Whether such a color-zero leaf edge always exists remains open; color-zero classes may a
priori consist only of pair lines, and arbitrary color permutation does not preserve
splitness.

## 2C. Recursive-terminal interpretation of support

The support≥12 fixed-13 enumeration is not the right terminal family by itself.  In a
deletion-based peeling recursion, any vertex of big-incidence zero is itself a Hindman
pair-only deletion vertex.  Therefore a terminal leafless core should have support equal to
the whole current vertex set.  Lower-support cores are not a problem to enumerate at n=13:
they belong to the recursive problem at smaller n.

In particular, support-13 pure-triple leafless cores satisfy total incidence at least26, so
K8 pure triples cannot be support-full terminals at n=13.  The observed K8 rows are all
support12 and hence belong to the pair-only extension lane: a twelve-point core plus one
outside pair-only vertex.  This does not make the cubic classification useless—the cubic
classification is exactly a structural description of that twelve-point core—but it changes
its role in the proof architecture.

## 3. Leafless pure-triple list-edge-coloring route

For a pure-triple leafless core, write `r(v)` for big-incidence.  Since every big triple incident with `v` covers two neighbors of `v`, the uncovered pair-graph degree is

```
d_G(v)=12-2r(v).
```

If the big edges are colored injectively, then for an uncovered pair `uv`, the forbidden colors are precisely the big-edge colors incident with `u` or `v`.  Since `uv` is uncovered, those two incidence sets are disjoint, so the available-list size is

```
l(uv)=13-r(u)-r(v).
```

Substitution gives the exact identity

```
l(uv) = 1 + (d_G(u)+d_G(v))/2.
```

This identity is now Lean-formalized in `LeaflessStructuralInterface.lean` as
`triple_leafless_list_card_eq_average_pair_degree_add_one`.

In the minimum leafless case `r(u)=r(v)=2`, this gives lists of size nine and endpoint pair degrees eight.  Thus the problem is close to a `Δ+1` list-edge-coloring threshold, but **the arithmetic is not itself a proof**:

- the ordinary generalized list-edge-coloring conjecture is open;
- Borodin–Kostochka–Woodall-type local bounds require substantially larger lists, roughly max-degree plus half min-degree in the worst case;
- `average endpoint degree + 1` is weaker than those sufficient conditions;
- greedy experiments are not a theorem and can fail without recoloring.

There is nevertheless one useful strengthening available by design rather than by arbitrary recoloring: because `K≤11<13`, one may aim for an injective coloring of the big edges.  This does not mean an arbitrary witness coloring can be assumed injective after the fact, but an existence proof may choose big-edge colors injectively from the outset.

Conclusion: this route is mathematically meaningful but requires using the special triangular structure of the forbidden lists.  It is not solved by generic list-edge-coloring literature.

## 4. Dual classification of pure-triple leafless cores

The dual representation is exact and much more transparent than treating SMS output as a black box.

Let the primal big triples be dual vertices.  For every primal vertex `v` of positive big-incidence `r(v)`, introduce a dual hyperedge consisting of the big triples incident with `v`.  Then:

1. every dual vertex has degree exactly three, because every primal big line is a triple;
2. dual hyperedges have size `r(v)≥2` in the leafless core;
3. any two dual hyperedges share at most one dual vertex, because primal big lines are linear;
4. equivalently, the incidence bipartite graph is C4-free, has `K` left vertices of degree three, and has right degrees given by the primal incidence sequence;
5. degree-two right vertices are ordinary edges after suppression, while right vertices of size at least three are branch hyperedges.

For K8 pure-triple leafless cores the total incidence is 24 and support is twelve, forcing every `r(v)=2`.  After suppressing degree-two right vertices, the dual is exactly a simple cubic graph on eight vertices.  Thus the six SMS rows are explained by the six isomorphism types of cubic graphs on eight vertices.  This is a genuine structural classification, not a coincidence of enumeration size.

### Excess arithmetic

For `K` triples and support `s∈{12,13}`:

```
Σ_{v in support} (r(v)-2) = 3K-2s.
```

Hence:

| K | support 12 excess | support 13 excess |
|---|---:|---:|
| 8 | 0 | impossible for these rows |
| 9 | 3 | 1 |
| 10 | 6 | 4 |
| 11 | 9 | 7 |

A geometric restriction is essential: a vertex of big-incidence `r` has `2r` distinct petal neighbors, so support satisfies `s≥1+2r`.  In particular `r=6` forces support thirteen.  The independent Lean theorem
`bigIncidenceCount_le_six_of_pureTripleLinear` proves the universal bound `r≤6` for pure-triple linear cores.

### Observed pure-triple degree-type counts

Independent parsing of the supplied witness rows gives:

| K/support | degree type | rows |
|---|---|---:|
| K9/s12 | 5,2^11 | 4 |
| K9/s12 | 4,3,2^10 | 78 |
| K9/s12 | 3,3,3,2^9 | 311 |
| K9/s13 | 3,2^12 | 36 |
| K10/s12 | 5,5,2^10 | 5 |
| K10/s12 | 5,4,3,2^9 | 87 |
| K10/s12 | 5,3,3,3,2^8 | 329 |
| K10/s12 | 4,4,4,2^9 | 63 |
| K10/s12 | 4,4,3,3,2^8 | 1587 |
| K10/s12 | 4,3,3,3,3,2^7 | 5511 |
| K10/s12 | 3^6,2^6 | 3501 |
| K10/s13 | 6,2^12 | 3 |
| K10/s13 | 5,3,2^11 | 82 |
| K10/s13 | 4,4,2^11 | 102 |
| K10/s13 | 4,3,3,2^10 | 1829 |
| K10/s13 | 3^4,2^9 | 3350 |

The K9 counts are four types and the K10 counts twelve types, matching the circulated type counts.  These tables are consistent with exact excess arithmetic and the `r=6⇒support13` constraint.

Independent arithmetic filtering for K11 gives 23 candidate degree types (12 at support twelve, 11 at support thirteen) under only `r≤6` and `s≥1+2rmax`.  The circulated count of 22 therefore needs one of two clarifications: either one additional geometric type exclusion has been identified, or the count of types is off by one.  This discrepancy should be resolved before using K11 rows in a kernel chain.

## 5. Most promising proof architecture

The dual representation suggests a much more checkable no-omission certificate than raw SMS rows:

1. split by support `s=12/13` and excess;
2. enumerate branch-hyperedge incidence patterns of size at least three, using linearity and the petal/support constraints;
3. for each branch pattern, classify the residual ordinary graph of degree-two right vertices by its forced degree sequence;
4. canonicalize small incidence bipartite graphs, not the original large completion;
5. attach one explicit proper 13-coloring witness per leafless representative.

This is still computational unless the small graph classifications are manually proved, but the objects are now degree-three linear hypergraphs/C4-free bipartite incidence graphs with at most eleven left vertices.  That is substantially more structured than the original SAT search.

## 6. Lean artifact status

`LeaflessStructuralInterface.lean` compiles rc0 with only `[propext, Classical.choice, Quot.sound]`.  It currently contains:

- exact definitions of `bigIncidenceCount`, `LeaflessBiglineCore`, and `PureTripleBiglineCore`;
- a kernel proof that pure-triple linear big-incidence is at most six;
- the exact list-size/average-pair-degree identity;
- exact excess arithmetic skeletons for K8–K11.

Not yet formalized:

- the leaf-insertion/recoloring theorem;
- the full geometric support-degree-type classification;
- the dual incidence-graph equivalence as a verified isomorphism of objects;
- no-omission enumeration.

sha256 of the Lean file at the time of this report:

```
d6590d830dbd97c03bb41a1e69d1770cfbd23037d9c5d9a324f1de4a4ba448fb
```

## 7. Precise remaining blockers

1. **Leaf insertion:** prove or refute the weak existence proposition in Section 2B: some leaf admits some restriction coloring with the shrunken edge in color zero (or, more generally, a fan-recolored rainbow pair-star).  This is the only missing step for reducing general configurations to leafless/smaller-vertex cores.
2. **Induction invariants:** use deletion-based recursion.  Then r0 vertices are Hindman pair-only deletion vertices and terminal leafless cores are support-full at the current smaller vertex count; low support is not a separate fixed-13 enumeration class.
3. **Leafless coloring:** the list arithmetic is necessary structure but not sufficient; use triangular forbidden-list structure, or complete the degree-three dual classification plus finite witnesses.
4. **K11 type count:** resolve 23 arithmetic candidates versus the circulated 22 types.
5. **Mixed sizes:** discard positional mixed-size counts; wait for or independently audit the permutation-invariant cost encoding.

## 7. Independent confirmation of the deficient-subcubic decomposition

I independently reconstructed the suppression enumeration using nauty `geng`/`labelg` rather than the original script.  The mathematical reduction is exact under exactly four geometric conditions:

1. compressed degree-2 support vertices form a **simple** ordinary graph (parallel compressed edges would make two primal triples share two vertices);
2. no compressed ordinary edge joins two dual vertices lying in one branch hyperedge (otherwise the same two triples again share two vertices);
3. distinct branch hyperedges intersect in at most one dual vertex;
4. each dual vertex has total incidence 3, split as ordinary graph degree plus branch incidence count.

These conditions are also sufficient: any colored incidence object satisfying them expands uniquely to a linear pure-triple leafless bigline core.  Thus I found no hidden geometric condition beyond these four.  The branch hyperedges need no separate distinctness condition because identical size≥3 branches would violate pairwise intersection≤1.

Enumeration starts from the 1,165 unlabeled max-degree-3 simple graphs on nine vertices, then exact-covers the degree deficits by branch hyperedges.  The resulting unlabeled counts are:

| K9 type | support | independent count |
|---|---:|---:|
| one branch size3 | 13 | 36 |
| one branch size5 | 12 | 4 |
| branches sizes4+3 | 12 | 87 |
| three branches size3 | 12 | 334 |
| total | | **461** |

K8 with no branches gives exactly the six simple cubic graphs on eight vertices, as expected.

I then compressed every one of the 429 SMS K9 witness rows into the same canonical colored incidence representation.  All 429 are valid, pairwise nonisomorphic, and form a strict subset of the 461 structural classes.  The omission breakdown is exact:

- three branches size3: SMS 311 of 334 (**23 missing**),
- branches sizes4+3: SMS 78 of 87 (**9 missing**),
- support13 size3 and single-size5 cases: complete.

Therefore the K9 SMS leafless witness file is not merely unproven; it is empirically incomplete.  The 32 missing classes are precisely in the support12 low-support types, reinforcing that SMS output cannot serve as the no-omission certificate.  The reverse decomposition/enumeration route is the correct replacement, provided its enumeration tree itself is made proof-producing.

Audit scripts are in `independent_audits/dual_decomposition/`.

## 8. Recursive support-full terminals and the Brooks/Vizing pure-triple shortcut

The deletion recursion changes the terminal design fundamentally.  If a core has support below the current vertex count, an r0 vertex is itself removable as a pair-only vertex; after removal the residual core is a smaller-n instance.  Consequently fixed-13 support12 objects should not be treated as terminal leafless cores.  They belong to the insertion/recursion interface.  The only pure terminal leafless case at the top level is support13 on thirteen vertices.

For pure-triple support13 cores there is a simple sufficient coloring route.  Color the big-triple intersection graph with q colors and reserve those colors for big lines.  The remaining uncovered-pair leave has maximum degree at most8 because every vertex has big-incidence r≥2; by Vizing it is edge-colorable with at most9 further colors.  Hence q≤4 implies a proper13-coloring with no case enumeration.

The K9 support13 type is forced to have degree sequence one r3 vertex and twelve r2 vertices.  In the dual compressed representation there is one size3 branch.  A big-triple corresponding to a branch vertex has intersection degree4, while every other big-triple has intersection degree3.  Thus the intersection graph has maximum degree4 and cannot contain K5: a K5 would need five degree4 vertices, but only the three branch vertices can have degree4.  Brooks' theorem therefore gives a 4-coloring.  Combining this with the previous paragraph colors every pure-triple K9 support13 leafless core, without enumerating the 36 isomorphism classes.

I computationally confirmed the premise on all 36 raw support13 K9 completions: their big-triple intersection graphs had chromatic number 3 in 31 cases and 4 in 5 cases.

For K10/K11 support13, excesses are larger and the intersection graph can require 5 or 6 colors.  Those cases are no longer a black-box mass enumeration: high chromatic number is tied to high-degree support vertices or exceptional compressed branch configurations.  They should be split off as finite exceptional structural cases, while low-chromatic cases still close by the Brooks/Vizing disjoint-palette argument.  This does not solve pair insertion; it only shrinks the terminal leafless coloring problem.

## 9. JSW adaptation assessment for dense support-full cores

The correct dense arithmetic is `d_G(v)=12-2r(v)` for pure triples and pair-edge count
`78-3K`; cost is not a pair-edge count.  In the recursion-support-full terminal case
(T empty in JSW notation), the adaptation simplifies sharply.

### 9.1 Relaxing the JSW edge-colouring property

For pure-triple support13 leafless cores, every vertex has r≥2 and therefore the pair leave
has maximum degree at most8.  If the big-triple intersection graph is 4-colorable, reserve
four colors for big lines and use the disjoint remaining nine colors for the pair leave;
Vizing is sufficient.  Thus the JSW hypothesis `q(S)=ΔS≤3` can indeed be relaxed in this
dense setting to `q(S)≤4`, with no use of the harder JSW matching cases.  This is already
represented in the Lean tree by `HighPairEdge9ColorReduction` and instantiated using the
formalized `SimpleGraphVizing.vizing_edge_coloring` in `HighPairVizingEdge9`.

For q(S)=5 the disjoint-palette bound is one short in the worst case: eight high pair colors
remain while the leave can have Δ=8.  The existing `HighPairFournierReduction` framework is
exactly the right overlap mechanism: use some of the five low big-line colors on a partial
matching of pair edges, then color the residual graph with eight high colors by Fournier.
The missing mathematical content is existence of the low-matching/feedback certificate and
the residual maximum-degree forest invariant, not Vizing/Fournier themselves.

### 9.2 Lean assets verified locally

The following files compile rc0 in the current formal-conjectures checkout:

- `SimpleGraphVizing.lean`; `vizing_edge_coloring` axioms `[propext, Classical.choice, Quot.sound]`;
- `HighPairVizingEdge9.lean`; all printed theorems have the same clean axioms;
- `HighPairFournierConcrete.lean`; rc0, with only style-docstring warnings.

Thus JSW's Vizing/Fournier infrastructure is already available in Lean.  JSW's hand-built
matching cases are not directly the bottleneck.

### 9.3 High-degree and high-chromatic structure

Using the correct cost coefficients `2t+5q+9f`, support13 leafless terminal compositions are
only seven cases:
`(6,2,0),(7,0,1),(8,1,0),(9,0,0),(9,1,0),(10,0,0),(11,0,0)`.
In particular pure triples start at K9.

For K10 support13 pure triples, the five branch-type canonical counts are
3, 85, 120, 2084, 3792 (total6084).  Intersection chromatic numbers split as follows:
5959 classes have χ≤4 and are closed by the disjoint-palette Vizing route; only four
canonical classes require χ=6 (three of type `(6)` and one of type `(3,3,3,3)`); all others
are 5-colorable and fall into the Fournier-overlap framework.

A scan of all 218 raw χ≥5 representatives shows that high chromatic number is almost entirely
clique-driven: every χ=6 example contains a 6-clique; all but one χ=5 example contain a
5-clique.  The sole raw χ=5/maxclique4 example is a small genuinely 5-critical exception.
This converts the vague ΔS≥4 problem into a concrete classification of star/Fano-type high
cliques plus a very small critical-exception class.

### 9.4 Remaining warning

The pair leave is not always class1.  Among raw K10 χ=5 cases, 27 examples have Δ=8 but no
8-edge-coloring.  The first such example has an exact overfull obstruction: eleven r2 vertices
induce41 pair edges, exceeding the capacity40 of eight colors on an eleven-vertex odd subset.
These are precisely the cases requiring low-color overlap/feedback matching.  They are not
counterexamples to hypergraph colorability, but they invalidate any proof that merely reserves
five big colors and applies Vizing/Fournier to the unmodified leave.

## 10. Maximal-matching proof of the q=5 Fournier overlap

The low-matching certificate needed by `HighPairFournierReduction` has a simple uniform proof
for pure-triple support-full leafless cores whose big-line intersection graph is 5-colorable.

Let `G` be the pair leave and let `H` be the vertices of degree8 in `G`.  By the exact formula
`d_G(v)=12-2r(v)`, `H` is precisely the set of vertices of big-incidence `r=2`.  Fix a proper
5-coloring of the big-triple intersection graph.  Each vertex of `H` is incident to exactly two
big triples, whose colors are distinct because the triples intersect there; hence it forbids
exactly two of the five low colors.  Consequently every pair edge with both endpoints in `H`
has at least one low color available at both endpoints.

Take any maximal matching `M` in the induced subgraph `G[H]`, and color each edge of `M` by one
of its available low colors.  Since `M` is a matching, this is a valid low-matching certificate.
Delete `M` from `G`.  Every covered vertex loses one incident pair edge and therefore has
residual degree at most7.  Thus every vertex of residual degree8 is an uncovered vertex of `H`.
By maximality of `M`, no two uncovered vertices of `H` are adjacent in `G[H]`; hence the
subgraph induced by residual degree8 vertices is edgeless, in particular a forest.  Fournier's
theorem then edge-colors the residual pair graph with the remaining eight high colors.

This proves the following structural theorem:

> Every pure-triple support13 leafless dense core with a 5-colorable big-triple intersection
> graph is 13-edge-colorable.

In particular overfull/class-II behavior of the unmodified pair leave is irrelevant: the low
matching is chosen precisely to destroy the high-degree core before applying Fournier.  The
remaining pure-triple terminal cases are only those whose intersection graph requires six
colors, a very small high-clique/critical class in the K10 census.

## 11. Exact Δ/q correspondence in the dual decomposition

In the compressed dual representation, a branch hyperedge of size `r` is precisely a primal
support vertex of big-incidence `r(v)=r`.  Hence JSW's `ΔS` is exactly the maximum branch size,
not a degree in the residual graph.  `ΔS≤3` means that the decomposition has no branch of size
four or more.

The chromatic number `q(S)` is the strong chromatic number of this dual hypergraph: dual
vertices are the primal triples, and every support hyperedge must receive pairwise distinct
colors.  Equivalently it is the ordinary chromatic number of the primal big-line intersection
graph.  High `q` relative to `Δ` is therefore not generic graph noise.  It is caused by large
pairwise-intersecting families of triples.  There are only two basic shapes:

1. a star clique, where all triples share one support point;
2. a non-star linear intersecting clique, whose extremal form is a subconfiguration of the
   Fano plane.

The unique K10 type `(3,3,3,3)` χ=6 clique example is exactly the Fano plane minus one line:
on points relabeled `A={3,4,5}`, `B={9,10,11}`, `C={12}`-mixed positions, its six clique
triples are
`3912, 4911, 5910, 3 10 11, 4 10 12, 5 11 12` (concatenated point labels).
The missing seventh Fano line is `{3,4,5}`; it is not itself one of the ten triples.  Thus the
non-star order-six obstruction is not an arbitrary critical graph but a very rigid truncated
Fano plane.

The type `(6)` χ=6 examples are instead star cliques: six triples share a common support
vertex of incidence6.  Consequently K10's four canonical χ=6 classes split into three star
classes and one truncated-Fano class.  The sole raw χ=5/maxclique4 representative is a small
critical gadget built around a star K4 (four triples through support vertex10) plus additional
pairwise connectors; it is finite and explicit, not evidence of a large unstructured family.

This supports the refined architecture: use the q=5 maximal-matching/Fournier closure for all
5-colorable intersection graphs, and route χ=6/χ=5-critical exceptions through the existing
highclique/order6 machinery or very small finite certificates.  There is no need to generalize
JSW to arbitrary dense rows.

## 12. Mixed-size generalization and critical-exception refinements

The q=5 maximal-matching closure does not depend on pure triples.  For any support-full
leafless complete linear family with edge sizes between3 and5, the general identity
`pairDeg(v)+largeExcess(v)=12` and the lower bound `largeExcess(v)≥2r(v)` imply
`pairDeg(v)≤8`.  Equality `pairDeg(v)=8` forces `r(v)=2`; no pure-triple hypothesis is needed.
This is now formalized in `LeaflessQ5Closure.lean` as
`exists_coloring_leafless_supportfull_of_largeColorable5` (rc0, clean axioms).  Consequently
mixed size-three/four/five compositions are not a separate coloring obstacle whenever the
large-block intersection graph is 5-colorable.

Independent audit refines the exceptional chromatic classes:

- Among K10 support13 q=5 classes, exactly one canonical class has maximum clique4 rather
  than a clique5.  Its critical shadow is `K2 join C5`: two universal adjacent lines joined to
  a five-cycle, hence χ=5 but ω=4.
- The single type `(3,3,3,3)` q=6 class is explicitly the Fano plane minus one line.  The
  missing line is recoverable as the three degree2 points among the seven points of the six-line
  intersecting family.
- The three type `(6)` q=6 classes are star K6 classes.

Thus after the q≤5 structural closure, support-full leafless mixed/pure cores leave only:
(i) high-clique or finite critical chromatic exceptions; (ii) support12/pair-only insertion;
(iii) leaf insertion and recursive no-omission.

## 13. Support12 reduction to a rainbow-four star problem

For a support12 leafless core, let `z` be the unique big-isolated vertex.  Its pair-star has
degree12, so the support13 maximal-matching argument does not apply directly.  There is,
however, a clean generalized reduction.

Suppose four distinct star edges `zx₁,...,zx₄` can be assigned four distinct low colors, with
each color absent from the big lines incident to its outside endpoint `xᵢ`.  Delete those four
star edges.  The degree of `z` drops from12 to8, and each `xᵢ` drops below any degree8 threshold.
Now take a maximal matching in the induced pair graph on the remaining degree-eight r2 vertices,
excluding the star endpoints, exactly as in the support13 proof.  After deleting it:

- every covered r2 vertex has residual degree at most7;
- untouched r2 vertices that still have degree8 are independent among themselves;
- `z` may have degree8 and may be adjacent to those untouched vertices, so the induced
  maximum-degree subgraph is a star centered at `z` plus isolated vertices.

A star is a forest, so Fournier applies.  Thus support12 is reduced to the much smaller
rainbow-four problem: prove that some proper five-coloring of the big-line intersection graph
admits four distinct low colors on four distinct star edges at the isolated vertex.  Only the
rare cases with rainbow number at most3 need further structural classification.  A cover
formulation of failure is useful: if no rainbow-four exists, then after deleting at most three
vertices/colors all endpoint availability disappears; in particular some big color classes must
cover almost all of the twelve support vertices.  This is a strong high-coverage/cost condition,
not a generic list-coloring obstruction.

## 14. Computational evidence for spread recoloring in support12

A scan of all K10 support12 pure-type raw compressed completions using one fixed exact
five-coloring found 28,473 cases with rainbow-five, 171 with rainbow-four, and only74 with
rainbow-three.  Those small rainbow numbers are not intrinsic obstructions: in the first ten
rainbow-three examples, a trivial spread recoloring of the big-line intersection graph (often
moving just one line to color2) immediately produced rainbow-four.  The correct target is
therefore not an arbitrary-coloring rainbow theorem but the stronger existential statement:

> every support12 leafless core has some proper five-coloring of its big-line intersection
> graph for which the isolated vertex admits a rainbow-four star.

The failure of rainbow-four has a rigid cover interpretation.  Some colors must be unavailable
at almost every support vertex; equivalently their big-line color classes cover almost all of
the twelve support vertices.  Such colors are large parallel-class-like matchings.  Thus the
remaining hard support12 cases should split into (i) generic spread colorings and (ii) rigid
high-coverage parallel-class configurations, rather than arbitrary list-coloring instances.

## 15. Independent certificate validation and composition component

The R1 cyclic split certificates were independently rechecked here: both the 3.1MB plaintext
artifact and the 1,046,738-byte `DSPC0001` binary artifact validate all 19,555 K9/K10 pure
leafless rows with zero failures.  The binary validator also checks the dual-to-primal pure
triple, linearity, and leafless support incidence conditions.  This makes terminal coloring a
small finite-checking problem rather than the main mathematical bottleneck.

For the structural rainbow-star route, a first Lean composition component is now compiled:
`LowCertificateUnion.lowMatchingCertificate_lowUnion` proves that two partial low-matching
certificates compose whenever every edge colored by one certificate is vertex-disjoint from
every edge colored by the other.  It is rc0 and uses only the standard three axioms.  This is
the composition step needed to combine rainbow-star deletions with an internal maximal
matching in a support12 or low-replication Fournier adapter.

## 16. Bipartite genbg representation and reverse-closure size

The pure-triple leafless dual can be represented directly as a bicoloured incidence graph:
support points are the first part and big lines are degree-three vertices in the second part.
The constraints are exactly `genbg -d2:3 -D13:3 -Z1 p K 3K:3K`: minimum support degree two,
minimum/maximum big-line degree three, and at most one common neighbour for any two big-line
vertices (linearity).  Independent recomputation reproduced the exact K10 census counts:
support13 = 6,084 and support12 = 13,010.  The `genbg` source says that `-l` has respected the
input partition since 2003, and the generator works by adding one second-part vertex at a time.

This representation makes the combinatorial object much simpler than compressed ordinary-graph
plus branch-hyperedge decompositions.  A reverse-closure experiment on canonical K10 outputs
gives small layer sizes:

- support13: 24,222 states total; after deleting one big line the first reverse layer has
  15,721 canonical states, then 6,805, 1,367, 250, 54, ...
- support12: 23,885 states total; first reverse layer 17,472, then 5,089, 1,035, 213, 51, ...

These are reverse ancestor closures, not yet positive-extension certificates.  They nevertheless
suggest that a proof-oriented bipartite catalog may be substantially easier to specify and
transport than the original row-tree encoding.  Nauty's own no-omission proof is still an
orderly-canonical-augmentation argument and should not be treated as a Lean proof; the useful
direction is an independently closed positive-extension catalog with permutation witnesses.

## 17. K11 genbg census and positive-closure measurements

Independent genbg enumeration reproduced the K11 totals exactly: support13 = 231,606 and
support12 = 120,396, total 352,002.  Exact chromatic-number distribution of the big-line
intersection graph is:

| support | q3 | q4 | q5 | q6 | q7 |
|---|---:|---:|---:|---:|---:|
|12|27|61,935|58,215|217|2|
|13|1,257|201,188|28,955|205|1|

Thus reported K11 counts 219/206 for “q6” are really q≥6 aggregates.  The three q7 classes each
contain a 7-clique, consistent with order-seven/Fano-type obstructions.  In support12, thirteen
q6 classes have maximum clique only five; the rest of the high-q rows are clique-six forced.

For no-omission certification, raw legal-extension closure is too large: in K10/support13,
2,006,722 legal extensions from the nonterminal reverse catalog have only 429,271 children already in the
catalog.  A deterministic canonical deletion parent reduces this to 163,021 parent obligations,
and simple degree viability leaves only 4,777 viable missing children.  For support12 the same
filters leave 1,795.  These residual rows are concentrated near the terminal levels (mostly
k7/k8; k9 has zero viable missing rows).  This is strong evidence for a compact certificate
combining canonical-parent obligations with exact-cover/forced-move arithmetic dead-end proofs.


Correction and closure update: the reverse catalog totals quoted earlier counted only nonterminal
states.  Including terminal states, K10 reverse catalogs contain 30,306 support13 states and
36,895 support12 states.  A least fixed-point experiment then showed that parent obligations can
be closed by simply retaining viable missing children instead of proving them dead.  Under the
canonical-last parent rule, the support13 catalog closes with 36,171 states and the support12
catalog with 39,680 states.  This is only a proof of concept because the parent rule still uses
nauty's canonical ordering; the corresponding invariant-max/tie-expansion experiment is the
kernel-relevant version.

## 18. Forward-viable certificates eliminate canonical-parent reasoning

A stronger closure experiment removes canonical parent deletion entirely.  Starting from the
empty support hypergraph, close forward under every linearly legal triple extension satisfying
the simple leafless viability inequalities (per-vertex deficit at most the number of remaining
triples, and total deficit at most three times that number).  Canonical labeling was used only
offline to merge isomorphic duplicate states.

For K10 the resulting least catalogs are:

| support | states | terminal | viable transitions | generation time |
|---|---:|---:|---:|---:|
|13|36,171|6,084|503,025|21.63 s|
|12|39,680|13,010|458,080|17.63 s|

The terminal sets are exactly the genbg canonical outputs in both lanes.  This gives a much
cleaner proof architecture: deleting any one triple from a completable object leaves a
completable and hence viable object, so induction needs no canonical parent or maximality rule.
The certificate only has to show that every legal+viable extension of every catalog state has
a child state related by an explicit support permutation.

Prototype `VFEC0001` binaries implement this format.  Their xz sizes are 2.48 MB (support13)
and 2.30 MB (support12).  An independent validator reparsed only the binary files and verified
state linearity, exact transition-count alignment, permutation witnesses, child level, terminal
leaflessness, and reachability: support13 503,025/503,025 transitions in 15.69 s and support12
458,080/458,080 in 10.76 s, with zero unreached states.  SHA256 of the compressed artifacts:
`c704d0742e5c6d106a8b70bfd57713385740e9c7149a894d489923048f0482b6` and
`c5492c44958c0954da15817fbca603e14f2d1e133e9abe175ef0b7dbc43a2781`.

## 19. K11 reverse catalogs and scaling audit

Exact reverse closures for K11 have been independently measured:

| support | total states | k7 | k8 | k9 | k10 | terminal k11 |
|---|---:|---:|---:|---:|---:|---:|
|13|589,869|1,419|9,737|65,030|281,748|231,606|
|12|252,326|1,039|5,518|27,120|97,964|120,396|

These reverse totals are important lower bounds for any positive forward-induction certificate:
if a partial object is completable, deleting one more line leaves a completable parent, so the
inductive completeness argument forces every completable partial isomorphism class to appear.
Deletion rules can compress transition obligations but not the underlying state set.

The first proposed arithmetic strengthenings are redundant in the triple-only setting.  The
excess inequality follows algebraically from the total-deficit inequality because
`excess-deficit=3k-2p`; the degree cap already follows from linearity.  Nevertheless the simple
forward-viable closure is close to exact reverse closure at K11.  For support13 the forward
counts at k8/k9/k10 are 9,765/70,677/320,032 versus reverse counts 9,737/65,030/281,748.  A
random exact-completion sample at k8 confirmed 198/200 completable.  Thus dead-state inflation
is modest, though the intrinsic K11 state count is still large.

State records themselves compress well: reverse K11 support13 masks are 12.67 MB raw but only
1.94 MB xz; support12 are 5.45 MB raw and 0.86 MB xz.  Transition witnesses are therefore the
main storage and kernel-reflection cost.

## 20. Max-signature compression and low-support scope warning

A second-order invariant signature reduces K11 forward transition obligations to nearly the
structural lower bound.  The signature of a triple is the ordered triple of endpoint vertex
signatures, where each vertex signature records its incidence degree and the ordered degree
pairs of the other endpoints of its incident triples.  Allowing every tied maximal signature
gives:

| support | states | all viable transitions | max-signature transitions |
|---|---:|---:|---:|
|13|633,828|7,502,928|784,165|
|12|256,660|2,866,605|305,139|

Thus the two lanes together have only 1,089,304 obligations, versus 889,934 non-root states.
Since every non-root state needs at least one incoming maximal-deletion edge, this is within
about 22% of the minimum possible for this certificate style.  The ordering on signatures may
be arbitrary, but the signature must be incidence-isomorphism invariant and evaluated in the
extended child.

A separate scope audit found that support12/13 are not all leafless pure-triple cases.  genbg
finds low-support rows as well:

| K | support counts below 12 |
|---|---|
|8|p8 1, p9 20, p10 84, p11 42|
|9|p9 11, p10 260, p11 883|
|10|p9 4, p10 282, p11 5,170|
|11|p9 1, p10 113, p11 11,285|

These satisfy linearity, support leaflessness, and exact pair completion; the unique K11/p9
example was independently reconstructed and direct-13-colored successfully.  Unless low-support
cases are covered by a separate structural theorem, terminal/no-omission certificates limited
to support12/13 are incomplete.  Mixed-size compositions need the same support audit.

## 21. Complete 20-composition support census

The full composition/support census (20 compositions with cost≤23 and K≥6) has now been
independently enumerated with exact degree-multiset filtering.  The grand total is **643,993**
terminal leafless configurations.  Rows restricted to support12/13 total exactly **602,457**,
matching the previously announced lane.  Thus the scope gap is exactly **41,536 rows**:
41,329 low-support rows in the ten higher-incidence compositions plus 207 rows in the ten
low-incidence compositions.

The largest family is `(x3,x4,x5)=(9,1,0)` with 238,728 rows total: support10/11/12/13 counts
222/15,631/107,886/114,989.  Pure K11 has 363,401 rows total, including 1/113/11,285 rows at
support9/10/11.  Small low-incidence compositions are indeed tiny, but they are not zero.
These counts reconcile exactly, so any terminal certificate claiming all dense leafless cases
must either include all 643,993 rows or separately prove the missing lanes structurally.

## 22. VFEC0002 K10 pilot

A max-signature forward certificate prototype has been generated and independently validated
for K10.  The second-order signature reduces transitions to 67,969 (support13) and 58,980
(support12).  Both binary validators report exact transition alignment, valid support
permutations, terminal leaflessness, and zero unreached states.  Compressed sizes are only
514,188 bytes and 479,672 bytes respectively, roughly a factor five smaller than the
corresponding all-viable VFEC0001 certificates.  SHA256 values are
`b2ae565adba4f3e04b25b57d2d4a4aa2ff0c30b66ae10b98dda6f69396bb9ac5` and
`68bd097c48e423d3fc65f49b3d6ff639488bca683d97050e8ad27bb21aa77cc1`.

## 23. Unified optional-support viability

A further simplification removes the need to enumerate each support size separately.  Fix 13
ambient vertices, but regard currently untouched vertices as optional: once a vertex is touched
by a big line it cannot disappear, so it must eventually reach degree at least two; a vertex of
degree zero may either remain outside the support or enter it later.  The forward-viability
conditions therefore apply only to vertices of positive degree, while zero-degree vertices carry
no deficit.  Terminal states are leafless on their actual support.

For pure K10 this relaxed unified closure has exactly **24,550** terminal states, matching the
complete support9–13 census.  It uses 81,676 states and 130,096 max-signature obligations, only
slightly above the two support12/13 lanes combined.  Thus low-support cases can be folded into a
single ambient-13 certificate rather than handled as separate enumeration lanes.

The same construction extends directly to mixed line sizes.  For target composition
`(x3,x4,x5)` with remaining counts `(r3,r4,r5)`, put `R=r3+r4+r5` and
`I=3r3+4r4+5r5`; viability is `deg+R>=2` for every positive-degree vertex and total positive
deficit at most `I`.  A pilot for `(7,0,1)` gives exactly **292** terminals (the complete
census count), 3,255 states, and 21,338 max-signature obligations in 3.6 seconds.

## 24. Why permutation-greedy terminal coloring is strong

There is a simple order-existence theorem behind greedy coloring.  If a graph has a proper
`k`-coloring and vertices are ordered by nondecreasing color in that coloring, then first-fit
uses at most `k` colors: when a vertex of reference color `j` is processed, earlier neighbors
can use only greedy colors at most `j-1`, so color `j` is still available.  Thus greedy failure
is never a fundamental obstruction; it is only a restriction caused by using a small family of
vertex-induced orders instead of an order adapted to a coloring.

The observed amplification also does not require each fixed permutation to be nearly perfect.
If independent random permutations succeeded with probability `q`, then the observed fallback
rate `239/7,157,240` would correspond to `q≈40%` after 20 attempts.  The useful phenomenon is
therefore diversity amplification of moderately successful orders, not an almost-always-correct
single order.  This makes a short structural theorem for the exact 20 permutations unlikely,
but it makes deterministic replay semantically simple.

Kernel replay can be much cheaper than naive search if implemented with vertex color masks.
For each trial permutation, construct the fixed line order once, maintain one 13-bit color-use
mask per vertex, and for each new line OR the masks of its endpoints.  The chosen color is the
least zero bit; then insert that bit into the endpoint masks.  This uses only a small constant
number of Nat operations per line incidence.  The exact cost depends on the still-missing line
ordering and tie-breaking rules, but there is no need to re-scan all previous lines or solve a
search problem.  Because only 20 permutation/order tables exist, they can be global constants.

This also explains the storage/computation tradeoff.  The 5-bit row index is essential as a
compression mechanism: storing all fixed 78 pair-slot colors would cost about 39 bytes per row
before compression, hundreds of megabytes at 7.16 million rows.  Greedy replay replaces that
storage by a deterministic linear-time computation.  Direct full-assignment verification is
simpler logically but not obviously cheaper end-to-end once data size and Lean elaboration are
counted.

## 25. Direct-row census and leaf-core peeling

The direct degree-at-least-one census was independently recomputed over the twenty cost≤23,
K≥6 compositions.  Restricting to support12/13 gives exactly **7,157,240**, matching the main
session's direct catalog.  Including support≤11 gives **7,254,409**, so there is still a
97,169-row low-support scope gap unless low support is excluded by a separate theorem.

Leaf peeling has a clean exact algebra on the fixed thirteen vertices.  Removing a degree-one
vertex from a triple turns that triple back into three pair lines; removing it from a quadruple
or quintuple shrinks that line by one size.  The composition/cost changes are
`(x3,x4,x5)->(x3-1,x4,x5)`, `(x3+1,x4-1,x5)`, or `(x3,x4+1,x5-1)`, with cost decreasing by
2/3/4 respectively.  Thus the invariant `m+cost=78` is preserved and the peeled object remains
in the dense finite universe.  Empirically the peeling order does not affect the canonical core;
this is expected for a terminating, locally confluent 2-core peeling operation, though it still
needs a formal proof.

For pure triples the operation is especially simple: stripping a leaf triple unfolds it into a
triangle of pair lines, while reverse insertion merges a pair-graph triangle into one big
triple.  Samples show that direct rows are mostly insertion descendants of much smaller cores:
in the first 2000 pure K10 rows, 1689 peel to the unique pure K4/support6 core; in the first
1000 pure K11 rows, 545 peel to pure K7/support9.  The low-K leafless census is tiny: besides
the empty core there are only five nonempty cost≤23 cores with K<6.  Hence the complete
leafless-core universe is only **643,999** iso classes (643,993 with K≥6, five nonempty low-K,
plus empty), while direct rows explode to millions primarily through insertion multiplicity.

This suggests a hierarchical architecture: prove completeness for leafless cores, prove the
peeling factorization once, and handle inserted descendants either by a coloring-lifting theorem
or by explicit local insertion certificates.  Even if terminal validation continues to use
direct greedy witnesses, this factorization is a much better enumeration model than a flat list
of seven million rows.

## 26. Kernel-cost measurements

A first optimized direct13 checker was prototyped in Lean.  The key semantic simplification is
that big-big, pair-pair, and cross constraints do not need separate intersections: inserting
each line color into the color masks of all its endpoints detects every intersecting equal-color
pair exactly once.  Packing the thirteen vertex color masks into one Nat gives a marginal cost
of roughly **0.11 seconds per row** under `by decide` (0.29s total versus 0.18s empty-file
baseline).  This is far better than the early list/tuple prototype but still implies roughly
20 CPU-hours for 644k rows and 220 CPU-hours for 7.16m rows.  VFEC candidate scanning is worse:
even a viability-only optimized scan is about 0.1–0.35s per state, and max-signature filtering
adds more.  Therefore neither terminal validation nor enumeration validation can be kernel
replayed row-by-row/state-by-state in the naive style.

The most promising terminal-checker direction is bit-sliced or arithmetic validation.  Instead
of branching insertion, maintain thirteen 4-bit counters per vertex, add `1<<(4c)` for every
incident line of color `c`, and test whether any color counter exceeds one.  This has no search
and is well suited to transposed multi-row Nat packing.  Certificate layout should therefore be
chosen for bit-parallel validation, not merely for byte compression.

## 27. What a genbg no-omission proof must certify

Inspection of `genbg.c` shows that generation is canonical augmentation, not simple forward
closure.  Big vertices are appended in nondecreasing cardinality order.  At each extension the
program enumerates support subsets in that order, filters simple/degree/common-neighbor
constraints, uses support automorphisms to skip non-minimal orbit representatives, and then
`accept1`/`accept2` tests whether the newly added big vertex is in the correct canonical orbit.
The final `-l` output is a nauty canonical labeling.  Consequently a proof of completeness cannot
be obtained merely by checking that each output row is a valid incidence graph.

A useful certificate must distinguish three different claims:

1. every emitted row is valid;
2. no emitted isomorphism class is duplicated;
3. every valid isomorphism class is emitted.

The first is local and easy.  The second can be witnessed by canonical labeling or by pairwise
non-isomorphism, but is not the hard part.  The third is intrinsically negative evidence: for
some construction-path parent, a missing child must have been legal but rejected or never
considered.  A child-to-parent permutation witness is not sufficient by itself, because a
completely missing child would leave no evidence; this is the missing-component circularity.
Any sound canonical-generation certificate therefore needs either parent-side canonical-child
coverage or a global counting/mass argument.

A mass argument would compare two independently evaluated quantities: the number of labeled
valid incidence structures, and the orbit mass `Σ_H 13!/|Aut(H)|` over emitted canonical rows.
Equality would prove no missing iso class without replaying every rejected canonical candidate.
This is conceptually attractive, but both sides are hard.  The labeled count is a fixed-size
edge-disjoint clique-packing count on `K13`; naive dynamic programming over pair-use masks is
infeasible.  Orbit mass also requires certifying automorphism group sizes.  Most rows may be
rigid or have only obvious isolated-vertex swaps, in which case invariant refinement can certify
the orbit size locally, but symmetric rows still need group certificates.  Mass generation is
therefore a promising research direction, not yet a short kernel path.

The leaf-core factorization changes the calculus.  If arbitrary configurations can be peeled to
a small leafless core inside Lean, then inserted descendants do not need to be canonically
enumerated as independent primitive objects at all.  The enumeration no-omission problem is
pushed back to 643,999 cores, while the insertion relation is object-level and local.  This is
currently the strongest structural compression available.  Its cost is that terminal colorability
must either be lifted through insertion or handled by explicit insertion-aware witnesses.

## 28. A possible bit-parallel VFEC verifier

The naive VFEC candidate loop can in principle be replaced by SIMD-in-Nat arithmetic.  For pure
triples the 286 candidates are fixed.  If `P_{xy}` is the precomputed 286-bit mask of candidates
containing both vertices `x,y`, then the candidates conflicting with an existing triple
`{x,y,z}` are just `P_xy ∪ P_xz ∪ P_yz`.  Thus the legal-candidate mask of a state costs only
about three big-Nat ORs per existing line, not `286×K` intersection tests.

Relaxed viability also simplifies more than the original formulation suggested.  In the
optional-support setting a positive-degree vertex has deficit exactly one iff its degree is one,
and zero otherwise.  For a candidate triple `t`, if `w0` is the zero-degree vertex mask and `w1`
the degree-one mask, then

```
deficit(t) = |w1| + |t∩w0| - |t∩w1|.
```

The pointwise remaining-line condition is redundant: each positive vertex has deficit at most
one, while a zero remaining budget is already excluded by the total-deficit inequality.  Hence
viability is a single small weighted-sum threshold.  Since candidate containment bitvectors are
fixed, all per-candidate values of `|t∩w0|` and `|t∩w1|` can be computed in parallel with a
small carry-save bit-sliced adder over only 13 vertex bitplanes.  This turns the inner loop from
286 scalar candidate iterations into a constant number of 286-bit Nat operations.

The remaining hard part is max-signature filtering.  A degree-sum signature is especially
attractive because, for a legal added triple `t`, every existing line either is disjoint from
`t` or intersects it in exactly one vertex; therefore its child degree-sum is either unchanged
or increased by one.  The increment mask is a union of fixed candidate-containment vectors.
This suggests that even degree-sum maximality can be evaluated by bit-sliced comparisons.  A
nested second-order signature is much less attractive and probably should not be the kernel
format.  The right tradeoff may be more transition data with degree-sum ties versus much cheaper
bit-parallel filtering; this tradeoff should be measured before rejecting VFEC entirely.

## 29. Complete mixed-core VFEC scale

All twenty K≥6 cost compositions have now been scanned with the unified optional-support
viability rule.  Terminal counts exactly reproduce the 643,993-row census.  Aggregate scale is:

```
states           1,801,810
terminal rows      643,993
maxsig2 edges    2,539,604
viable candidates 22,224,451
raw candidates   376,077,130
```

The two dominant lanes are pure K11 (879,670 states, 1,073,998 maxsig2 edges) and mixed
`(9,1,0)` (752,675 states, 1,015,236 edges).  All other lanes together contribute fewer than
70,000 states.  The variable-size scanner also reproduces the pure K10 relaxed closure exactly
(81,676 states and 24,550 terminals), cross-validating the mixed implementation.  Thus external
enumeration is completely manageable; the only serious question is whether the 376 million
candidate-filter decisions can be compressed into bit-parallel Nat arithmetic.

## 30. Packed-field kernel scan prototype

A concrete packed-field protocol has been prototype-tested in Lean.  Each candidate receives a
6-bit field.  For vertex `x`, `sel_x` has a one in the low bit of every field whose candidate
contains `x`.  Then `sum_x weight[x] * sel_x` computes the per-candidate endpoint-weight sums in
parallel.  Viability uses endpoint weights 2/1/0 for degree-zero, degree-at-least-two, and
degree-one vertices respectively.  Degree-sum uses the vertex degrees themselves.  Because all
field values are below 32, comparison with a constant can use the SWAR high-bit expression
`acc+(32-t)*fieldOne` rather than a bitwise ripple comparator.

The prototype `/tmp/packedscan_test.lean` validates legality, viability, exact degree-sum/hitmax,
and final masks for a real K11 level-8 state by four `rfl` theorems.  A variable-input benchmark
(`/tmp/packedscan_var3000.lean`) runs 3000 complete scans in about 5.2–5.6 seconds total, or
roughly 1.7 ms/state after subtracting Lean startup.  This includes artificial modulo overhead.
At that constant the 1.16 million nonterminal unified-core states cost about 32 CPU-minutes for
candidate arithmetic, or only a few minutes on 8 cores.  This does not include transition witness
validation, proof-term/source overhead, or correctness bridging, but it invalidates the earlier
conclusion that candidate scanning alone makes VFEC kernel replay impossible.

## 31. Alesandroni weak-density shortcut audit (negative)

Alesandroni's Theorem 3.5 concerns proper vertex coloring of a linear hypergraph: adjacent
vertices must receive distinct colors.  The dual interpretation is therefore correct in
principle, but the dense-branch application fails at the degree hypothesis.  In the dual, the
vertex representing an original line `L` has hypergraph degree exactly `|L|`, the number of
point-edges containing it.  The quantity `sum_{x in L}(deg(x)-1)` is instead a lower bound on
the number of neighboring lines in the line-intersection graph.  Pair lines therefore have dual
degree 2 and triple lines degree 3, below `sqrt(13)`, so Theorem 3.5 does not apply.

The weakly dense strengthening does not rescue the shortcut.  The exact-cover identity is
`m+cost(biglines)=78`; with cost at most 23 the total number of lines is at least 55.  Since
there are at most 11 big lines, at least 44 pair lines must occur.  In the dual these are at
least 44 vertices of degree 2, while weak density for n=13 allows at most 4.  This is precisely
the low-degree regime the theorem does not cover.  Theorem 3.5 might at most color size-4/5
big lines as a partial step, but that does not address the difficult pair/triple residual
edge-coloring problem; the restriction construction also requires care about labeled parallel
singleton edges versus simple-hypergraph degree.  Consequently this route should not replace
finite terminal certificates or enumeration completeness.

## 32. Why fixed-permutation greedy terminal replay is strong

Independent sampling supports the main session's greedy-terminal phenomenon, but also shows that it
is not explained by a generic greedy graph-coloring bound.  For 200 pure `K=11` terminal rows, the
eligible line-intersection graphs had maximum degree about 25–27 and degeneracy about 15–16, well
above 13.  Thus a universal degree or degeneracy ordering theorem cannot be the explanation.

A simple prototype of the proposed `D13G0001` order was nevertheless very strong:

* relabel vertices by one fixed permutation;
* sort relabeled big masks numerically;
* append uncovered pair masks numerically;
* first-fit colors `0..12`.

Across independent 1000-row samples from `(11,0,0)` and `(9,1,0)` at supports 12/13, plus
`(8,1,0)` and `(6,2,0)` at support 13, the union of only 20 arbitrary random permutations colored
every sampled row.  The mean number of successful permutations per row was about 13–16 out of 20.
In a smaller 300-row pure-K11 sample, success counts ranged from 8 to 20 out of 20, with median
about 15.  Therefore individual orders fail often enough that this is not a fixed-order theorem,
but the ensemble diversifies the line order sufficiently that simultaneous failure is rare.

The right interpretation is finite covering/search compression, not a new structural coloring
theorem: hard rows are those where many vertex relabelings induce bad greedy orders, and a small
number of exceptional rows may still need explicit fallback certificates.  For the kernel this is
nevertheless useful because the certificate stores the successful permutation index; replay runs
exactly one deterministic greedy pass and does not search over the 20/32 possibilities.  Using all
32 values representable in five bits is strictly preferable to using only 20, since the row-index
cost and kernel replay cost are unchanged while fallback frequency can only decrease.

## 33. Labeled-DAG enumeration certificates

A major certificate compression follows from observing that canonical state identity is not part
of the mathematical completeness semantics.  Canonicalization is needed externally to deduplicate
isomorphic states, but the kernel certificate can instead be a labeled transition DAG:

1. the root is the empty labeled family;
2. a first incoming transition defines the labeled masks of each nonroot state;
3. later incoming transitions are checked against that already-defined labeled family;
4. states are processed in topological order by line count, so every state is defined before its
   outgoing candidates are scanned.

Consequently the certificate need not store the roughly 120 MB raw 13-bit mask table for the
7,256,375 unified direct states.  Moreover, states can be renumbered within each level by first
discovery order.  Then a definition edge implicitly has the next child index and may use the
identity permutation, so almost no per-edge data is needed for it.  Only extra reference edges need
a child index and a nontrivial permutation.  The filtered pass count is also redundant because the
kernel scan itself computes how many transition records must be consumed.

Thus the enumeration stream can in principle be reduced to one definition/reference bit per edge
plus data only for non-tree reference edges.  Duplicate isomorphic states would not harm
completeness, though the construction naturally deduplicates them externally.  This removes
canonical-key comparison and most permutation data from the kernel proof obligation and is a
strong candidate format for the unified direct route.

## 34. Correctness skeleton for labeled-DAG direct enumeration

The labeled-DAG format has a short mathematical soundness/completeness skeleton.  Let every
certificate state be the labeled linear family reconstructed from its defining incoming edge.
Because the root is empty and every extension record is checked, every state is automatically a
linear cost-bounded family; there is no separate state-table legality check.

For completeness, let `H` be any linear family of size-3/4/5 lines on the same 13 vertices with
cost at most 23.  Prove by induction on `|H|` that some certificate state is isomorphic to `H`.
If `H` is empty, use the root.  Otherwise choose a line `e` of maximum child endpoint-degree-sum
signature in `H` and write `P=H-e`.  By induction, some certificate state `p` is isomorphic to
`P`.  Transport the missing line along that isomorphism to a candidate `t` at `p`.  Linearity,
cost feasibility, and degree-sum tied-maximality are invariant under vertex permutation, so `t`
occurs in the filtered candidate sequence at `p`.  The certificate validator consumes exactly one
transition record for every filtered candidate.  The transition for `t` is checked to land in a
state isomorphic to `p+t`, which is isomorphic to `H`.

No canonicalization theorem is needed.  The induction uses only:

1. finite maxima exist for the degree-sum signature;
2. deleting a line preserves linearity and the cost bound;
3. vertex permutation transports intersections, degrees, cost, and signatures;
4. the certificate consumes exactly the recomputed filtered sequence at every defined state.

This is why representatives may be chosen for engineering convenience.  In particular, choosing a
spanning tree of first-discovery edges with identity permutations is a representational compression
and does not affect the mathematical statement.

The remaining proof burden is implementation-level: show that the packed arithmetic scan really
computes the same filtered sequence as the mathematical definition, and that the bitstream parser
consumes exactly one record per pass candidate.  These are local finite arithmetic lemmas, unlike
the global canonical-generation correctness proof required by a catalog-replay approach.

## 35. Big-lines-first ordering is the important greedy heuristic

A direct ordering comparison on 300 pure-K11 support13 rows shows that the prototype's strong
coverage is not merely due to vertex permutations.  If all big and pair blocks are globally sorted
by relabeled mask value before first-fit coloring, success counts over the same 20 permutations
are much lower:

```
big-lines-first successes/row: median about 15/20, minimum 8/20, union failures 0/300
global-mask-order successes/row: median about 6/20, minimum 1/20,  union failures 0/300
```

Thus coloring the constrained big lines before the flexible pair lines is a major part of the
heuristic.  This is structurally reasonable: big lines have more intersection constraints and less
freedom, while pair lines are numerous but individually easier to insert.  It also makes kernel
replay simpler than a global sort, because only at most 11 big masks need sorting; uncovered pairs
can then be generated in fixed ascending order.  The `D13G0001` draft already uses this
big-lines-first order.

## 36. Exact unified direct forward-closure measurements

The unified direct maxsig2 closure over all variable-size linear configurations with cost at most
23 has now been measured exactly.  State counts match the independent composition census after
adding the empty root:

```
states including root:  7,256,376
eligible k>=6 rows:     7,254,409
layers k=0..11:         1, 3, 12, 60, 285, 1606, 8666, 52828,
                        263034, 552113, 3647787, 2729981
cost<=21 scan states:   1,147,085
candidate tests:        398,250,710
illegal candidates:     312,700,181
legal candidates:        85,550,529
sig2 not-max:            77,101,374
sig2 edges:               8,449,155
```

Since every state is reachable, the labeled-DAG edge decomposition is exact for this filter:

```
definition edges:       7,256,375
reference edges:        1,192,780
reference fraction:        14.12%
```

The scan used second-order signatures (`sig2`), not the simpler degree-sum signature recommended
for kernel arithmetic.  Degree-sum edge counts may be higher and are being measured separately.
Nevertheless, the key compression principle is already visible: most edges can be definition
edges with implicit child indices and identity permutations.

## 37. Cost-at-most-10 labeled-DAG miniature

A complete independent Python generator and validator for the `DVFEC0002` topology was built for
cost at most 10.  It uses exact degree-sum maximum-or-tied filtering, variable line sizes 3/4/5,
canonical keys only for external deduplication, first-discovery definition edges, and explicit
reference permutations.  The validator checks level ordering, implicit next-index definitions,
exact filtered-sequence alignment, forward-reference exclusion, permutation bijectivity, mapped
set equality, and final definedness.

```
states:                    92
edges:                   6271
definition edges:          91
reference edges:         6180
identity references:         3
levels:                  1,3,6,12,16,54
validation:              passed
```

The miniature validates the format mechanics, but its edge distribution is not representative of
the full problem: shallow low-cost configurations have extremely symmetrical alternative insertion
paths and degree-sum filtering is weak there.  It should be used as an executable semantics test,
not as a compression estimate.

## 38. Exact degree-sum filter inflation

A C++ rescan of the compact unified catalog (no canonicalization) measured the simpler degree-sum
filter exactly.  It confirmed the candidate/legality counts independently:

```
scan states incl root:   1,147,086
candidate tests:       398,250,710
illegal:               312,700,181
legal:                  85,550,529
degree-sum exact edges: 15,214,695
degree-sum coarse edges: 28,207,233
```

Degree-sum exact edges by child level:

```
k1 2,288      k2 3,205     k3 5,819     k4 11,891
k5 31,471     k6 78,953    k7 249,753   k8 775,159
k9 1,283,581  k10 7,051,842  k11 5,720,733
```

Compared with 8,449,155 sig2 edges, exact degree-sum inflates the transition count by 1.80x.  Its
labeled-DAG decomposition would be:

```
definition edges:  7,256,375
reference edges:   7,958,320
reference share:      52.3%
```

Thus degree-sum is much easier to arithmeticize but substantially weaker as a compression filter.
This tradeoff is now quantitative rather than speculative.  A stronger but still arithmetic
invariant would be valuable.

## 39. Signature-compression frontier

Several exact deletion signatures were rescanned over the same unified catalog.  Counts are edges
(passing transitions), before labeled-DAG compression:

```
plain degree-sum:                         15,214,695
best linear degree+size weight:           12,662,046
quartic additive endpoint weight:         12,088,328
codeg multiset:                            8,807,234
(deg,codeg) pair multiset:                 8,699,183
lexicographic degree-sum then pair multiset: 8,817,315
full second-order sig2:                    8,449,155
theoretical minimum if strict/perfect:     7,256,375
```

Here `codeg[x]` is the sum, over lines incident to `x`, of the degrees of the other endpoints of
those lines.  The `(deg,codeg)` pair-multiset signature is therefore much simpler than full sig2,
which stores a nested multiset of coendpoint degrees separately for every incident line, yet it
loses only about 250k edges (3%).  It is a promising intermediate correctness/compression point.

Linear signatures of the form `sum endpoint degrees + w(size)` preserve the especially simple
constant-increment hitmax rule: adding a line raises an intersecting existing line's degree-sum by
exactly one and does not change its size.  A small grid over `w(4),w(5)` bottomed out near
12.662m edges, so this kernel-simple family cannot reach the 8–9m range.  Nonlinear additive
weights improve only to about 12.1m because their increment depends on the shared vertex degree.

The full sig2 transition distribution by child level is:

```
k1 2,288      k2 3,205      k3 5,042      k4 9,064
k5 19,176     k6 41,210     k7 130,559    k8 432,528
k9 718,811    k10 4,092,163 k11 2,995,109
```

and its reference-edge distribution is obtained by subtracting the state count at the same level:

```
k1 2,285   k2 3,193   k3 4,982   k4 8,779   k5 17,570  k6 32,544
k7 77,731  k8 169,494 k9 166,698 k10 444,376 k11 265,128
```

Although shallow levels have very high reference share, most reference payloads occur at levels
9–11.  At levels 10/11 the reference share is only about 11%/9% for sig2.  Since even an ideal
strict deletion order cannot go below one incoming edge per nonroot state, sig2 is already within
about 16% of the theoretical edge-count minimum.

## 40. Full labeled-DAG streams generated and validated

Two complete unified enumeration DAGs were generated externally with nauty canonical labels and
replayed without canonicalization.

Plain degree-sum DVFEC0003:

```
states 7,256,376
edges 15,214,695
D/R-id/R-perm = 7,256,375 / 2,621,476 / 5,336,844
raw 89,742,791 bytes; xz 28,406,848 bytes
stream replay VALID exact end alignment/levelcounts
```

Weighted `sumdeg+5*size` DVFEC0004:

```
states 7,256,376
edges 12,666,227
D/R-id/R-perm = 7,256,375 / 1,489,182 / 3,920,670
raw 56,340,537 bytes; xz 18,249,476 bytes
stream replay VALID exact end alignment/levelcounts
```

Both use first-discovery state order, implicit definitions, identity-reference compression and
u24/u56 reference payloads in the final weighted version.  Weighted DVFEC0004 is the preferred
mainline because kernel has already formalized the corresponding max-deletion theorem with clean
axioms.

Terminal coloring certificates were reindexed into each DVFEC row order.  For DVFEC0004 the sole
fallback row is terminal ordinal 53,403 and the reindexed certificate again validates all
7,157,240 dense rows.

## 41. Scan simplifications relevant to kernel bit-slicing

Candidate legality can be reduced to pair coverage: a candidate line is illegal exactly when one
of its internal vertex pairs is already covered by a parent big line.  Thus legality is
`pairmask(t) & coveredPairs = 0`, not a loop over existing lines.

The hit flag can be reduced to a union test: it is exactly whether the candidate intersects the
union of vertices belonging to parent lines attaining the maximum signature.  No per-max-line loop
is required.

For the weighted signature,

```
sig_child(t) = sum_{v in t} deg_parent(v) + 6*|t|
```

because every endpoint degree increases by one and the format uses `+5*|t|` in the signature.
These facts make fixed-candidate, multi-state bit-sliced validation much simpler than the nested
line scan suggests.

## 42. Non-invariant strict orders are not a valid compression shortcut

Label-dependent strict tie-breaks such as integer mask order can produce very low transition counts
in a naive scan, but they do not support the required `hstep` transport.  The abstract max-deletion
theorem itself does not need invariant deletion, yet the certificate scan is performed on one
representative labeling and must answer for every isomorphic labeling.  Therefore the effective
filter used for scan compression must be isomorphism-invariant unless additional transport evidence
is supplied.  This rules out simple mask-integer tie-breaks as a compression shortcut.

## 43. DVFC0006 qsig middle route: complete external closure prototype

A new exact-child-tied-max enumeration stream uses lexicographic key `(primary,qsec)`:

- `primary(u)=sum endpoint degrees+5|u|`
- `codeg(x)=sum over incident lines of sums of other endpoint degrees`
- `qsec(u)=sum endpoint codeg^2`

Validated stream facts:

```
states 7,256,376
edges 9,255,517
D/R-id/R-perm = 7,256,375 / 123,199 / 1,875,943
scanstates 1,147,086 candidates 398,250,710 legal 85,550,529
raw 28,384,608 bytes; xz -1 5.34 MB
validator VALID, about 5.5 s scalar C++
```

The terminal witness layer was regenerated directly on the qsig first-discovery representatives and row order. Result:

```
rows 7,157,240 valid 7,157,240 invalid 0 fallback_valid 4
```

Thus the old catalog/weighted-stream labeling mismatch does not apply to DVFC0006.

Lean components now compiled with only standard axioms:

- generalized exact-child invariant-signature deletion over any `LinearOrder`;
- permutation invariance of `qprimary`, `codeg`, `qsec`;
- concrete `qkey=toLex(qprimary,qsec)`;
- `qsig_exactchild_reach`, the reachability theorem conditional only on stream-validated `hstep`.

This is currently the strongest enumeration route: fewer edges and much smaller raw/xz certificate than weighted hitmax, while avoiding the expensive sorted-neighbourhood/hash computation of the refined route.

## 44. Line-splitting/well-founded extension warning

The proposed shortcut “super-family coloring induces original completion coloring” is mathematically false under ordinary line-coloring semantics. When a big line is split, its internal pair lines re-enter the completion and must receive colors; a coloring of the coarser super-family completion does not restrict to those missing blocks.

A direct test on actual terminal witnesses also refutes the stronger fixed-external-color splitting lemma. Example: qsig/weighted target row gi1967 contains triple mask4480 on vertices `{7,8,12}`. After removing that line while keeping every other block color fixed, endpoint available color sets are:

```
v7  {5,6,7,8,9,10,11,12}
v8  {5,9,12}
v12 {1,4,5}
```

Both internal pair lines `(7,12)` and `(8,12)` have only color 5 available in their endpoint intersections, but they intersect at vertex 12 and cannot share it. Therefore no fixed-external-color split exists for that witness. A version allowing global recoloring may still be true, but it is a nontrivial coloring theorem, not a monotonicity/restriction lemma.

Independent terminal counts:

```
all states: terminal 6,109,290, extendable 1,147,086
dense target rows: terminal 6,059,617, extendable 1,097,623
```

The often-quoted `6,109,290` includes 49,673 low-support/scaffold states and is not the dense-target terminal count.

## 45. Key-selection audit: pure qsec is smaller but not worth it

Because exact-child deletion completeness applies to any vertex-permutation-invariant key, pure `qsec` without the primary first component is mathematically valid. Measured exact transition counts:

```
weighted primary only       12,666,227
primary + endpoint deg^2    11,213,230
primary + qsec (DVFC0006)    9,255,517
pure qsec                    8,947,275
qsec then primary            8,928,743
codeg moment3                8,826,077
codeg moment4                8,782,365
full pair-vector reference   9,279,537
```

A complete pure-qsec stream was generated and validated: states unchanged, edges `8,947,275`, raw about 24 MB. However its validator must evaluate qsec for every legal candidate, raising scalar replay time to about 10.9 s. DVFC0006 uses the primary component as a cheap exact first-stage filter and replays in about 3.4 s using the parent-side incremental implementation. The 3.3% edge reduction is therefore not worth the roughly threefold scan cost. DVFC0006 remains the preferred kernel route.

A transposed bitplane prototype DVFL0006 was also exact-checked: raw `20,266,584` bytes versus `28,384,608` interleaved, with 2 type planes, 23 child planes and 52 permutation planes.

## 46. Final dense-H4 reduction compiled

`QSIGFinalReduction.lean` now compiles with only `[propext, Classical.choice, Quot.sound]`.  It closes the entire mathematical reduction chain and leaves exactly two executable-certificate obligations:

```
hscan : ∀ i B, SigGood qkey (states i) B →
  ∃ j π, states j = img π (insert B (states i))

hterm : ∀ i,
  6 ≤ #(states i) ∧ #(states i) ≤ 11 ∧ 12 ≤ support(states i) →
  TerminalCertificateColoring (states i)
```

The final theorem is:

```
finiteDenseH4_of_qsig_certificates : FiniteDenseH4
```

conditional only on those two interfaces.  This eliminates canonicalization, leaf insertion, line-splitting, weighted hitmax and all other mathematical dependencies from the remaining proof obligations.  The terminal greedy eligible-like coloring semantics was also bridged exactly to `biglineCompletion`/`CompletionColorable`.

## 47. Strong fixed-color line-splitting is false

Independent tests now agree with the main session's random-sample observation: keeping a super-family coloring fixed and only recoloring the internal pairs of a split big line fails in real terminal witnesses.  This route must not be used as an induction step.  The compiled final reduction above does not use it.
