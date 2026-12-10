# Independent audit: order-8 critical graph census and certificate design

Date: 2026-12-11

## Verified existing artifacts

`Order8CriticalGraphBridge.lean` and `Order8CriticalGraphCensus.lean` compile independently with rc0. Printed axioms are clean (`propext`, `Classical.choice`, `Quot.sound`; the purely computational profile theorem uses only `propext`).

No arithmetic hole was found in `raw_component_census_unique`: for connected max-degree-two components, the path/cycle clique-cover and independence formulas are correct, and total size 8 + clique-cover sum 6 + independence sum at most 5 indeed leaves only `C5 + 3K1`.

## Important correction to an earlier suggestion

The complement-matching shortcut using exactly 23 primal edges is conditional on already knowing that edge count. In the natural critical-core interface, 23 edges are part of the desired canonical conclusion, not an available input. Therefore that shortcut must not replace the broader critical-graph census unless edge count 23 is independently established upstream.

## Independent finite census

Externally enumerated all complement graphs on 8 vertices with maximum degree at most 2:

| complement edges | labeled maxdeg≤2 graphs |
|---:|---:|
| 0 | 1 |
| 1 | 28 |
| 2 | 378 |
| 3 | 2,996 |
| 4 | 14,315 |
| 5 | 39,732 |
| 6 | 57,526 |
| 7 | 33,736 |
| 8 | 3,507 |
| total | 152,219 |

Using exact component formulas for clique cover and independence number:

- canonical `C5+3K1` labelings: 672
- noncanonical graphs always have at least one explicit obstruction witness
- graphs with independence number at least 6: 9,073
- graphs with clique cover number at most 5: 142,474
- overlap of those two classes: 0
- noncanonical graphs with neither witness: 0

Thus the finite critical-graph scan can be only 152,219 cases, far below a full coloring/criticality census.

## Recommended certificate shape

The scan does not need to formalize connected-component decomposition or additive clique-cover/independence numbers in Mathlib. It can instead verify a witness dichotomy:

For every max-degree-two complement graph `H`, either `H` is canonical `C5+3K1`, or at least one of the following explicit witnesses exists:

1. a six-vertex independent-set bitmask in `H`, which semantically reflects to a primal `K6`; or
2. five clique bitmasks in `H` covering all eight vertices, which semantically reflect to a primal 5-coloring.

The upstream critical-core assumptions exclude both witness types (no primal `K6`, and not primal 5-colorable), leaving canonical `C5+3K1`. This avoids the difficult graph-to-raw-component bridge entirely. The remaining certificate-specific semantic obligations are small:

- reflect a complement independent 6-set as a primal clique;
- reflect a complement 5-clique-cover as a primal coloring;
- extract a permutation isomorphism from the canonical labeled mask outcome.

## Obsolete scalar artifacts

The separately circulated `Order8ScalarTreeReflection.lean`, `Order8ScalarGeometricBridge.lean`, and `Order8ScalarGeometricContradiction.lean` are an obsolete packed-state branch. Independent compilation fails because `Order8ScalarExecutableReflection` is missing and `scalarOrder8Problem` is unknown in the bridge; `completion_candidateCover_empty` prints `sorryAx`. They must not be used as evidence. The correct scalar baseline is the scalar-only rowIndexed chain already audited in `order8_scalar_route_audit_20261211.md`.

## Follow-up interface verification

The following artifacts now compile independently with clean axioms:

- `Order8ComplementCliqueCover.lean`: exact `Colorable k ↔ IndexedCliqueCover Gᶜ k` duality.
- `Order8CanonicalComplementAlignment.lean`: labelled `C5+3K1` decomposition implies canonical lowclique adjacency.
- `Order8ScalarCriticalCoreInstantiation.lean`: geometric critical-core obstruction from either a decomposition or directly from a permutation-level canonical-complement isomorphism.
- `Order8CanonicalDecompositionFromPerm.lean`: permutation-level canonical mask isomorphism converted to a labelled decomposition.
- `Order8ComplementWitnessReflection.lean`: complement independent-six reflected as primal `K6`; complement five-clique-cover reflected as primal five-coloring.
- `Order8ComplementCensusOutcome.lean`: exact three-way scan-target interface.
- `Order8ScalarCriticalOutcomeInstantiation.lean`: final geometric contradiction from geometric facts plus no-`K6`, non-five-colorability, and a three-way census outcome.

No permutation-direction or complement-polarity inversion was found. `coreIntersectionGraph` includes the distinctness conjunct in adjacency, and the wrapper correctly strips it when transporting to the exact-cover alignment.

The scan target can therefore be exactly: given the complement of `coreIntersectionGraph A embed`, produce either an independent-six witness, a five-clique-cover witness, or a canonical permutation witness. A raw unrestricted degree-cap-two edge-decision tree has 610,275 nodes and 152,219 leaves. Reachable DP states indexed by edge position plus degree vector number 31,131, so a memoized/dynamic certificate may be substantially smaller if kernel cost is an issue.

## Pruned scan replication and normalized cover witnesses

Independently replicated the recursive pruning prototype using lexicographic edge order. The result agrees exactly:

- 74,547 nodes
- 29,875 leaves
- 672 canonical leaves
- 6,821 independent-six leaves
- 22,382 cover-five leaves
- zero bad leaves

The early-stopping rules are monotone in the correct direction:

- a clique cover witness depends only on edges fixed present and remains valid under future edge insertions;
- an independent-six witness is sound once all fifteen internal pair positions are already decided and none is present.

The canonical leaf degree-profile test is sufficient: five degree-two vertices plus three degree-zero vertices mean the nonisolated part is a simple 2-regular graph on five vertices, necessarily a single 5-cycle.

A further useful simplification emerged. In any max-degree-two graph, cliques have size at most three. A cover of eight vertices by at most five cliques exists iff either:

1. there is a matching of size three; or
2. there is a triangle plus a vertex-disjoint edge.

This was checked against all 46 possible path/cycle component profiles and exactly agrees with clique-cover number at most five. Consequently cover-five certificate leaves can be normalized to either three disjoint edges plus two singleton cliques, or one triangle plus one disjoint edge plus three singleton cliques. The scan does not need arbitrary overlapping five-clique witnesses.

## Adaptive scan compression and normalized-cover reflection

The fixed-order 74,547-node pruning tree is semantically sound in design, but not optimal. Allowing each node to choose its next undecided edge adaptively reduces the externally replicated tree to about 29–33k nodes with simple heuristics; a small grid search found 28,572 nodes / 11,873 leaves (canonical leaves remain 672, bad0). Dynamic ordering is complete because every root-to-leaf path still decides every edge position; certificate nodes merely need to store their selected edge index.

`Order8CoverWitnessReflection.lean` now closes the semantic gap from normalized cover witnesses to `CriticalComplementOutcome.cover5`: either three disjoint edges or triangle-plus-disjoint-edge, each packaged by a permutation, yields an indexed five-clique cover. It compiles rc0 with clean axioms. Thus scan leaves can use compact permutation+kind encodings rather than explicit Finset covers.

`Order8IndependentWitnessReflection.lean` independently compiles rc0 with clean axioms. It reflects a compact injective `Fin6→Fin8` independent witness directly into `CriticalComplementOutcome.independent6`, so independent leaves can be encoded by six vertex labels plus their fifteen absent-edge checks.

## Bitmask reflection audit

`Order8ComplementBitmaskReflection.lean` independently compiles rc0. Audit found no inversion or missing constraint in the first reflection layer: the 28 lexicographic upper-triangular positions are complete; independent and clique validators correctly quantify over internal endpoint positions; the five-cover validator enforces length5, clique validity, and vertex coverage; the packed permutation validator enforces eight distinct digits below8, hence injectivity/permutation; canonical isomorphism validation checks every unordered pair in both directions through mask equality. Bits outside positions0..27 are ignored by `graphOfMask` and therefore harmless. The explicit five-mask cover witness is correct but less compact than the normalized matching/triangle-plus-edge reflection.

## Positive critical-core downstream wrapper (2026-12-11)

- `Order8PositiveCriticalCoreInstantiation.lean` independently compiles rc0 with clean axioms.
- It connects a three-way complement census outcome, canonical permutation, or labelled `C5+3K1` decomposition directly to the positive exact-cover lowclique obstruction, bypassing scalar exceptional arithmetic.
- It also includes `complement_degree_le_two_of_vertexCritical_five` and `no_embedded_geometry_order8_of_vertexCritical_outcome_positive_lower`.
- Remaining scan-specific obligation is only the kernelized maxdeg≤2 complement decision tree and its semantic reflection.

## External audit of first complement scan certificate (2026-12-11)

- Parsed the 715KB `Order8ComplementScanCert.lean` tree independently: 36,035 nodes and 18,018 leaves, matching reported counts (independent 3,513; cover 7,680; canonical 672; invalid 6,153).
- Reimplemented the executable validator in Python: root validation is true.
- Enumerated all 152,219 max-degree-at-most-two 8-vertex bitmasks externally and simulated the adaptive tree. Outcomes: 9,073 independent-six, 142,474 five-cover, 672 canonical, zero invalid, zero bad leaves.
- Therefore the logical tree is very likely correct; the observed Lean failure is a nested-constructor kernel/elaboration memory problem, not evidence of a logical false leaf. Single-file kernel validation should not be rerun; use a depth-limited forest or flat/sharded certificate.

## Sharded kernel certificate audit (2026-12-11)

- Independent recompilation spot checks passed rc0 for `Order8ComplementScanLightCommon`, `Order8ComplementScanPrefix`, and the largest sampled shards 11/61/73. Shard theorem axioms were only `[propext]`.
- External prefix audit parsed all 74 shard leaves and 8 terminal cover leaves. Every shard index 0..73 occurs exactly once, and every reached `(decided,present)` state exactly matches `complementScanShardStates`; there are no missing or mismatched states.
- Therefore the shard decomposition itself is externally consistent. Remaining formal work is not tree correctness but composition/reflection: aggregate shard theorems, light↔graph bitmask equivalence, and the graph-degree to `degreeMask` bridge.
