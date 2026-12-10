# Independent audit: order-8 scalar weighted exact-cover route

Date: 2026-12-11
Auditor session: devin-237572031de2492e8aba2b6bb0fea562

## Local verification performed

- `Order8ScalarKernelCert.lean`: independent compile rc0. `scalar_order8_exception_tree_scans_valid` depends only on `[propext]`; node-count theorem is axiom-free.
- `ScalarExactCoverReflection.lean`: independent compile rc0. `capViableSound`, `completion_erase_step`, `treeSoundness`, and `no_completion_of_certifiedTree` all have axioms `[propext, Classical.choice, Quot.sound]`.
- Corrected `Order8ScalarSemanticInstance.lean`: independent compile rc0 after switching to the scalar-only framework. `scalarOrder8Problem` and `scalarOrder8ViableSound` are clean.
- The first attached scalar semantic instance did **not** compile against the packed/vector `ExactCoverTreeReflection.Problem`; that mismatch was real and is now fixed by the scalar-only framework.

## Weight/target alignment audit

Current scalar weights, in shape-type order `[aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb]`:

```text
[8128306, 17, 148, 3890452, 7586, 120227, 589, 2, 9]
```

Independent arithmetic confirms that the dot products with the six exceptional rows are exactly the certificate targets:

```text
[0,1,1,3,0,0,2,0,0] -> 11672699
[0,1,0,4,0,0,0,0,1] -> 15561834
[1,1,0,1,0,0,3,0,0] -> 12020542
[1,1,0,2,1,0,2,0,0] -> 15917991
[1,3,0,3,0,0,0,0,1] -> 19799722
[2,3,0,0,0,0,3,0,0] -> 16258430
```

Independent parsing of `candVertices` and `candScalarShape` confirms that every one of the 79 rows has the scalar weight assigned to its unique `(aCount,bCount)` shape key. No mismatches were found. Candidate frequency order is `[5,15,3,15,15,1,15,5,5]`; this is consistent with the geometrically constrained candidate table.

## Four requested audit questions

### 1. Is weighted equality as a necessary consequence of the aggregate count vector enough for contradiction?

Yes, directionally sound. If the exact nine-type count vector is `v`, then every geometric exact cover has weighted sum

```text
sum_C w(shapeKey C) = w · v = target_v
```

because `shapeKey` is a function and the nine types partition the rows. The scalar exact-cover completion is intentionally weaker than the original exact count/incidence completion: it forgets most arithmetic constraints. Therefore the set of scalar completions is a superset of the geometrically possible completions. If the certified scalar tree excludes every scalar completion, it certainly excludes every geometric completion.

No converse implication is needed. Positivity of the weights is not needed for this logical direction, although all current weights are positive.

### 2. Is scalar pruning sound for every partial-state Completion?

Yes. The generic `capViableSound` proof is correct. If `c ∈ T` and

```text
weightAcc + sum_T weight = target,
```

then `weight c` is one natural-number summand of `sum_T weight`; hence

```text
weightAcc + weight c ≤ target.
```

This uses only monotonicity/nonnegativity of natural-number addition. It applies at arbitrary partial states, not just leaves. The scalar `validTree` semantic layer then correctly:
- rejects a full-cover leaf exactly when its scalar weight equals target;
- accepts nonfull leaves only when the semantic option set is empty;
- recursively covers every semantic option at branching nodes.

The executable scalar validator is structurally compatible with this semantics: it uses the first missing edge, filters rows containing that edge and disjoint from the covered mask, applies exactly the scalar cap, and requires exact child-key equality (stronger than the semantic coverage requirement).

### 3. What exact geometric aggregate glue interfaces must be exposed?

The old packed incidence/cost glue is not needed for scalar completion. The required interfaces are narrower:

1. Row-index conversion and edge semantics, already present in `Order8RowIntegration`:
   - `rowIndexedFamily`
   - `rowIndexed_biUnion_edgeSet_eq_univ`
   - `rowIndexed_pairwise_disjoint_edgeSet`
   These can be reused because scalar `edgeSet` is the same `edgeSetOfMask candEdges` function.

2. **Missing scalar row-weight reflection**. `candidate_row_exists_of_finset` currently returns only `candVertices/candEdges/candIncAdd/candShapeAdd`; it does not return `candScalarShape`. A new theorem is needed of the form:

```lean
candScalarShape.getD (rowOfClique C ...).val 0 = scalarWeightOfShapeKey (shapeKey C)
```

or equivalently a mask-level theorem:

```lean
candScalarShape.getD r 0 = scalarWeightOfShapeIndex (shapeIndexOf vm)
```

under the same clique/size side conditions.

3. Finite fiber-sum theorem:

```lean
∑ C ∈ F, scalarWeightOfShapeKey (shapeKey C)
  = 8128306 * countAA F + 17 * countAB F + 148 * countBB F
    + 3890452 * countAAB F + 7586 * countABB F + 120227 * countBBB F
    + 589 * countAABB F + 2 * countABBB F + 9 * countAABBB F
```

4. Six target evaluations: if the count vector is exceptional row i, the above dot product equals `scalarTargeti`.

5. Row-indexed scalar completion constructor for each exceptional case, using only:
   - `ExactCover graphEdges F`
   - clique/size 2..5 hypotheses
   - the nine count equalities for that row
   - scalar weight reflection/fiber sum

   It must not need `incidenceAt≤5` or `incCost≤23`; those are packed-framework artifacts.

6. Six final `no_scalar_rowIndexed_completion_targeti` theorems obtained from certified scalar trees.

### 4. How does scalar exact-cover exclusion connect back to the 355 lowclique geometric cases?

The scalar route should replace the packed exact-cover obstruction inside the exact-support (`m=8`) branch. Concretely, build a scalar analogue of:

```lean
no_pointCliqueCover_of_exact_support
```

using the same geometric inputs:
- linearity;
- canonical adjacency alignment;
- block sizes 3..5;
- pair-cost budget≤23;
- exact support 12 or 13.

The existing geometric profile still derives exceptional aggregate membership from support/cost arithmetic. After that, scalar completion uses only the count vector; incidence-cost glue is unnecessary.

Then substitute this scalar exact-support obstruction into:

```lean
no_embedded_geometry_order8_of_relabelled_alignment_full
```

The `8<m` branch remains the separate raw-min cost21 obstruction. The 355 lowclique rows do not need 355 individual exact-cover scans: each row only has to instantiate the embedded geometry inputs, especially the relabelled canonical adjacency alignment.

## Remaining integration gaps / caveats

- The scalar kernel scan and recursive semantic reflection are independently verified. `Order8ScalarRecursiveReflection.lean` compiles rc0 locally; all six `no_completion_scalarTree0..5` theorems have clean axioms `[propext, Classical.choice, Quot.sound]`, and the six exec-valid leaf theorems have `[propext]`. Thus end-to-end scalar exact-cover exclusion is closed. Geometric weighted-sum glue has also been supplied and independently verified: `Order8ScalarWeightReflection`, `Order8ScalarShapeReindexing`, `Order8ScalarCompletionIntegration`, `Order8ScalarExactSupportObstruction`, and `Order8ScalarLowcliqueCaseSplit` all compile rc0 locally. The final scalar-route `no_embedded_geometry_order8_of_relabelled_alignment_full` has clean axioms `[propext, Classical.choice, Quot.sound]`. The erroneous standalone `Order8ScalarGeometricBridge.lean` does not compile (`unknown scalarOrder8Problem`, `sorryAx` in its completion theorem) and must not be used; it is superseded by the rowIndexed scalar-only chain.
- `candScalarShape` reflection is currently verified externally but not exposed as a Lean theorem. This is the main new geometric-glue obligation.
- The scalar-only semantic instance is now correct, but it must not be merged back into the packed `shapeVec/auxVec` framework.
- Canonical adjacency alignment remains the dominant upstream gap for the 355 cases. Independent external census evidence supports the finite uniqueness route: among exactly-23-edge 8-vertex graphs satisfying min-degree≥5/no-K6/not-5-colorable/vertex-critical, there are exactly 672 labeled graphs, all isomorphic to `C5 join K3`; `8!/60=672`. This is computational evidence, not yet a Lean certificate.


## Follow-up verification of full scalar chain

Independent compile results after the missing dependencies were supplied:

- `Order8ScalarWeightReflection.lean`: rc0; row-level `candScalarShape` reflection is correct.
- `Order8ScalarShapeReindexing.lean`: rc0; fiber polynomial and six target instantiations are correct.
- `Order8ScalarRecursiveReflection.lean`: rc0; all six scalar tree exclusions clean.
- `Order8ScalarCompletionIntegration.lean`: rc0; `rowIndexed_scalar_completion` and unified exceptional exclusion clean.
- `Order8ScalarExactSupportObstruction.lean`: rc0; exact-support obstruction clean.
- `Order8ScalarLowcliqueCaseSplit.lean`: rc0; final relabelled full obstruction clean.

Semantic audit conclusion: the scalar lowclique indexed-core obstruction is closed modulo its explicit geometric inputs. It no longer depends on packed incidence viability. The edgeSet transport through `rowIndexedFamily` is sound because packed and scalar problems use the same `edgeSetOfMask candEdges`; the target argument does not affect edge sets.

The dominant remaining upstream burden is instantiation of the geometric inputs for the 355 cases, especially canonical adjacency alignment.

## Complement-matching route for canonical alignment

Independent structural analysis suggests a much simpler canonical-graph proof. Let `G` be the order-8 intersection graph with exactly23 edges, minimum degree at least5, and no 5-coloring. Let `H` be its complement. Then `H` has exactly5 edges and maximum degree at most2.

A 5-coloring of `G` is a cover of the vertices of `H` by at most five cliques. If `H` contains a triangle, that triangle is a whole component; using it as one clique and any one remaining edge as another clique covers enough vertices to give a 5-clique-cover, so `G` is 5-colorable. Hence a non-5-colorable `G` forces `H` triangle-free.

When `H` is triangle-free, its cliques have size at most2. A 5-coloring of `G` is then exactly a matching of size3 in `H` (three matched pairs plus two singleton color classes). Thus non-5-colorability forces maximum degree≤2, triangle-free, and matching number≤2.

Classifying the nine possible component signatures of an 8-vertex, 5-edge, max-degree-2 graph shows that the unique triangle-free signature with matching number≤2 is `C5 + 3K1`. Therefore `H` is a 5-cycle plus three isolates, and `G` is canonically `complement(C5)` joined to `K3`, i.e. the target order-8 graph up to permutation. External enumeration confirms 672 labeled instances, matching `8!/60`.

Consequence: canonical alignment may not need vertex-criticality, K6-freeness, or a general coloring certificate. It may suffice to formalize a small complement matching/component argument. The only required upstream graph properties are exactly23 edges, minimum degree≥5, and non-5-colorability.

## Size-five interface caveat for geometric instantiation

A newly circulated `false_of_pointCliqueCover_geometry` must not be treated as directly instantiated by the 355-case context. Its `hcost` uses the truncated executable `costOf` (`2,5,9` for sizes 3/4/5 and also 9 above 5), so it cannot by itself exclude block sizes 6 or 7. The explicit `hsize` upper bound is therefore a real interface obligation.

The obligation is nevertheless purely arithmetic if the upstream budget is the true geometric pair-cost `n*(n-1)/2-1`: with eight core blocks each of size at least3 and total pair-cost at most23, no block can have size6 or more. A size6 block costs14 and the other seven cost at least2 each, forcing total cost at least28. This core implication is independently formalized in `Order8LargeBlockCost.lean` (`block_card_le_five_of_cost23`, rc0, clean axioms). The translation is now also formalized in the same file as `size35_and_truncated_cost_le23_of_pair_cost23`: true pair-cost budget 23 yields both the size range and the truncated-cost budget. `ambient_block_card_le_five_of_cost23` extends the exclusion to every ambient large block when the eight core blocks embed injectively in that family, so the size-five obligation is closed for both core-only and ambient-family interfaces.

The same attached scalar-contradiction chain remains an obsolete packed-state branch and does not compile against the scalar-only framework; it must not be used as final evidence.

## Lower-size adapter audit

R1's `Order8ScalarLowerSizeAdapter.lean` and `Order8ScalarCriticalOutcomeLowerAdapter.lean` independently compile rc0 with clean axioms. Their ambient size-cap argument is sound: under all-large (`size≥3`) ambient blocks, at least eight blocks, and true pair-cost budget at most23, any size6 block forces total cost at least28. No hidden geometric or injective-core assumption is introduced beyond the already explicit embedding used to infer `8≤m`. The critical-outcome lower wrapper preserves the three-way census interface exactly and removes the former size≤5 input obligation.

## Positive exact-cover scan and cost-slack route (2026-12-11)

- `Order8PositiveExactCoverScan.lean` independently recompiled rc0; `positive_tree_valid` axioms `[propext]` only.
- Validator audit found no soundness flaw in the scan logic: `edgeCandLists` exactly matches the rows containing each edge, `candIncVec` exactly matches candidate vertex incidence increments, uncovered-edge orientation is correct, child-key equality enforces all viable rows, and dead leaves are unreachable for any exact cover.
- Partial cost-after-candidate pruning is sound because vertex incidences and `costNib` are monotone: once the partial incidence cost exceeds 23 no completion can return to cost at most 23.
- Independent external enumeration reproduced the classification premise: among 7,737 exact covers, exactly 60 have final `lcost≤23`; these split as 30 `(cost,support)=(23,10)` and 30 `(22,11)`.
- `Order8CostSlackSupport.lean` now proves rc0/axioms-three that slack `23-incCost≤1` forces summed block sizes to the incidence-minimal baseline and hence exact core-support equality.
- `Order8PositiveScanArithmetic.lean` proves rc0/axioms-three that `incSupportVec q xs` equals the geometric baseline expression, and gives `false_of_core_support12or13_positive_leaf` directly from high-cost/low-support positive leaves.
- Remaining positive-scan gap is semantic tree reflection: mapping every geometric exact point-clique cover to a root-leaf path and identifying scan `q/xs` with cover cardinality and `incidenceList`.

## Critical minimum degree bridge

- `Order8CriticalGraphBridge.lean` now includes `five_le_degree_of_isVertexCritical_five`, rc0 and axioms `[propext, Classical.choice, Quot.sound]`.
- This is the standard unused-color reinsertion proof: a degree-at-most-four vertex could be added back to a five-coloring of its deletion, contradicting non-five-colorability.
- The theorem closes the upstream bridge from 5-vertex-criticality to complement maximum degree at most two for the census scan.
- `Order8CostSlackExtraBlocks.lean` closes the extra-large-block half of the cost-slack argument, rc0/axioms-three: core incidence cost at least 22 plus global true-pair-cost at most 23 leaves no slack for any ambient block outside the embedded core eight, since such a block costs at least 2. Consequently `m=8` exactly.
- `Order8PositiveScanArithmetic.lean` now also includes candidate edge nonemptiness, vector/cost monotonicity for viability reflection, and a lower-size-only positive-leaf contradiction.

## Positive scan geometric closure (2026-12-11)

- `Order8PositiveScanReflection.lean` independently recompiled rc0; row-level semantic reflection audited with no soundness flaw found in full-cover emptiness, child-key extraction, or erase-step conservation.
- `Order8PositiveRowMapping.lean` closes row/geometric reindexing: row incidence vector equals `incidenceList(pointCliqueCover B)` and row-indexed cover cardinality is preserved.
- `Order8PositiveGeometricInstantiation.lean` closes the geometric root `RowCompletion` and the final positive exact-support obstruction. In particular `no_pointCliqueCover_of_exact_support_positive_scan_lower` proves false from canonical adjacency, linearity, lower block size at least three, true pair-cost at most 23, and exact core support 12/13.
- All these capstones independently compile rc0 with axioms `[propext, Classical.choice, Quot.sound]`; no `sorry` or native-code axiom appears.
- Consequence: the six-way scalar exceptional arithmetic route is now a backup, not the main order-8 lowclique route. Remaining lowclique work is canonical critical-core alignment/census scanning plus ambient/family packaging.
