# Order-8 positive census closure audit (2026-12-11)

## Status

The order-8 lowclique positive-census chain is closed in this session up to the following theorem:

```lean
Order8PositiveVertexCriticalScanInterface.
  no_embedded_geometry_order8_of_vertexCritical_complementScanCertificate_positive_lower
```

It proves `False` from only the natural geometric/critical-core inputs:

- an injective embedding `embed : Fin 8 → Fin m`;
- linear intersections for the eight embedded core blocks;
- `IsVertexCritical (coreIntersectionGraph A embed) 5`;
- ambient block size lower bound `3 ≤ card`;
- global true pair-cost budget `≤ 23`;
- exact ambient support cardinality 12 or 13.

No scalar exceptional-shape chain, no manual scan mask, no separate complement-degree input, and no separate clique-free input remain. Clique-freeness is derived from vertex-criticality by `cliqueFree_six_of_isVertexCritical_five`.

## Independently compiled components

All final modules below compiled locally with `lake env lean` and printed only the official axioms
`[propext, Classical.choice, Quot.sound]` unless noted otherwise:

- `Order8LowcliqueOMAAdapter.lean` (finset-family/OMA-shaped large-block adapter)
- `Order8CriticalCoreExtraction.lean`
- `CriticalSubgraphIsoTransport.lean`
- `CriticalSmallOrder.lean` (order-6 critical core is complete/high-clique)
- `Order8PositiveVertexCriticalScanInterface.lean`
- `Order8PositiveComplementScanCompositionInterface.lean`
- `Order8GraphMaskRepresentation.lean`
- `Order8PositiveComplementScanInterface.lean`
- `Order8ComplementScanReflection.lean`
- `Order8ComplementScanComposition.lean`
- `Order8ComplementScanLightHeavyBridge.lean`
- `Order8PositiveCriticalCoreInstantiation.lean`

The scan kernel certificates are pure kernel certificates: all 74 `Order8ComplementScanShard*.lean`
files and `Order8ComplementScanPrefix.lean` independently compiled with rc0 in this session; shard/prefix
certificate theorems print only `[propext]`.

## Semantic closure steps audited

1. The monolithic scan tree was too large for direct kernel validation, but external audit validated
   the exact tree shape and outcomes. R1 then supplied exact-fuel sharded certificates.
2. External dispatcher audit checked all 74 shard `(fuel,decided,present)` states against the shard
   theorem statements and prefix state table. There were no mismatches.
3. Exact remaining fuel was verified as `29 - popcount(decided)` for every shard.
4. `Order8ComplementScanComposition.lean` recursively expands the enhanced prefix and dispatches to
   the 74 exact-fuel shard kernel theorems. It compiled independently rc0.
5. Light/heavy validator equivalence compiled rc0 after forcing recompilation of the exact-fuel
   `Order8ComplementScanLightCommon` (an earlier stale `.olean` initially caused a false mismatch).
6. Semantic reflection of invalid/independent/cover/canonical leaves is closed in
   `Order8ComplementScanReflection.lean`.
7. The invalid-leaf bridge is fully formalized: incident scan positions inject into graph neighbors,
   hence `degreeMask emask v ≤ graphOfMask.degree v`; pointwise adjacency equivalence transfers the
   ordinary complement degree cap to the scan-side cap.
8. `Order8GraphMaskRepresentation.lean` proves that every `SimpleGraph (Fin 8)` has a canonical
   28-bit edge-mask representation satisfying
   `(graphOfMask (maskOfGraph G)).Adj u v ↔ G.Adj u v` for all `u v`.
9. Therefore the final positive theorem no longer takes `full` or `hmask` as inputs.
10. Vertex-criticality supplies both non-5-colorability and complement degree at most 2 through the
    already compiled critical-graph bridge.
11. `CriticalSmallOrder.lean` proves that an order-6 5-vertex-critical core is complete, hence exactly
    the high-clique case rather than a lowclique case.
12. `Order8LowcliqueOMAAdapter.lean` canonically reindexes the upstream finset family's large
    blocks, proving the cost-sum and support-union reindexing equations. Upstream may now state
    linearity, cost and support directly over `L.filter (3≤card)`. The strong endpoint
    `false_of_largeFamily_order8_vertexCriticalBlockCore` now also accepts the critical core as a
    cardinality-eight finset of blocks with vertex-criticality measured in its own block
    intersection graph; no indexed graph-side core input remains. Generic critical-core extraction is
    also internal in `false_of_largeFamily_order8_noncolorable_of_criticalCard8`: upstream only needs
    non-5-colorability of the large-block intersection graph plus the case-analysis fact that every
    such critical core has order eight. A wrapper
    `..._chooseCost` accepts the upstream `Nat.choose 2 - 1` cost shape directly.
 11. `Order8LowcliqueH4Bridge` independently audited rc0/clean axioms: finite `Fin13` pair counting
    turns `55≤|L|` into cost≤23, support≥12 into support=12∨13, and bounds critical-core order to
    6–11; it correctly leaves only non-5-colorability and exact order classification exposed. The order-six
    case is now formally characterized: `pairwise_intersect_of_card6_isVertexCritical_finsetBlockGraph`
    proves the core is a pairwise-intersecting six-clique in exactly the highclique input shape. Order seven is now formally excluded by
    `not_isVertexCritical_five_fin7` in `CriticalSmallOrder` (pure graph-theoretic proof, rc0/clean
    axioms), replacing the previous external-enumeration-only status. `Order8LowcliqueH4Bridge`
    now transports this to finset-level card-seven block cores and refines the cost/order split to
    card6/8/9/10/11 via `critical_core_card_cases_of_largeCost23_no7`. A card-six
    core also forces every large block to size at most five by pure cost arithmetic;
    `Order6HighcliqueH4Interface` packages this into the exact highclique finite endpoint shape
    (rc0/clean axioms, with the highclique enumeration endpoint passed as an explicit hypothesis).
    For order11, R1's positive-realization audit is confirmed: exclusion is impossible, but the
    149 round-robin witnesses are now kernel-checked in `Order11RoundRobinCertificates.lean`
    (`decide +kernel`, rc0/clean axioms). Remaining there is canonical-classification/transport,
    not terminal coloring. R1's
    corrected existential order-eight interface is merged into the handoff: upstream should use
    `color_of_largeFamily_order8_existsCriticalCore_of_exactH4`, not the stronger legacy
    `∀ critical C, C.card=8` shape.
13. `Order8CriticalCoreExtraction.lean` now transports a cardinality-eight vertex-critical induced
    core of the ambient indexed intersection graph to the `Fin 8` core intersection graph. It also
    combines generic finite critical-subgraph extraction with a cardinality-eight critical-core
    side condition. The remaining upstream burden is therefore only the order/cost case analysis
    proving that the relevant critical core has order 8 (or supplying such a core directly), plus
    ambient linearity, lower block size, budget and support inputs.

## Caveats

- This is not yet the final upstream Erdos19 integration theorem: a caller still must construct the
  order-8 vertex-critical core (or exclude other critical-core orders), and provide the ambient
  geometric linear/budget/support hypotheses. Relabelling/embedding and `CliqueFree 6` are now
  derived internally.
- The handoff copy is a source artifact collection, not a Lake package; consume it by copying the
  files into the formal-conjectures source root or reproducing the import environment.
- The highclique proofcert lane was structurally audited separately; no semantic flaw was found in
  its census alias patch or finite tagged-union terminal packaging, but this session did not rebuild
  its full 1211-file import closure.
