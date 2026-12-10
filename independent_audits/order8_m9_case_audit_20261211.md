# Independent audit: order-8 `m≥9` raw-minimum obstruction and unified case split

Date: 2026-12-11
Scope: R1's raw-minimum exact-cover semantic reflection, geometric glue, and unified support case split.

## Independent rebuild results

Compiled locally with `lake env lean`; all rc0.

- `ExactCoverTreeReflection`
- `Order8LowcliqueKernelCert`
- `Order8SemanticInstance`
- `Order8RawMinCost21Cert`
- `Order8RawMinSemantic`
- `Order8RawMinChooser`
- `Order8RawMinTreeReflection`
- `Order8CandidateReindexing`
- `Order8MaskReflection`
- `Order8ShapeReindexing`
- `Order8ShapeExactness`
- `Order8IncidenceReindexing`
- `Order8CompletionIntegration`
- `Order8Core21CompletionGlue`
- `Order8ExtraBlockCost`
- `Order8M9GeometricGlue`
- `Order8LowcliqueCaseSplit`

Important printed axioms:

- `Order8RawMinSemantic.no_completion_rawmin_cost21`: `[propext, Classical.choice, Quot.sound]`
- `Order8RawMinScan.rawmin_cost21_scan_valid`: `[propext]`
- `Order8LowcliqueCaseSplit.no_embedded_geometry_order8_of_full_support`: `[propext, Classical.choice, Quot.sound]`

## Semantic audit conclusions

### Raw-minimum oracle/reflection

No directional soundness flaw found.

- `chooseRawMin_lt_of_cov_ne_full` correctly carries `cov ≤ fullEdges`; this was the key invariant needed for sentinel reasoning.
- The oracle law only requires returning *some* uncovered edge. Raw-minimality is a search heuristic, not a logical correctness premise.
- `edgeSetOfMask` injectivity is restricted to masks bounded by `fullEdges`; the proof correctly uses bit-level equality outside the first 23 bits.
- The recursive validator reflection preserves the coverage-bound invariant through `lor_le_fullEdges_of_le`.
- The unshaped core21 problem avoids packed-shape carry obligations. Incidence exactness is instead supplied on the positive geometric side through row-indexed incidence reindexing.

### `m≥9` geometric glue

No hidden arithmetic inversion found.

- The strict embedding `Fin 8 → Fin m` plus `8<m` yields an index outside the embedded core.
- Every ambient block has size at least 3, so the extra block contributes pair-cost at least 2.
- The global cost cap 23 therefore correctly implies embedded-core pair-cost ≤21.
- The positive geometric construction builds a semantic core21 completion; the reflected raw-min tree excludes all such completions. This is the correct contradiction polarity.

### Unified support case split

The newer full-support interface is semantically correct.

- In the `m=8` branch, injective `Fin 8 → Fin 8` is surjective, so indexed core union equals full ambient union. `corePoints_eq_ambientPoints_of_injective_fin8` is the right support-transfer theorem.
- In the `8<m` branch, exact global support is irrelevant; extra-block cost already forces the impossible core21 completion.
- Therefore `no_embedded_geometry_order8_of_full_support` correctly exposes the final geometric interface.

## Remaining upstream obligations, not flaws in this theorem chain

1. Injective indexing: critical-core extraction must produce `embed : Fin 8 → Fin m` and `Function.Injective embed`.
2. Ambient indexing exactness: `A : Fin m → Finset α` must enumerate exactly the large blocks; otherwise `ambientPoints A` and global cost need not match the highclique family support/cost.
3. Case derivation: injectivity gives `8 ≤ m`, hence `m=8 ∨ 8<m`; this is currently an input rather than derived inside the case-split file.
4. Core linearity: pairwise intersections of embedded core blocks have cardinality ≤1.
5. Canonical order-8 alignment: nonempty core intersections must match the order-8 canonical adjacency mask exactly.
6. Ambient block sizes: all large blocks sizes 3..5.
7. Global pair-cost budget ≤23.
8. Exact global support: union of all ambient large blocks has cardinality 12 or 13.

Once those are instantiated, `no_embedded_geometry_order8_of_full_support` is a valid end-to-end contradiction theorem under standard axioms only.
