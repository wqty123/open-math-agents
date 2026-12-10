# Lowclique 355 terminal witness/kernel audit (2026-12-11)

## Canonical data consistency

R1's normalized package was independently cross-checked here:

- `lowclique_roundrobin_normalized.jsonl`: 355 rows, 355 distinct canonical mask vectors.
- Categories: 149 order11 critical + 91 order10 critical + 1 order9 critical + 62 order11 one-triple extension + 52 order10 one-triple extension.
- The union of the 241 critical witness masks and the 114 canonical extension witness masks is exactly the 355 normalized rows: no overlap, no missing, no extras.
- `lowclique_oneTripleExtension_canonical_keys.txt` exactly matches the 114 canonical extension witness masks.
- `lowclique355_canonical_keys.txt` exactly matches all normalized row masks.

## Kernel certificates

- 241 critical rows are kernel-certified in `Order9RoundRobinCertificates.lean`, `Order10RoundRobinCertificates.lean`, and `Order11RoundRobinCertificates.lean`.
- 114 canonical one-extension rows are kernel-certified in `LowcliqueExtensionRoundRobinCertificates.lean`; independently recompiled here rc0. `lowcliqueExtension_all_termRowOK` uses `decide +kernel` and prints only `[propext]`; row soundness is within `[propext, Classical.choice, Quot.sound]`.
- `LowcliqueExtensionRoundRobinH4Interface.color_of_lowcliqueExtension_certified_row_reached` independently recompiled rc0/clean axioms, closing post-classification transport for extension rows.

## Status

The terminal constructive half for all 355 canonical lowclique rows is now kernel-checked and has upstream transport interfaces. Remaining gaps are canonical completeness/classification kernelization and the master upstream case split that maps an arbitrary terminal large-block family to one of these canonical row catalogs.

## Unified transport layer

`Lowclique355RoundRobinCertificates.lean` defines `IsLowclique355Row` as membership in one of the four already kernel-checked catalogs and proves `colored_of_mem_lowclique355Rows` rc0/clean. `Lowclique355RoundRobinH4Interface.color_of_lowclique355_certified_row_reached` gives one post-classification endpoint for all355 rows. Both independently compiled rc0 and print only `[propext, Classical.choice, Quot.sound]` for the endpoint.

## Unified/kernelized raw-to-canonical layer

R1's stronger unified artifact replaces the earlier composition-only layer:

- `Lowclique355RoundRobinCertificates.lowclique355_all_termRowOK`: one kernel-decided certificate for all355 canonical rows; independently recompiled here rc0, axiom output `[propext]`.
- `Lowclique355IsomorphismCertificates.lowclique355_all_isoRowOK`: kernel-decided raw-generator-to-canonical relabeling certificate; independently recompiled rc0, `[propext]`.
- External audit of `lowclique355_isomorphism_witnesses.jsonl`: 355/355 rows have valid permutations; applying `vertexPermutation` directly to raw masks exactly reproduces canonical masks in all cases; counts are 149/91/1 critical and 62/52 extension; canonical and raw vectors are each distinct.

Additional glue formalized independently in this session:

- `Lowclique355GeneratorIsomorphismJoin.lean` kernel-checks that every canonical target of the355 isomorphism rows is present in the355 round-robin rows, and exposes semantic membership. rc0; join certificate no axioms, semantic extraction `[propext, Quot.sound]`.
- `Lowclique355GeneratorRowH4Interface.color_of_lowclique355_generator_row_reached` composes raw-row reachability, isomorphism certificates, cross-catalog join, and round-robin transport. rc0, clean three axioms.

Thus upstream no longer needs canonical labels: it suffices to identify the large-block family with a raw forward-generator row up to vertex relabeling. The remaining proof obligation is completeness of the raw forward-generator terminal catalog, not canonicalization or terminal coloring.

## Forward-generator invariant formalization started

`CriticalGeneratorInvariants.replication_card_le_five_of_cliqueFree6` is now formalized and independently compiled rc0/clean: in a `K6`-free block-intersection graph, at most five blocks can pass through any ambient point. This is one of the explicit remaining proof obligations for kernelizing forward critical-core generation. Minimum degree at least five was already available generally as `E19CriticalSubgraph.degree_ge_of_isVertexCritical`.

The file now also formalizes the generator's degree-potential prune: `blockIntersectionDegree` is proved equal to the actual block-intersection-graph degree, and `five_le_prefix_degree_add_remaining_of_critical` shows that any critical completion `C` of a prefix `P` must satisfy `5 ≤ prefixDegree + (|C|-|P|)`. Thus a prefix violating that inequality cannot extend to a critical core. All four theorems compile rc0 with clean three axioms and no warnings.


## Proper-prefix colorability invariant

`CriticalGeneratorInvariants.colorable_finsetBlockIntersectionGraph_of_proper_subset_of_critical` is now formalized and independently compiled rc0/clean. It proves that every proper subfamily of a vertex-critical block core is five-colorable. This is the semantic soundness theorem behind the forward generator's strict-prefix colorability invariant, complementing the previously proved replication and degree-potential pruning invariants.


## Consolidated forward-prefix invariant

`CriticalGeneratorInvariants.forwardPrefixInvariant_of_proper_subset_critical` is now formalized and independently compiled rc0/clean. It packages linearity, target composition, cost ceiling, five-colorability, degree-potential, and replication≤5 into `ForwardPrefixInvariant`, and proves every proper subfamily of a vertex-critical target core satisfies all of them simultaneously.

Consequence for completeness: no special ordering of a final critical core is needed on the semantic side. Any enumeration order survives every one of these necessary pruning rules. Therefore the remaining generator-completeness burden is concentrated in exact layer merging/isomorphism transport, not in the soundness of these individual invariants.
