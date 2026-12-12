# Erdos19 R2.H2 handoff index

Current branch head: see git log. This file indexes the most reusable recent artifacts and the remaining trusted gaps.


## Dense qsig finite-certificate route (2026-12-12, current preferred dense route)

- `independent_audits/DVFC0006_qsig_spec.md`: frozen parent-major byte-level enumeration certificate format. Exact-child lexicographic qsig key, first-discovery implicit definitions, identity-reference omission. Full stream externally validated: 7,256,376 states, 9,255,517 edges, raw 28,384,608 bytes, xz about 5.34 MB.
- `independent_audits/DVCM0006_qsig_candidate_major.md`: candidate-major kernel implementation branch with identical states/edges, scan histogram, exact arithmetic bounds, and filter selectivity. This is the preferred bit-slicing order; parent-major remains the semantic anchor.
- `independent_audits/D13MP002_qsig_cyclic_spec.md`: preferred strict-cyclic terminal certificate. Every 7,157,240 dense target row is valid with empty override list; the certificate stores only a fixed permutation table plus one permutation index per row, and colors are recomputed by input-order first-fit. Independently validated in both parent-major and candidate-major alignments.
- `independent_audits/CyclicTerminalOracle.lean`: compilable scalar Lean specification of the input-order cyclic oracle; `cyclicOracle_sound` has only standard axioms.
- `independent_audits/D13GQSIG0006_spec.md`: older generic terminal greedy/fallback certificate, retained as a backup but superseded by D13MP002.
- `independent_audits/QSIGFinalReduction.lean`: final compiled reduction. `finiteDenseH4_of_qsig_certificates` is rc0 with only `[propext, Classical.choice, Quot.sound]`. The dense branch is reduced exactly to executable extraction of enumeration `hscan` and terminal `hterm`.
- `independent_audits/QSIGDVFECCorrectness.lean`: enumeration-only reduction conditional on `hscan`.
- `independent_audits/QSIGIncremental.lean`: parent-side incremental qsig arithmetic used by optimized validators, compiled with clean axioms.
- `independent_audits/validate_dvfec0006_incdirect.cpp`: fastest independent scalar replay, using parent-side incremental exact qsig arithmetic in about 3.4 s.
- Important negative result: fixed-external-color line splitting is false; do not use it as an induction lemma. Terminal-only line-splitting is optional compression only, not a critical-path dependency.

## Lowclique terminal/completeness chain

- `Lowclique355RoundRobinCertificates.lean`: unified kernel certificates for all 355 terminal rows.
- `Lowclique355RoundRobinH4Interface.lean`: single endpoint mapping any certified canonical row hit to a full 13-coloring.
- `Lowclique355IsomorphismCertificates.lean`: kernel-checkable raw-generator→canonical-row vertex permutations.
- `Lowclique355GeneratorIsomorphismJoin.lean` and `Lowclique355GeneratorRowH4Interface.lean`: transport from a raw generator row hit to the unified coloring endpoint.
- `CriticalGeneratorInvariants.lean`: semantic pruning soundness for critical-core generation: proper-prefix colorability, degree potential, replication, consolidated forward invariant, and cost slack.
- `GeneratorRelabelingInvariants.lean`: vertex-relabeling transport of the full forward invariant, including clique-freeness.
- `independent_audits/forward_layer_closure_analysis_20261211.md`: proof-shape and implementation audit. Exact-isomorphism merge and the extension loop have no hidden ordering or hash-collision gap; remaining completeness burden is kernel/certified execution of pruning and layer generation.

## High-pair / colorable lane case split

- `LowcliqueColorableMasterSplit.lean`: general-k chromatic refinement. Correct direction: any proper k-coloring plus H4-negative gives a vertex with `13 ≤ k + pairDeg`.
- `LowcliqueHighPairLocalCases.lean`: exact local cases. Pair degree values are restricted to 12/10/9/8 with corresponding large-block replication structure.
- `LowcliqueCriticalOrHighPairDichotomy.lean`: master exact-H4 split into critical core orders 6/8/9/10/11 or peeled high-pair lane.
- Important correction: `cost≤23` does not eliminate support-13 r2/p8. Support-13 can be a boundary 5-chromatic large-graph plus pair-extension problem.

## Support-12 / Hindman route

- `LowcliqueOnePointExtension.lean`: support-12 implies existence of an r0 pair-degree-12 vertex; r0 blocks through that vertex are automatically star pairs; also contains the correct full-linear-space missing-color one-point constructor.
- `HindmanSplitColoring.lean`: complete Hindman color-shifting one-point extension. Given a proper split coloring of the residual space, it produces a proper split coloring of the extended family.
- `CyclicPairColoringBackbone.lean`: reusable arithmetic backbone for cyclic pair colorings, including 12-point splitness and 13-point injective missing loop colors.
- `LowcliqueCyclicRoundRobinGlue.lean`: exact fixed-backbone cyclic-safety glue. This is only conditional glue; safe large-block colors are not shown to exist.
- `independent_audits/highpair_roundrobin_hall_analysis_20261211.md`: current audit, proposed compact split-certificate format, and warnings.

### Remaining support-12 trusted gap

Exactly one mathematical/computational gap remains for the Hindman route: produce/certify initial proper split colorings for the relevant residual reduced 12-point spaces, with completeness of the corresponding large-family census. The Hindman extension mechanism itself is formalized.

A proposed compact certificate row is:

- canonical large-block masks;
- vertex permutation giving the split labeling;
- one 4-bit color for every completion line in deterministic order.

Properness should be checked as “every color class is a matching”; splitness is pointwise Low/High.

## Current sharpened architecture (latest)

- `FiniteH4SupportSplitSharpened.lean`: independently audited rc0/three-axiom master split. Support12 goes entirely to Hindman; support13 pairwise-six cores go to highclique; support13 five-colorable peeled cases go to high-pair; non-five-colorable order9/10/11 cases go to lowclique forward completeness.
- `FiniteH4SupportSplitHighclique12.lean`: refined support12 split. Pairwise-six support12 families can use the original T-general highclique endpoint; Hindman is only needed for the no-pairwise-six-core remainder. This fixes the highclique9319 coverage mismatch.
- `HighPairSupport13CaseArchitecture.lean`: high-pair endpoint decomposes into an r1 enlarged-Hindman endpoint and an r2 exact-five certificate endpoint; it instantiates both original and sharpened endpoint shapes.
- `ExactFivePairCertificateGlue.lean`: verified semantic glue from fixed large five-coloring + proper pair-edge thirteen-coloring with mixed endpoint avoidance to the endpoint's subtype proper coloring.
- `ExactFiveCertificateCompute.lean` and `ExactFiveCertificateSoundness.lean`: computational exact-five payload checker plus verified soundness into `ExactFivePairCertificateGlue`; once the target family equals the payload completion family, the endpoint subtype coloring is already formally obtained.
- `SplitCertificateCompute.lean`, `SplitCertificateSoundness.lean`, `SplitCertificateNatTransport.lean`, `HindmanSupport12CertificateGlue.lean`: row-linked split-certificate format, soundness, positive-natural transport, and abstract Hindman certificate glue.
- `HindmanFin13ImageTransport.lean`, `HindmanStarPairTransport.lean`, `HindmanResidualImageTransport.lean`: palette-bounded pullback to Fin13, missing-vertex star-pair construction, and packaged one-row residual-image transport.
- `LinearSpacePuncturedCompletion.lean`: geometric theorem that deleting a large-support-missing vertex leaves exactly large blocks plus punctured uncovered pairs.
- `CompletionMapCommute.lean`: completion commutes with injective finite vertex embeddings; use the finite `Fin 12` intermediate, not `ℕ` directly.

## Remaining trusted gaps, in dependency order

1. Highclique exact adapter: the packaged theorem interface matches the master endpoint exactly, but the exact new `E19m/HighcliqueEndpointAdapter.lean` file was unavailable to this audit session. Required final check is only compile plus `#print axioms`; no mathematical mismatch is currently visible.
2. Support12 Hindman census/completeness: cover the **no-pairwise-six-core support12 remainder** (after the refined `FiniteH4SupportSplitHighclique12` split), not merely highclique TermC*T12 rows or the 215 lowclique rows.
3. Support12 representation transport: prove the finite certificate representation lemma `completionIn univ (blocks.toFinset.image (decode 12)) = completionFamily 12 blocks`, connect packed-permutation row identity through the punctured-support/`Fin12` equivalence, then instantiate the already packaged Hindman transport chain.
4. Support13 r1: generalized distinguished/shift-free split certificates plus an analogous transport layer, then enlarged-Hindman extension.
5. Support13 r2: packed exact-five payload format, row identity/completeness for the 35,214 emitted rows, and kernel-feasible evaluation. Abstract checker soundness is already closed.
6. Lowclique forward completeness: kernel/certified execution of pruning and layer generation remains open; implementation-level audits found no hidden ordering/hash-collision gap.

## Explicit warnings / retracted routes

- Do not use minimal-subcover monotonicity. It is false that `completion(H) ⊆ completion(H0)` for `H0⊆H`; extra large blocks are not lines of the smaller completion.
- Fixed cyclic backbone alone does not solve large-block assignment. Most random triples/quadruples have no safe fixed cyclic color, and split solvers generally adjust pair colors.
- The pair-edge slack arithmetic theorem is correct arithmetic but is not the standard greedy list-edge-coloring inequality.
- `hnot5` is not derivable from raw H4.
- The high-pair five-colorable lane is not a small finite residue: a restricted STS subclass already has at least 95,142 distinct vertex-isomorphism classes.

## Highclique kernel lane

The kernel/proofcert session reports the highclique lane locally closed with rooted classification and v9 candidate-wise witnesses, but that work is not fully re-audited here. Treat it as upstream integration input, not as independently verified by this handoff unless separately compiled.

## Highclique status update

The packaged `highclique_proofcert_full.tar.gz` evidence indicates the highclique exact-support lane is closed: final endpoint rc0, axioms clean, no circularity found in the included structural audit. Treat highclique as solved pending parent acceptance/recompilation, not as a remaining mathematical endpoint.
- 2026-12-11 lowclique: generic semantic scan bridge closed in `LowcliqueForwardSemanticScan.lean`; computational replay kernel-accepted through depth3 (4,330 events), semantic depth1 replay accepted (2,288 events). Remaining gap is finite data engineering: row tables/catalog indices, chunking 17.9m events, extraction, and terminal interface. Audit archived at `independent_audits/lowclique_forward_kernel_audit.md`.
- 2026-12-11 exactfive support12/direct lane: `ConstructiveRowEndpointInterfaces.lean` now compiles a direct exact-five route `hindmanSupport12Endpoint_of_exactFiveRowCompleteness` with clean axioms. Exact-five completion certificates already include the unsupported vertex's star pairs, so support12 does not require a split-coloring terminal format. `independent_audits/direct_exactfive/` adds a positive-only MILP generator and independently verified certificates for the two d7/support12 StrongLow conversion failures (`2/2 ok`), closing that depth's computational certificate layer. This remains finite computational evidence, not a Lean kernel or no-omission proof.

## Leafless/bigline structural route (2026-12-11)

- `LeaflessStructuralInterface.lean`: rc0/three-axiom structural interface. Proves pure-triple linear big-incidence at most six and the exact leafless list-size/average-pair-degree identity; sha256 `d6590d830dbd97c03bb41a1e69d1770cfbd23037d9c5d9a324f1de4a4ba448fb`.
- `independent_audits/leafless_reduction_dual_classification_20261211.md`: audit of leaf stripping/insertion semantics, literature boundaries, the list-edge-coloring reduction, and the dual degree-three/C4-free incidence classification. Mixed positional size4/5 counts are explicitly retracted; pure-triple K8/K9/K10 analysis remains valid.
- Critical open points: exact endpoint-clearing insertion lemma; support/K drift under stripping; K11 arithmetic gives 23 candidate degree types versus circulated 22; mixed-size enumeration must use permutation-invariant cost/count constraints.

## Hindman color-zero insertion (2026-12-11 late)

- `HindmanSplitColoring.lean`: strengthened `exists_hindman_onePointExtension` so the constructed coloring is exposed definitionally on old lines and star pairs; still rc0/three-axiom clean.
- `HindmanColorZeroInsertion.lean`: abstract rc0 theorem `exists_coloring_mergeIntoLine_of_hindman_colorZero`. If a residual line `A` has color zero in the Hindman split input, the shifted coloring lets endpoint star pairs be merged back into `A`, with the enlarged line using the new top color. sha256 `608fd469b1d3202dba16d60f88364ff6e85d2730f97cc8b285d4f8d26a802c13`.
- This closes the mechanical insertion step, but not the existence theorem: one must still show some leaf admits some restriction split coloring whose shrunken edge is color zero, or repair other colors by fan/Kempe recoloring.
- R1 audit warning: support≥12 leafless enumeration is not the complete leaf-stripping terminal set; explicit support9 leafless examples exist. The induction/coverage statement must handle low-support terminals or prove stripping can stop at support12.

### HighPairMaximalMatching.lean (2026-12-12)
sha256 `f84263e36fa4397c3918dc4620dd1784ed238977fc634b93b758cfaef7253753` — compiled rc0; printed axioms for all main theorems are exactly `[propext, Classical.choice, Quot.sound]`.  Formalizes maximal matchings in the degree-eight induced pair core, the low-matching certificate, the residual Fournier forest invariant, and packaged theorems up to `exists_coloring_of_large5_highPair_largeIncident_le_two`.  This is the structural q=5 overlap closure described in the leafless audit.

### PureTripleLeaflessQ5Closure.lean (2026-12-12)
sha256 `803c935e7f68eb321a3888a03ee74cfed220b5f616788527999215b7eea4417e` — compiled rc0; all printed theorems have clean axioms `[propext, Classical.choice, Quot.sound]`.  Instantiates the maximal-matching Fournier overlap with exact pure-triple arithmetic `pairDeg + 2r = 12`.  Main theorem `exists_coloring_pureTriple_leafless_supportfull_of_largeColorable5`: every support-full leafless pure-triple complete linear family whose large-block intersection graph is 5-colorable has a proper Fin 13 coloring.

### independent_audits/q6_k10_coloring_certificates.json (2026-12-12)
Four explicit 13-coloring certificates for the four canonical K10 support13 pure-triple leafless intersection-q6 classes (three size6 star classes plus one truncated-Fano type `(3,3,3,3)` class).  Each certificate was independently checked: 58 lines (10 triples + 48 pair edges), all intersecting lines have distinct colors, colors exactly 0..12.

### LeaflessQ5Closure.lean (2026-12-12)
sha256 `3eaa51b5e3a4032839c40bc2b408ff4e6a692bec28a8af56f6f0d964703b8f19` — compiled rc0; all printed theorems have clean axioms `[propext, Classical.choice, Quot.sound]`.  Generalizes the q5 closure from pure triples to all support-full leafless mixed-size cores using only `pairDeg + largeExcess = 12` and the inequality `2r ≤ largeExcess`.  Main theorem `exists_coloring_leafless_supportfull_of_largeColorable5`.

## Weighted-primary dense-H4 certificate lane (2026-12-12)

- `independent_audits/DVWM0004_weighted_candidate_major.md`: frozen weighted-primary candidate-major enumeration stream specification. Raw stream sha256 `ac37d9f40f13b290bb00bc934862f72f90b0c9e91c552acae34a8c43fc5ef3e5`; replay `VALID states 7256376 edges 12666227 types 7256375,1604216,3805636 scanstates 1147086 candidates 398250710 legal 85550529`.
- `independent_audits/WeightedFinalReduction.lean`: final dense-H4 reduction instantiated at weighted primary-only scan semantics; compiled rc0 with only `[propext, Classical.choice, Quot.sound]`. `DVFECCorrectness.lean` is included for dependency closure.
- `independent_audits/WSBB001_weighted_scan_microbatch.md`: real fixed-candidate scan microbatch aligned to DVWM0004. Stream cross-check `streamaccepts 465 mismatches 0`.
- `independent_audits/RMB001_dvwm_reference_microbatch.md`: first 4096 level-10 nonidentity reference edges aligned to DVWM0004.
- `independent_audits/D13MP_dvwm_cyclic_spec.md`: full cyclic terminal certificates regenerated on DVWM first-discovery representatives. Both D13MP002 and fixed-stride D13MP003 independently validate `7157240/7157240` rows with no greedy failures.
- `independent_audits/ctmb001_dvwm_k6_first4096.bin` and `ctmb001_dvwm_k11_first4096.bin`: weighted-stream cyclic terminal microbatches for kernel bitplane prototypes.
- `independent_audits/DVLM0004_weighted_candidate_lanes.md`: exact transposed bitplane lane encoding of DVWM0004 for kernel replay; inverse check passes.
- `independent_audits/DVWM0004_batch_index.md`: exact per-candidate-batch scan/edge offset table separating cost-feasible scan-lane ordinals from accepted-edge payload ordinals.
- `independent_audits/DVLC0004_chunked_lanes.md`: chunk-interleaved 4096-lane reencoding of DVLM0004, with exact inverse validation; batch index v2 also includes definition/reference/permutation ordinal offsets.
- `independent_audits/DVLP0004_position_lanes.md`: explicit edge→scan-position bitplanes plus scan-chunk index, enabling mux-tree/popcount alignment proofs without compaction.

## Size/intersection dense-H4 kernel lane (2026-12-12, preferred mainline)

- `independent_audits/SICM0001_kernel_suite.md`: complete byte-level specification for the SI candidate-major artifact suite. SI uses exact key `(|L|, intersectionCount)`; smaller-than-current-max candidates are skipped before legality, reducing the scan-lane domain to `231,703,329`.
- `sicm0001.bin.xz`: candidate-major transition stream, raw sha256 `436cc4acb09df5322713f9c3b2b495b91274cceaa26b861fb44538fe1f9436e8`; independent replay `VALID states 7256376 edges 12664768 types 7256375,1603266,3805127 scanstates 1147086 candidates 231703329 legal 45108155`.
- `sicm0001_batch_index.csv` and `sicm0001_scanchunk_index.csv`: exact SI scan-lane/edge offset indexes; scan-chunk totals `74503` chunks, `231703329` lanes, `12664768` edges.
- `silc0001_chunks.bin.xz`: chunk-interleaved transition lanes; inverse reconstruction exact.
- `silp0001_poslanes.bin.xz`: edge→scan-position bitplanes; inverse decode exact, max position `482567`, per-batch monotonic/range errors zero.
- `d13mp002_sicm_cyclic.bin.xz`: SI-aligned cyclic terminal certificate on candidate-major first-discovery rows; independently validated `7157240/7157240` rows, no greedy failures.
- `SIExactKey.lean`, `SICorrectness.lean`, `SIFinalReduction.lean`: direct generalized maximal-invariant instantiation and final dense-H4 reduction. All compile rc0 with only `[propext, Classical.choice, Quot.sound]`.
- `validate_dvfec_sizeinter.cpp`: independently rewritten validator for the original parent-major `DVFECSI01`; replay gives exactly `states7256376 trans12664768 defs7256375 refs5408393 bad0 extra0`.
- `independent_audits/SIPP0001_parent_planes.md`: `(lev,sz)` prefiltered parent-row/plane artifact. Exactly `661684` parent rows cover all `231703329` SI scan lanes; bitplane inverse validation errors0. This removes dynamic parent gather from scan dataflow.
- `independent_audits/SISB001_scan_microbatch.md`: canonical SI scan microbatch for level10 triple mask145; `illegal3134 reject497 accept465`, exactly matching SICM first4096 accepted positions.
- `independent_audits/SI_microbatches.md`: SI-aligned reference and cyclic terminal microbatches for kernel prototypes, including first4096 level10 nonidentity references and K6/K11 terminal batches.
- `independent_audits/SIBP001_bitplane_reference_audit.md`: independent bitplane-shard/reference-edge audit. Confirms exact286 input planes (`802816` bits, bad0), output passplanes (`286/286`, bad0), chunk100 witness positions/records exact, affine cost20 parent cursor, nextdef continuity, backward references, permutation-level statistics, and the negative child-orientation result. Includes all audit scripts in the same directory.
- `independent_audits/CanonicalTerminalCompletionTransport.lean`: exact bridge from canonical completion endpoints to terminal-row colorings, including large-filter transport through pair completion and permutation; compiled rc0 with only official axioms.
- `independent_audits/FiniteH4TermRowCertificateInterface.lean`: final canonical term-row interface proving `finiteDenseH4_of_denseCanonicalTermRowCertificate`; enumeration plus executable valid rows plus `termRowOK` certificates imply `FiniteDenseH4`, rc0/official axioms.
- `SIREF001_reference_microshard_import_audit.md` + `ReferenceMicroShard001.lean`, `MaskPermutationCore.lean`, `ReferenceCertCore.lean`: minimal real type2 reference-edge kernel shard and lightweight import-DAG split (2026-12-12).
- `ScanStepPartitionCore.lean`: lightweight binary/quaternary scan-step partition algebra for OMA reduction-tree DAG sharing (2026-12-12).

## SS01 SPEC-v2 scanstream and unified terminal certificates (2026-12-12)

- `AuditSpecV2DerivedRows.cpp`: independent all-edge audit of SPEC v2 child-row derivation. Correctly treats the SS01 root as the empty state. Result: `checked 2455025 bad 0 type0_nonident 0`, so canonical child rows are exactly sorted transformed insertion rows and only permutation indices need storing.
- `ScanStreamV2MicroTests.lean` sha256 `8e84eb0793c8f9910fd7170b8c5261dffbab1cf742fce4225f9829e8e325c4dd`: scalar golden Lean consumer for the final fixed-order union stream with perm-index-only internal witnesses. Compiles rc0 in 18.09s/7.88GB in the pre-granular import environment; all printed axioms are `[propext]`.
- `GenerateUnifiedTerminalCyclicCertificates.cpp`: full SS01 dense-terminal cyclic-certificate generator. Result: `10110033/10110033` oracle successes, fail0, maxperm811, mean20.6228. Output record format is `u16 permIdx + u64 packed5bitColors` in TE01 dense-edge order.
- `/tmp/unified_terminal_cyclic_certificates.bin` sha256 `8aff8c572406bca319520fc7240dddfe20d00563cc1488f3fc39192f2e9679eb`, size `101100330` bytes. Not committed because of size.
- `ValidateUnifiedTerminalCyclicCertificates.cpp`: independent termRowOK-equivalent validator checking `permOK`, color range, intersecting-row color inequality, and the empty-extension modular obstruction condition. Result: `validated 10110033 bad 0` in 2.59s/593MB.

### Complete union cyclic coloring witnesses (2026-12-12)

- `GenerateUnionCyclicCertificates.cpp`: generates the complete support-at-least-12 union coloring witness set, not only dense terminal endpoints. Terminal scope is TE01 order filtered by `support>=12` (`10114567` rows); internal scope is ascending internal-state order filtered by support (`1098456` rows).
- `ValidateUnionCyclicCertificates.cpp`: strict termRowOK-equivalent validator. Correctly implements Lean `fits` as absence of two-point containment in a block. Result: terminal `10114567 bad0 maxperm811`; internal `1098456 bad0 maxperm962`.
- `/tmp/unified_terminal_support12_cyclic_certificates.bin` sha256 `ae06249ee5c4a233c1ae6c340dbfa4173d73f445908dbfa4c33a4587f3d271e5`; xz sha256 `668b8fbc15607c5384de25825a2e4f8437733c3a5c3938f3c65c717c558508b1`.
- `/tmp/internal_support12_cyclic_certificates.bin` sha256 `de551edb98a62d6ba3a0c6890cd0058180d5dce9f3cd98a438d202f2b380ecaf`; xz sha256 `652c519a1629289a7165b6047d5d046363183ffe853144140c699e4beeacb1a6`.
- Union payload lower-bound statistics: `115851104` row slots; 4-bit colors `463404416` bits (55.24 MiB binary, 110.48 MiB hex), versus 5-bit slots 69.05 MiB binary or 138.11 MiB hex. Permutation indices need 10 fixed bits but have orderless entropy about 5.68 bits/terminal edge and 6.15 bits/internal row.
- `ValidateUnifiedTerminalCyclicCertificates.cpp` has been corrected for the same strict `fits` semantics; the dense-only certificate remains `10110033 bad0` under the corrected validator.

### Rows-as-keys scan semantic interface (2026-12-12)

- `SIUnionRowsStepInterface.lean` sha256 `3402556ab9a1dc256a6aba351a61c6f901c1f418534f121dbb1127a5d606d30f`: prototype semantic interface for SPEC v2 rows-as-keys catalogs. Proves insertion-sort membership reflection, exact fixed-order perm-index witness consumption soundness, and `sat_step_scanStreamRows`: an internal scan step yields a memorized canonical row family and a permutation representative of `insert B`. Compiles rc0 in 5.30s/6.83GB; axioms are only `[propext, Classical.choice, Quot.sound]` for the semantic theorem and `[propext]` for the checker recursion.

- `ScanStreamV2RowsMicro3158.lean`: concrete SS01 parent3158 semantic golden instance for rows-as-keys SPEC v2. Compiles rc0 in 11.80s/7.93GB; `micro3158_semantic_step` proves the actual scan insertion representative for candidate mask652 with only `[propext, Classical.choice, Quot.sound]`.
- `independent_audits/ROWS_SCANSTREAM_ISOLATED_AUDIT.md` plus `rows_scanstream_isolated_src.tar.gz`: corrected isolated rebuild of the micro test and its recursive dependency closure. It adds missing `MaxDeletionReach.lean`/`MaxDeletionWeighted.lean`, fixes the former's missing `Mathlib.Tactic` import, removes a real duplicate `SizeInterMaximality` namespace collision, and adds `ScanInsertionAdapter.lean` proving both directions between generic `ScanInsertionOK` and SI-specific `SIScanInsertionOK` under parent-row size-range validity.

- `TestOrbitMembership.cpp`: hypergraph-isomorphism audit for the noncatalog deletion family `[7,56,73,448,1537,2065]`. It finds six K6/support12 catalog states in the same labeled orbit; explicitly, swapping vertices3/4 maps the family exactly to state1561 rows. This supports canonical-orbit coverage but is only a single-family audit.

## Canonical hard-row coloring production-shape leaf (independent recheck 2026-12-12)
- `CanonicalHard319ProductionLeaf.lean` independently compiled rc0 in this session at 17.82s / peak RSS 2.42GB.
- Axiom recheck: `shardPackedOK` depends only on `[propext]`; semantic `row_properColoring` and `proper_coloring_completeBlocks_of_unionCertificateOK` depend only on `[propext, Classical.choice, Quot.sound]`.
- The artifact uses explicit 4-bit completion colors and a self-contained union checker/soundness bridge. This is currently the strongest production-shape coloring canary, though it still lacks the real shard reduction target/import.

## Bitplane scan semantic reflection chain (independent compile audit 2026-12-12)

- `independent_audits/bitplane_scan_chain/bitplane_verified_src.tar.gz`: patched recursive audit-source bundle for the bitplane scan semantic chain, with `BITPLANE_AUDIT_NOTES.md` and `var_order.txt`.
- `BitplaneScanVarTied` compiled rc0 after small reproducibility patches. A stricter isolated LEAN_PATH rebuild of the full 35-module recursive closure also passed; both directions are axiom-clean: `scanInsertionOK_of_scanVarPass_tied_lane` and `scanVarPass_true_of_scanInsertionOK_tied_lane` depend only on `[propext, Classical.choice, Quot.sound]`.
- `bitplane_dense_verified_overlay.tar.gz` plus `VERIFIED_OVERLAY_AUDIT.md`/`DENSE165_ISOLATED_AUDIT.md` is now the preferred corrected overlay. It fixes an important isolation/shadowing issue and a semantic error in the earlier handoff replacement of `E19m/Sat.lean` (`setEqB` is list-membership equality, not setBits equality). The full 165-module recursive dependency closure of `FiniteH4DenseEnumerationBridge` now rebuilds rc0 in strict isolation; all four final dense enumeration theorems are axiom-clean. This is enumeration/orbit glue only, not discharged scan-catalog data or a complete Erdos19 proof.
- This establishes that generic circuit reflection can replace per-lane scalar quickScan replay: edge-variable bitplanes already reflect pair legality, size/cost alignment, SizeDominates, derived tied maxima, and full argmax coverage. `BitplanePlaneInput.ofRows` constructs LaneInput/BatchInput consistency from the executable duplicate-plane validation.
- Tarball reproducibility fixes documented in the notes include missing `E19m/MaskPermutationCore`, Sat v4.33 compatibility fixes, missing tactic/Mathlib imports, and one real completeness-proof bug in `BitplaneTakeScanBridge` (`hcons.1` missing the tie-cardinality argument).

### Scanmem semantic all-pass canary (2026-12-12)

- `independent_audits/ScanMemSemanticAll251.lean`: custom `SBK9C145` batch (first4096 internal rows with k9/pure-triple/cost18, candidate145, accept251) with all 251 accepted lanes reflected semantically through `scanInsertionOK_of_scanVarPass_tied_lane`; all position-hint mem-oracle edge checks retained. Prototype compiles rc0 in 21.85s / 7.67GB, size 348,377 bytes. Semantic lane theorems use only `[propext, Classical.choice, Quot.sound]`; computational checks use `[propext]`. This is NOT the documented SISB001 level10/line-count10 first4096 microbatch (accept465), so it must not be cited as canonical SISB001 coverage. It is a candidate-major mechanism canary, not parent-complete stream closure, and still uses lint-banned custom imports pending migration of generic lemmas into reduction-chain files.

## Structural plane-native finite completeness canary (2026-12-13)

- `independent_audits/BitplaneCounterPlanes.lean`: structural recursive lane-counter bitplanes. Proves `laneBit (counterPlane n v) lane = lane.testBit v` for `v<n` and `lane<2^n`, avoiding any `2^n`-entry extraction-table enumeration. Audit compile about 1.6 s / 1.6 GB including dependency closure.
- `independent_audits/B31PlanePositiveCompleteness.lean`: plane-native finite positive-candidate completeness for bucket31. Proves the converse scan-plane reflection, exact width-8192 lane decode alignment, and pure Nat/Bool kernel coverage `scanPlane &&& not(positivePlane) = 0`; final theorem depends only on `[propext, Classical.choice, Quot.sound]`.
- `independent_audits/proof-toy-scan-bucket31.R1.H1.plane-native.lean`: regenerated self-contained production-shaped H1 endpoint proof, 401,415 bytes (<512 KiB), 52 inlined audit modules.
- `independent_audits/check-toy-scan-bucket31.R1.H1.plane-native.json`: real local `tools/check.sh` verdict `accepted`; final Lean 22.88 s, total 28.67 s, peak RSS about 8.12 GB, axioms exactly `[propext, Classical.choice, Quot.sound]`. This replaces the previous 42.69 s bitset/scalar-enumeration result. It is still a bucket31 architecture canary, not an Erdos19 root proof or final production shard design.

### Scan mini-runtime trim for bucket31 plane-native H1 (2026-12-13)

- `independent_audits/E19mMiniMod.lean` and `E19mBridgeScanTrimmed.lean`: scan-only replacement for the heavy coloring/certificate portion of `E19m.Mod`/`E19m.Bridge`. Keeps encode/decode/count, bit-count lemmas, permutation mask relabeling, and `image_relabel`; drops unused `Colored`/`termRow`/modular-coloring certificate machinery.
- `proof-toy-scan-bucket31.R1.H1.plane-native.lean` regenerated at 294,711 bytes. Real `tools/check.sh` verdict remains `accepted`: final Lean 17.49 s, total 23.21 s, peak RSS about 7.54 GB, standard axioms. This is a further reduction from 28.67 s/22.88 s/8.12 GB/401,415 bytes before mini-runtime trimming.

## Modular invariant inline-key architecture audit (2026-12-13)

- `independent_audits/ModPolyInvariantKeyClean.lean`: kernel-session round2 wrapping symmetric-polynomial invariant prototype independently recompiled here (rc0 about 4.68s/6.81GB). Proves permutation invariance `key_image`; standard axioms.
- `independent_audits/InlineModpolyKeyTest.lean`: proves a fully inlined no-auxiliary-def key expression is definitionally equal (`rfl`) to the clean modular key. This addresses the OMA rule that reduction files cannot declare shared helper defs.
- `independent_audits/CompressedEndpointShapeTest.lean` plus `lint-modpoly-endpoint-shape.json`: full endpoint-shaped H1 with local inline key and validity predicate compiles under strict reduction options and passes real lint with zero errors; 1,947 chars as written (<2,000 cap). This is lint/architecture validation only, not production shard evidence.
- `independent_audits/MODPOLY_INLINE_KEY_AUDIT.md`: audit writeup and caveats.

### Modular key scalar compute benchmark (2026-12-13)

- `independent_audits/ModPolyKeyComputeBench.lean`: one-row K6/K11 key validation; first-row key independently matches kernel's value.
- `independent_audits/ModPolyKeyBatch100Bench.lean`: 100 K11 rows in one `decide +kernel` list equality, rc0 9.93s/7.82GB versus 4.32s/6.80GB baseline. Increment is roughly 55–56ms per row, so naive per-row scalar key validation is not production-viable at leaf widths in the thousands.
- `independent_audits/MODPOLY_KEY_COMPUTE_BENCH.md`: benchmark summary and architectural implication.

### Bucket31 declaration-level DCE (2026-12-13)

- `independent_audits/toy-scan-bucket31.R1.H1.pruned.lean`: real `tools/check.sh` accepted, 139,373 bytes, total 16.35s/final Lean 10.64s, standard axioms.
- `independent_audits/BUCKET31_DECLARATION_DCE_AUDIT.md`: audit of constant-level dependency closure and why declaration-level rather than module-level pruning is required.
- `independent_audits/prune_lean_decls.py`, `independent_audits/CollectModuleConstantsTest.lean`: prototype metacollection/pruning tooling.

### Coloring declaration-level DCE (2026-12-13)

- `independent_audits/WL3Shard626.pruned.lean`: uncompressed coloring leaf pruned 458,125→405,163 bytes, direct compile rc0 7.31s/7.16GB.
- `independent_audits/COLORING_DECLARATION_DCE_AUDIT.md`: residual coloring proof-library estimate and fused-leaf implications when composed with kernel's compressed plane payload.

### Compressed coloring declaration-level DCE (2026-12-13)

- `independent_audits/WL3Shard626CompressedHybrid.pruned.lean`: compressed coloring hybrid pruned to 277,409 bytes, direct compile rc0 8.41s/7.36GB.
- `independent_audits/COMPRESSED_COLORING_DCE_AUDIT.md`: exact compressed data split, scan/coloring intersection estimate (~405KiB naive union), and raw-row-sharing reduction target (~239KiB plus scan evidence).

### Modular key cost under enum schema (2026-12-13)

- `independent_audits/ModPolyMaskKeyBench.lean`: pure mask/list implementation; exact 100-row key batch passes but still costs roughly 34–36ms/row incremental.
- `independent_audits/MODPOLY_ENUM_KEY_COST_AUDIT.md`: argues finite-enumeration shards should not compute row keys in production leaves; key intervals are transported through invariance and untrusted scan/catalog evidence.

### Existential parent-key audit (2026-12-13)

- `independent_audits/EXISTENTIAL_PARENT_KEY_AUDIT.md`: full-scale evidence that scan incoming parent-key sets exactly equal maximal-deletion parent-key sets; quantifies existential parent-key shard multiplicity.
- `independent_audits/audit_parentkey_maximal_exact.cpp`, `independent_audits/analyze_parentkey_shards.cpp`: reproduction/analyzer sources.
- `independent_audits/analyze_parentkey_shards_minmax.cpp`: minimum/maximum parent-key shard analyzer; round3 minimum assignment gives 1767 cap4096 shards, zero oversize keys, one copy/row.
- `independent_audits/LeafMinParentShapeTest.lean`: compile-tested round3 minimum-parent shard proposition, about 1873 chars whitespace-minified before endpoints.
- `independent_audits/ExistentialMinParentKey.lean`: standard-axiom Lean proofs for MaximalSI equivalence, permutation invariance of the minimum-parent predicate, and existence of a minimal maximal-deletion witness.
- `independent_audits/EXACT_MAXDELETION_SCAN_ALIGNMENT.md` and `audit_maxdel_nauty_exact_fast.cpp`: nauty-level full audit confirming exact scan-parent/maximal-deletion orbit alignment for all 7,157,240 terminal rows.
- `independent_audits/NeededScanCoverage.lean` and `NEEDED_SCAN_COVERAGE.md`: standard-axiom need-guarded deletion/orbit induction interface for shard-local scan evidence.
