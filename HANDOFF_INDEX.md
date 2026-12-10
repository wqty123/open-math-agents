# Erdos19 R2.H2 handoff index

Current branch head: see git log. This file indexes the most reusable recent artifacts and the remaining trusted gaps.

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
