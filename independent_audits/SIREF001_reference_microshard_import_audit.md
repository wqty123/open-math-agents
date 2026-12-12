# SIREF001: reference-edge micro-shard and import-DAG audit

Date: 2026-12-12

## Result

`ReferenceMicroShard001.lean` is a minimal kernel-verifiable reference-edge shard using four real cost20/type2 lanes from scan parent chunk 3.  It validates 11x13 input/output line planes, 13x13 permutation equality planes, and bidirectional unordered line coverage.  Lanes 0--3 each conclude a corresponding `CertOrbitStream`; the shard is still an interface closure because the planes and catalog predicate remain trusted/tautological rather than linked to catalog IDs.  It compiles with rc0 and only `propext`, `Classical.choice`, `Quot.sound`.

This is a semantic closure prototype, not a performance-qualified 4096-lane artifact.

## Import-DAG measurement

A direct version importing the heavy scan/terminal chain cost about 6.5s and 7.0GB in a fresh Lean process.  After splitting lightweight cores:

- `MaskPermutationCore.lean`: bit-level apply/permutation reflection and `posEquiv`, with narrow imports;
- `ReferenceCertCore.lean`: `E19Sat.img` and stream-oriented `CertOrbitStream` only;

the micro-shard costs about 3.16s and 1.85GB fresh, or roughly 1.7s/250MB above the core-import baseline.  This confirms that reference leaves must not import dense completion, terminal coloring, or the full scan interface.  Heavy semantic assembly must occur only in upper reduction nodes.

## Regression checks

The refactored interfaces and dependent correctness modules compile rc0 with official axioms:

- `E19m/Sat.lean`
- `E19m/SIScanStepInterface.lean`
- `E19m/ReferenceEdgeTransport.lean`
- `E19m/SISatStepInterface.lean`
- `E19m/DVFECCorrectness.lean`
- `E19m/SICorrectness.lean`
- `E19m/ReferenceMicroShard001.lean`

## Design implications

1. Unordered coverage planes already avoid sorting networks, row-order witnesses, and 8192-bit presence masks at the semantic interface level.
2. They do not by themselves solve kernel computation cost; permutation clustering, type0/type1 free paths, target-plane sharing, and dynamic edge-count subsharding remain necessary.
3. Flat-importing leaf certificates is a first-order failure mode.  The reference-edge reduction DAG must use lightweight leaf imports and a small number of heavyweight assembly nodes.
4. Explicit sorted-row invariants, if used, must apply to nonzero row lists only; current `wfBlocks` does not establish sortedness.
5. `ScanStepPartitionCore.lean` gives binary/quaternary scan-leaf composition.  Since overlapping partitions are allowed, DAG-shared catalog lemmas can be reused without copying them into every OMA tree branch.
