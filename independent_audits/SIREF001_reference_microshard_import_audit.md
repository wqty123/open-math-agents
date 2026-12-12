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

## Two-dimensional reduction partitions

`ScanStepPartitionCore.lean` has been corrected after audit: partitions are now binary relations `part R x`, not parent-only predicates.  This is required for candidate masks, dynamic edge-count packing, permutation clusters, and tied-vs-strict scan cases.  Parent-only partitioning remains a degenerate instance.  Binary and quaternary composition compile rc0 with official axioms.

## Stream format and target-linkage audit

The authoritative edge stream used for parent/target statistics is `/tmp/sicm0001_edges.bin` with:

- size `303,954,432` bytes;
- md5 `2d2ec0e9916c076a57b873ff45831d02`;
- 24-byte little-endian records: `uint32 parent_id`, `uint32 child_id`, `uint16 candidate_mask`, `uint8 definition/reference flag`, `uint8 zero`, `uint32 zero`, `uint64 raw52 permutation`.

Crucially, byte 10 is **not** a semantic type field.  The semantic classes are derived as:

- type0 construction: flag 0;
- type1 identity reference: flag 1 and permutation `identity52`;
- type2 permutation reference: flag 1 and permutation not `identity52`.

All type0 child IDs are strictly sequential `1..7,256,375`.  A stripped regenerated stream with zeroed parent/child IDs exists on some VMs and must not be used for reference/catalog audits.  Every production artifact must bind its format version/hash manifest.

## Scan-state and size-profile measurements

Deduplicating SIPP rows by parent state ID gives exactly `576,852` nonempty eligible scan states.  Distinct counts by line count `K` are:

```
K0..K10 = 1, 3, 10, 31, 115, 484, 3356, 9205, 9768, 71311, 482568
```

At `K8,K9,K10` all scan parents are pure triples.  At lower `K`, size profiles are mixed but state counts are small.  K8/K9 rows are duplicated across size3 and size4 scans, so parent/input planes can be shared across those scan classes.

## Coverage batch scaling and payload bound

Kernel replication experiments show that a mixed-permutation 4096-lane coverage batch costs about 1.8s marginal kernel time per independent batch; arithmetic is not the primary blocker.  However exact random input/output/permutation planes for 11 rows need approximately `(2*11*13)+169=455` 4096-bit planes, about 455KiB of hex payload.  Thus one full type2 batch nearly fills the 512KiB source cap before cursor/catalog linkage.

Therefore plane-literal duplication, not mixed permutation arithmetic, is the dominant compression problem.  Input parent planes should be shared from scan/catalog DAG nodes; output target planes should come from definition/catalog nodes; permutation planes should derive from compact IDs/pools or be shared within clusters.

## Zero-padding hazard

`familyAt` decodes every `Fin n` slot into the family.  Fixed 11-slot rows with zero padding would decode those slots as the empty set and incorrectly treat `∅` as a line.  Production scan layers naturally avoid this because insertion of one line into a K-line parent has exactly `K+1` slots.  Use exact `n`; do not use zero padding.  Duplicate-padding is only a fallback for nonconforming artifacts.
