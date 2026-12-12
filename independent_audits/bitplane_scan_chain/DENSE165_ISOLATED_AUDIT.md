# Dense enumeration 165-module isolated rebuild — 2026-12-12

Build method: direct `lean -R /tmp/bpsrc`; `/tmp/bplibo` was prepended before the full mathlib/dependency LEAN_PATH so stale same-name formal-conjectures oleans could not shadow overlay modules.

Result: all 165 modules in the recursive dependency closure of `FiniteH4DenseEnumerationBridge` compile rc0. Sum of per-module compile times for the successful latest builds: about 731 seconds. Slowest modules:

- `Lowclique355RoundRobinCertificates` 38s
- `Order8PositiveExactCoverScan` 37s
- `Order8ComplementScanComposition` 25s
- `Order8PointCliqueExtraction` 21s
- `Order8MaskReflection` 20s

Final theorems are axiom-clean (`propext, Classical.choice, Quot.sound`):

- `denseCanonicalEnumeration_of_completableScanCoverage_union`
- `denseCanonicalEnumeration_of_completableScanCoverage_denseRows`
- `denseCanonicalEnumeration_of_completableScanCoverage`
- `denseCanonicalEnumeration_of_scanCoverage`

Additional strict-isolation fixes needed beyond the first overlay audit:

- `Lowclique355RoundRobinCertificates.lean`: replace `(by norm_num)` for `0 < 13` with `(by decide)`.
- `Lowclique355IsomorphismCertificates.lean`: same `isoRowOK_sound` fix.

Interpretation boundary: this proves the enumeration/orbit glue and its mathematical dependencies compile. It does not discharge the scan catalog hypotheses (`hcover`, catalog validity, root/membership witnesses) and does not include production data shards. Erdos19 is therefore not closed by this artifact alone.
