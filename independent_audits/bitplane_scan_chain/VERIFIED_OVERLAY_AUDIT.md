# Isolated bitplane/dense overlay audit — 2026-12-12

Build method: direct `lean -R /tmp/bpsrc` with `/tmp/bplibo` prepended before the full mathlib/formal-conjectures LEAN_PATH. This avoids stale same-name project oleans shadowing overlay modules.

Confirmed results:

1. `BitplaneScanVarTied`: full 35-module recursive overlay closure compiles rc0 in isolation.
   Final outputs are axiom-clean (`propext, Classical.choice, Quot.sound`) for both directions:
   - `scanVarPass_true_of_scanInsertionOK_tied_lane`
   - `scanInsertionOK_of_scanVarPass_tied_lane`

2. `FiniteH4DenseEnumerationBridge`: compiles rc0 in isolation after adding its missing import of `ExactH4EnumerationInterface`; all four exported dense enumeration theorems are axiom-clean. The tail dependency chain through `SizeInterSatInterface` was rebuilt in the same isolated environment.

Required source corrections relative to the original tarball/earlier handoff:

- `E19m/Sat.lean`: use the original tar version, not the earlier handoff replacement. The replacement's `setEqB_toFinset` proof was semantically invalid because `setEqB` is still list-membership equality, not a `setBits` equality. Minimal v4.33 compatibility fixes applied:
  - replace obsolete `Finset.card_filter` use by `Finset.card_eq_sum_ones` + `Finset.sum_filter`;
  - use `List.contains_iff_mem` instead of deprecated `List.contains_iff`;
  - replace `(by norm_num : 0 < 13)` with `(by decide : 0 < 13)`.
- `E19m/MaskPermutationCore.lean`: restored from the formal-conjectures tree because the tarball omitted it.
- `BitplaneLaneGeometry.lean`: add `Mathlib.Data.Fintype.Basic`.
- `BiglineFamilyBasic.lean`: add ordered big-operator/Nat scalar imports and use `Nat.nsmul_eq_mul`.
- `SizeInterScanSemantics.lean`: replace unavailable `norm_num` use with `omega`.
- `BitplaneCardinality.lean`: add tactic imports for `interval_cases`/`norm_num`.
- `BitplaneTakeScanBridge.lean`: apply the tied cardinality hypothesis when using `hcons.1` in the completeness direction.
- `E19BiglineBridge.lean`: add `Mathlib.Tactic.NormNum`.
- `BitplaneMaskBridge.lean`: add `Mathlib.Tactic.NormNum`.
- `FiniteH4DenseEnumerationBridge.lean`: add `import ExactH4EnumerationInterface`.

Important provenance correction for scanmem canary:

`ScanMemSemanticAll251.lean` is generated from custom `/tmp/scanbatch_k9pure_c145.bin`, whose header is `SBK9C145`: first 4096 internal rows with `k=9`, all pure triples, cost 18, candidate mask 145. It is NOT the documented SISB001 level-10/line-count-10 first4096 microbatch, so rows9/accept251 vs rows10/accept465 is not a contradiction. It is still a real scan-edge mechanism canary, but claims must not describe it as SISB001 canonical microbatch coverage.
