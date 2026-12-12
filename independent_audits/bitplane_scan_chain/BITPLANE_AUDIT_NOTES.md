Bitplane scan semantic chain audit notes

Local reproducibility patches applied to the e19_audit_full tarball sources:
- BitplaneLaneGeometry.lean: add Mathlib.Data.Fintype.Basic import.
- E19m/Sat.lean: use the original tar version with v4.33 compatibility fixes. Do NOT use the earlier handoff replacement: its setEqB bitset proof was semantically invalid because setEqB is still list-membership equality.
- E19m/Bridge.lean: use the newer independent_audits version already present in the handoff.
- BiglineFamilyBasic.lean: add ordered-bigoperator/Nat scalar imports and use Nat.nsmul_eq_mul.
- SizeInterScanSemantics.lean: replace unavailable norm_num use with omega.
- BitplaneCardinality.lean: add tactic imports for interval_cases/norm_num.
- BitplaneTakeScanBridge.lean: apply tied cardinality hypothesis when using hcons.1 in the completeness direction.
- E19m/MaskPermutationCore.lean: copied from the local formal-conjectures tree because the tarball omitted it.
- E19BiglineBridge.lean and BitplaneMaskBridge.lean: add Mathlib.Tactic.NormNum.
- FiniteH4DenseEnumerationBridge.lean: add import ExactH4EnumerationInterface.
- Lowclique355RoundRobinCertificates.lean and Lowclique355IsomorphismCertificates.lean: replace tiny `0 < 13` norm_num uses with decide in strict isolated builds.

The newer `bitplane_dense_verified_overlay.tar.gz` is the preferred source bundle: it passed an isolated LEAN_PATH rebuild of the full BitplaneScanVarTied closure and the complete 165-module dense enumeration dependency closure. See VERIFIED_OVERLAY_AUDIT.md and DENSE165_ISOLATED_AUDIT.md.

Do not treat this as a production file layout. These are audit/prototype modules; production must inline or relocate the required lemmas into reduction-chain files because custom imports are lint-banned.
