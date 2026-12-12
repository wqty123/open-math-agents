Bitplane scan semantic chain audit notes

Local reproducibility patches applied to the e19_audit_full tarball sources:
- BitplaneLaneGeometry.lean: add Mathlib.Data.Fintype.Basic import.
- E19m/Sat.lean and E19m/Bridge.lean: use the newer independent_audits versions already present in the handoff.
- BiglineFamilyBasic.lean: add ordered-bigoperator/Nat scalar imports and use Nat.nsmul_eq_mul.
- SizeInterScanSemantics.lean: replace unavailable norm_num use with omega.
- BitplaneCardinality.lean: add tactic imports for interval_cases/norm_num.
- BitplaneTakeScanBridge.lean: apply tied cardinality hypothesis when using hcons.1 in the completeness direction.
- E19m/MaskPermutationCore.lean: copied from the local formal-conjectures tree because the tarball omitted it.

Do not treat this as a production file layout. These are audit/prototype modules; production must inline or relocate the required lemmas into reduction-chain files because custom imports are lint-banned.
