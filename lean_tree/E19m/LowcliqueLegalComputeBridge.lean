import E19m.LowcliqueLegalCompute
import E19m.LowcliqueLegalBitsetReflection
import E19m.LowcliquePairColumnSmall

/-!
Extensional equality between the lightweight computation-only legal scan and the
semantically reflected scan.  This is the module boundary needed by chunked kernels:
row chunks evaluate the lightweight implementation, while the semantic adapter uses the
reflected completeness theorem exactly once.
-/

open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
open E19LowcliquePairColumnSmall E19LowcliqueLegalCompute
open E19LowcliqueConflictReflection E19LowcliqueLegalBitsetReflection

namespace E19LowcliqueLegalComputeBridge

theorem conflictPairs_eq_conflictPairsC (b : Nat) :
    conflictPairs b = conflictPairsC b := by
  rfl

theorem orPairColumns_eq_orPairColumnsC (ps : List (Nat × Nat)) :
    orPairColumns ps = orPairColumnsC ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp [orPairColumns, orPairColumnsC, pairColSmallById, ih]

theorem conflictBlockR_eq_conflictBlockC (b : Nat) :
    conflictBlockR b = conflictBlockC b := by
  simp [conflictBlockR, conflictBlockC, conflictPairs_eq_conflictPairsC,
    orPairColumns_eq_orPairColumnsC]

theorem rowForbidR_eq_rowForbidC (row : List Nat) :
    rowForbidR row = rowForbidC row := by
  induction row with
  | nil => rfl
  | cons b bs ih =>
      simp [rowForbidR, rowForbidC, conflictBlockR_eq_conflictBlockC, ih]

theorem legalBitsetR_eq_legalBitsetC_apply (row : List Nat) (cost : Nat) :
    legalBitsetR row cost = legalBitsetC row cost := by
  simp [legalBitsetR, legalBitsetC, rowForbidR_eq_rowForbidC]

theorem legalIndicesR_eq_legalIndicesC (row : List Nat) (cost : Nat) :
    legalIndicesR row cost = legalIndicesC row cost := by
  simp [legalIndicesR, legalIndicesC, legalBitsetR_eq_legalBitsetC_apply]

#print axioms legalIndicesR_eq_legalIndicesC

end E19LowcliqueLegalComputeBridge
