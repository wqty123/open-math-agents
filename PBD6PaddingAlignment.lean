import E19m.PBD6Data

/-!
Exact-row alignment between the kernelized PBD6 census and the type-indexed padding
classification tables.  The index order is already the padding type order, so no extra
permutation or reindexing is needed downstream.
-/

namespace E19PBD6PaddingAlignment

open E19PBD6Data

def paddingDesignMasks : ℕ → List ℕ
  | 0 => [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]
  | 1 => [3,5,6,9,10,12,17,18,20,33,34,36,56]
  | 2 => [3,5,6,9,10,17,18,33,34,60]
  | 3 => [3,5,6,9,10,17,20,24,33,44,50]
  | 4 => [3,5,6,9,18,28,36,42,49]
  | 5 => [3,5,9,14,18,20,24,34,36,40,49]
  | 6 => [3,5,9,17,33,62]
  | 7 => [3,5,9,18,20,24,46,49]
  | 8 => [3,12,21,26,38,41,48]
  | 9 => [63]
  | _ => []

def rowMatchesType (ty : ℕ) : Bool :=
  decide (ty < 10) &&
    decide ((exactIndices.getD ty 0) < nodes.length) &&
    decide (nodes.getD (exactIndices.getD ty 0) [] = paddingDesignMasks ty)

def allRowsMatch : Bool :=
  (List.range 10).all rowMatchesType

theorem allRowsMatch_true : allRowsMatch = true := by
  decide +kernel

theorem exact_row_eq_padding_design (ty : ℕ) (hty : ty < 10) :
    nodes.getD (exactIndices.getD ty 0) [] = paddingDesignMasks ty := by
  have hall := allRowsMatch_true
  simp only [allRowsMatch, List.all_eq_true, List.mem_range] at hall
  have hrow := hall ty (by omega)
  simp only [rowMatchesType, Bool.and_eq_true, decide_eq_true_eq] at hrow
  exact hrow.2

#print axioms E19PBD6PaddingAlignment.allRowsMatch_true
#print axioms E19PBD6PaddingAlignment.exact_row_eq_padding_design

end E19PBD6PaddingAlignment
