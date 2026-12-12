import E19m.DesignAutomorphismTransport

/-!
Finite inverse index from viable `(type,padding)` rows to the fifteen anchored clique-core
representatives, plus the small geometric facts needed before primal vertex transport.
-/

namespace E19CoreRepresentativeIndex

open E19CliqueCoreRepresentatives

def coreIndexOfTypeRep : ℕ → List ℕ → Fin 15
  | 4, [0,0,0,0,0,0] => 3
  | 6, [0,1,1,1,1,1] => 14
  | 6, [0,1,1,1,1,2] => 10
  | 7, [0,0,0,0,0,1] => 4
  | 7, [0,0,0,0,0,2] => 11
  | 7, [0,0,0,1,0,1] => 12
  | 8, [0,0,0,0,0,0] => 0
  | 8, [0,0,0,0,0,1] => 9
  | 8, [0,0,0,0,0,2] => 8
  | 8, [0,0,0,0,1,1] => 1
  | 8, [0,0,0,1,0,1] => 2
  | 8, [0,0,0,1,1,1] => 7
  | 8, [0,1,0,1,0,1] => 6
  | 8, [0,1,0,1,1,0] => 5
  | 9, [2,2,2,2,2,2] => 13
  | _, _ => 0

theorem coreIndexOfTypeRep_correct (ty : ℕ) (rep : List ℕ)
    (hmem : rep ∈ E19PaddingClassify.repsOf ty) :
    coreTy (coreIndexOfTypeRep ty rep).1 = ty ∧
    coreRepPad (coreIndexOfTypeRep ty rep).1 = rep := by
  by_cases h10 : ty < 10
  · interval_cases ty <;> simp [E19PaddingClassify.repsOf] at hmem <;>
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have hne4 : ty ≠ 4 := by omega
    have hne6 : ty ≠ 6 := by omega
    have hne7 : ty ≠ 7 := by omega
    have hne8 : ty ≠ 8 := by omega
    have hne9 : ty ≠ 9 := by omega
    simp [E19PaddingClassify.repsOf, hne4, hne6, hne7, hne8, hne9] at hmem

theorem coreIndexOfTypeRep_ty_mem (ty : ℕ) (rep : List ℕ)
    (hmem : rep ∈ E19PaddingClassify.repsOf ty) :
    coreTy (coreIndexOfTypeRep ty rep).1 = ty :=
  (coreIndexOfTypeRep_correct ty rep hmem).1

theorem coreIndexOfTypeRep_pad_eq (ty : ℕ) (rep : List ℕ)
    (hmem : rep ∈ E19PaddingClassify.repsOf ty) :
    coreRepPad (coreIndexOfTypeRep ty rep).1 = rep :=
  (coreIndexOfTypeRep_correct ty rep hmem).2

theorem child_designFinset_eq_parent_of_mem (ty : ℕ) (rep : List ℕ)
    (hmem : rep ∈ E19PaddingClassify.repsOf ty) :
    designFinset ty = E19PaddingClassify.designFinset ty := by
  by_cases h10 : ty < 10
  · interval_cases ty <;> simp [E19PaddingClassify.repsOf] at hmem <;> decide
  · have hne4 : ty ≠ 4 := by omega
    have hne6 : ty ≠ 6 := by omega
    have hne7 : ty ≠ 7 := by omega
    have hne8 : ty ≠ 8 := by omega
    have hne9 : ty ≠ 9 := by omega
    simp [E19PaddingClassify.repsOf, hne4, hne6, hne7, hne8, hne9] at hmem

theorem core_canonical_blocks_linear (ci : Fin 15) :
    ∀ i j : Fin 6, i ≠ j → ((coreCanonicalBlocks ci i) ∩ (coreCanonicalBlocks ci j)).card ≤ 1 := by
  intro i j hij
  fin_cases ci <;> fin_cases i <;> fin_cases j <;> simp at hij <;> decide

end E19CoreRepresentativeIndex
