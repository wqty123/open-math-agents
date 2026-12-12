import BitplaneFixedColoringReflection
open BitplaneFixedColoringReflection BitplaneCount4 BitplaneScanLogic
theorem laneBit_foldOrB_false_all (xs:List Nat) (lane:Nat)
 (h:laneBit (foldOrB xs) lane=false) : ∀ x∈xs, laneBit x lane=false := by
  rw [laneBit_foldOrB] at h
  rw [List.any_eq_false] at h
  intro x hx
  have hn := h x hx
  cases hb : laneBit x lane
  · rfl
  · contradiction
#print axioms laneBit_foldOrB_false_all
