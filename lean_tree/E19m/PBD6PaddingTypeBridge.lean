import E19m.PBD6PaddingAlignment
import E19m.PBD6Sat
import E19m.PBD6Census
import E19m.PaddingForwardTransport

/-!
Semantic bridge from exact PBD census rows to the type-indexed padding design family.
The raw row alignment is list-level; this file converts bit-mask decoding and list-to-set
order so downstream positive inversion can use `states ni = designFinset ty`.
-/

namespace E19PBD6PaddingTypeBridge

open Finset E19AtomicMask E19PBD6Data E19PBD6Sat E19PBD6Census E19PBD6PaddingAlignment
open E19PaddingClassify E19PaddingForwardTransport

theorem maskToFinset_eq_decode6 (m : ℕ) :
    maskToFinset m = decode 6 m := by
  ext i
  simp [maskToFinset, decode, bit_eq_one_iff_testBit]

theorem designFinset_eq_image_decode (ty : ℕ) :
    designFinset ty = ((designOf ty).toFinset.image (decode 6)) := by
  unfold designFinset
  rw [list_map_toFinset]
  rw [show maskToFinset = decode 6 from funext maskToFinset_eq_decode6]

theorem paddingDesignMasks_eq_designOf (ty : ℕ) (hty : ty < 10) :
    paddingDesignMasks ty = designOf ty := by
  interval_cases ty <;> rfl

theorem exists_type_of_exact_node {n : ℕ} (hn : n ∈ exactIndices) :
    ∃ ty : ℕ, ty < 10 ∧ exactIndices.getD ty 0 = n := by
  unfold exactIndices at hn
  simp at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩
  · exact ⟨7, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨9, by decide, rfl⟩

theorem state_eq_padding_designFinset_of_exact_type
    (ni : Fin nodes.length) (ty : ℕ)
    (hty : ty < 10)
    (hni : exactIndices.getD ty 0 = ni.val) :
    states ni = designFinset ty := by
  have hrow := exact_row_eq_padding_design ty hty
  rw [hni] at hrow
  unfold states stateOf
  rw [designFinset_eq_image_decode]
  congr 1
  rw [paddingDesignMasks_eq_designOf ty hty] at hrow
  exact congrArg List.toFinset hrow

#print axioms state_eq_padding_designFinset_of_exact_type
#print axioms exists_type_of_exact_node

end E19PBD6PaddingTypeBridge
