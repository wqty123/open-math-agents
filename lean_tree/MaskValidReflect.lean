import E19m.Sat
import MaskValidComputeCore
import BiglineFamilyBasic
import E19BiglineBridge
import BitplaneMaskBridge

namespace MaskValidReflect

open E19Sat E19Atomic E19AtomicMask BiglineFamilyBasic
open Finset

theorem wfBlocks_bounds_local {bs : List Nat} (hw : wfBlocks bs = true) :
    ∀ m ∈ bs, m < 8192 := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  exact hw.1

theorem wfBlocks_nodup_local {bs : List Nat} (hw : wfBlocks bs = true) : bs.Nodup := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  exact hw.2

theorem count_inter_le_one_of_pairwiseLinearBits {bs : List Nat}
    (h : pairwiseLinearBits bs = true) :
    ∀ a ∈ bs, ∀ b ∈ bs, a ≠ b → count (a &&& b) ≤ 1 := by
  induction bs with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [pairwiseLinearBits, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨hx, hxs⟩
    intro a ha b hb hab
    rw [List.mem_cons] at ha hb
    rcases ha with rfl | haxs
    · rcases hb with rfl | hbxs
      · contradiction
      · have hh := hx b hbxs
        rw [clear_zero_test] at hh
        exact of_decide_eq_true hh
    · rcases hb with rfl | hbxs
      · have hh := hx a haxs
        rw [clear_zero_test] at hh
        have hc : count _ ≤ 1 := of_decide_eq_true hh
        rw [Nat.and_comm] at hc
        exact hc
      · exact ih hxs a haxs b hbxs hab

theorem pairwise_linear_of_pairwiseLinearBits {bs : List Nat}
    (hw : wfBlocks bs = true) (h : pairwiseLinearBits bs = true) :
    LinearFamily (bs.toFinset.image (decode 13)) := by
  intro A hA B hB hne
  rw [mem_image] at hA hB
  rcases hA with ⟨a, ha, rfl⟩
  rcases hB with ⟨b, hb, rfl⟩
  have hbnd := wfBlocks_bounds_local hw
  have ha13 : a < 2 ^ 13 := hbnd a (List.mem_toFinset.mp ha)
  have hb13 : b < 2 ^ 13 := hbnd b (List.mem_toFinset.mp hb)
  have habmask : a ≠ b := by
    intro hmask
    apply hne
    rw [hmask]
  have hcnt := count_inter_le_one_of_pairwiseLinearBits h a
    (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) habmask
  have henc : encode (decode 13 a ∩ decode 13 b) = a &&& b := by
    rw [encode_inter, encode_decode ha13, encode_decode hb13]
  have hcard : (decode 13 a ∩ decode 13 b).card = count (a &&& b) := by
    rw [← count_encode (decode 13 a ∩ decode 13 b), henc]
  rw [hcard]
  exact hcnt

theorem sizeRange_of_sizeRangeBits {bs : List Nat} (h : sizeRangeBits bs = true) :
    SizeRange (bs.toFinset.image (decode 13)) := by
  simp only [sizeRangeBits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro L hL
  rw [mem_image] at hL
  rcases hL with ⟨b, hb, rfl⟩
  have hb' := h b (List.mem_toFinset.mp hb)
  rw [card_decode]
  exact hb'

theorem validBigline_of_validBlocksBits {bs : List Nat}
    (h : validBlocksBits bs = true) :
    ValidBigline (bs.toFinset.image (decode 13)) := by
  simp only [validBlocksBits, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hw, hsize⟩, hcost⟩, hpair⟩
  refine ⟨sizeRange_of_sizeRangeBits hsize,
    pairwise_linear_of_pairwiseLinearBits hw hpair, ?_⟩
  have hcostL : costL bs = costF (bs.toFinset.image (decode 13)) := costL_eq hw
  have hfam : familyCost (bs.toFinset.image (decode 13)) =
      costF (bs.toFinset.image (decode 13)) :=
    E19BiglineBridge.familyCost_eq_costF _ (sizeRange_of_sizeRangeBits hsize)
  rw [hfam, ← hcostL]
  exact hcost

#print axioms validBigline_of_validBlocksBits

theorem wfBlocks_of_validBlocksBits {bs : List Nat}
    (h : validBlocksBits bs = true) : wfBlocks bs = true := by
  simp only [validBlocksBits, Bool.and_eq_true] at h
  exact h.1.1.1

#print axioms wfBlocks_of_validBlocksBits

end MaskValidReflect
