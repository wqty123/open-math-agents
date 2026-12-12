import E19m.Sat

open Finset E19Atomic E19AtomicMask

namespace E19LegalBitsReflect
open E19Sat

/-- Reverse direction of executable insertion legality: decoded masks satisfy the
semantic size, pairwise-intersection and cost conditions. -/
theorem legal_of_legalBits {bs : List ℕ} {b : ℕ}
    (hw : wfBlocks bs = true) (hb : b < 8192)
    (h : legalBits bs b = true) :
    Legal (bs.toFinset.image (decode 13)) (decode 13 b) := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨_hbnd, h3⟩, h5⟩, hlin⟩, hcost⟩
  have hbwf : ∀ u ∈ bs, u < 8192 := by
    have hw' := hw
    simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw'
    exact hw'.1
  refine ⟨?_,?_,?_, ?_⟩
  · rw [card_decode]
    exact h3
  · rw [card_decode]
    exact h5
  · intro U hU
    rw [Finset.mem_image] at hU
    rcases hU with ⟨u, hu, rfl⟩
    have huList := List.mem_toFinset.mp hu
    have hu13 : u < 8192 := hbwf u huList
    have hz : clear (b &&& u) = 0 := beq_iff_eq.mp (hlin u huList)
    have hzt : (clear (b &&& u) == 0) = true := beq_iff_eq.mpr hz
    rw [clear_zero_test] at hzt
    have hcnt : count (b &&& u) ≤ 1 := of_decide_eq_true hzt
    have henc : encode (decode 13 b ∩ decode 13 u) = b &&& u := by
      rw [encode_inter, encode_decode hb, encode_decode hu13]
    have hcard : (decode 13 b ∩ decode 13 u).card = count (b &&& u) := by
      rw [← count_encode (decode 13 b ∩ decode 13 u), henc]
    rw [hcard]
    exact hcnt
  · rw [← costL_eq hw]
    have hp : popc b = (decode 13 b).card := (card_decode b).symm
    rw [hp] at hcost
    exact hcost

/-- Exact reflection of executable insertion legality for a well-formed encoded row list. -/
theorem legalBits_iff_legal {bs : List ℕ} {b : ℕ}
    (hw : wfBlocks bs = true) (hb : b < 8192) :
    legalBits bs b = true ↔
      Legal (bs.toFinset.image (decode 13)) (decode 13 b) := by
  constructor
  · exact legal_of_legalBits hw hb
  · intro h
    have henc : encode (decode 13 b) = b := encode_decode hb
    have h' : Legal (bs.toFinset.image (decode 13)) (decode 13 (encode (decode 13 b))) := by
      rwa [decode_encode]
    have hbv := legalBits_of_legal hw h'
    simpa [henc] using hbv

#print axioms legal_of_legalBits
#print axioms legalBits_iff_legal

end E19LegalBitsReflect
