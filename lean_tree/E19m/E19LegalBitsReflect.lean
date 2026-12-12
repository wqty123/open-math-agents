import E19m.Sat

namespace E19LegalBitsReflect

open Finset E19Atomic E19AtomicMask E19Sat

/-- Boolean `legalBits` is not merely consistent with semantic legality: for well-formed
13-bit block lists it reflects it.  This direction is needed when the kernel replay uses
bit/mask computation as evidence. -/
theorem legal_of_legalBits {bs : List ℕ} (hw : wfBlocks bs = true) {b : ℕ}
    (h : legalBits bs b = true) :
    Legal (bs.toFinset.image (decode 13)) (decode 13 b) := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hbnd, h3⟩, h5⟩, hpair⟩, hcost⟩
  have hb : ∀ u ∈ bs, u < 8192 := by
    have hw' := hw
    simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw'
    exact hw'.1
  have hb13 : b < 2 ^ 13 := hbnd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp := card_decode b
    omega
  · have hp := card_decode b
    omega
  · intro U hU
    rw [mem_image] at hU
    rcases hU with ⟨u, hu, rfl⟩
    have hu13 : u < 2 ^ 13 := hb u (List.mem_toFinset.mp hu)
    have hcapbool := hpair u (List.mem_toFinset.mp hu)
    rw [clear_zero_test] at hcapbool
    have hcap : count (b &&& u) ≤ 1 := of_decide_eq_true hcapbool
    have henc : encode (decode 13 b ∩ decode 13 u) = b &&& u := by
      rw [encode_inter, encode_decode hb13, encode_decode hu13]
    have hcard : (decode 13 b ∩ decode 13 u).card = count (b &&& u) := by
      rw [← count_encode (decode 13 b ∩ decode 13 u), henc]
    rw [hcard]
    exact hcap
  · have hcost' := hcost
    rw [costL_eq hw, ← card_decode b] at hcost'
    exact hcost'

theorem legalBits_iff_legal {bs : List ℕ} (hw : wfBlocks bs = true) {b : ℕ}
    (hbnd : b < 8192) :
    legalBits bs b = true ↔
      Legal (bs.toFinset.image (decode 13)) (decode 13 b) := by
  constructor
  · exact legal_of_legalBits hw
  · intro h
    have henc : encode (decode 13 b) = b := encode_decode hbnd
    rw [← henc]
    exact legalBits_of_legal hw h

#print axioms legalBits_iff_legal

#print axioms legal_of_legalBits

end E19LegalBitsReflect
