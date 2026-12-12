import E19m.E19LegalBitsReflect
import E19m.MaxDeletionWeighted
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19ValidBlocksBitsReflection

/-- Executable size-range check for all encoded blocks. -/
def validSizeBits (bs : List ℕ) : Bool :=
  bs.all fun b => decide (3 ≤ popc b) && decide (popc b ≤ 5)

/-- Executable pairwise-linearity check for all encoded blocks. -/
def validPairwiseBits (bs : List ℕ) : Bool :=
  allPairsBool bs fun a b =>
    decide (a = b) || (clear (a &&& b) == 0)

/-- Executable cost bound for encoded blocks. -/
def validCostBits (bs : List ℕ) : Bool :=
  decide (costL bs ≤ 23)

/-- Complete executable validity check for a well-formed encoded catalog state. -/
def validBlocksBits (bs : List ℕ) : Bool :=
  wfBlocks bs && validSizeBits bs && validPairwiseBits bs && validCostBits bs

theorem validSizeBits_true_of_validFam {bs : List ℕ}
    (hV : E19WeightedDegreeDeletion.ValidFam (bs.toFinset.image (decode 13))) :
    validSizeBits bs = true := by
  rw [validSizeBits, List.all_eq_true]
  intro b hb
  have hmem : decode 13 b ∈ bs.toFinset.image (decode 13) :=
    Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hb)
  have hs := hV.1 _ hmem
  rw [card_decode] at hs
  simp [hs.1, hs.2]

theorem validPairwiseBits_true_of_validFam {bs : List ℕ}
    (hwf : wfBlocks bs = true)
    (hV : E19WeightedDegreeDeletion.ValidFam (bs.toFinset.image (decode 13))) :
    validPairwiseBits bs = true := by
  rw [wfBlocks] at hwf
  rcases Bool.and_eq_true_iff.mp hwf with ⟨hbnd, _hnodup⟩
  rw [validPairwiseBits, allPairsBool, List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb
  by_cases hab : a = b
  · simp [hab]
  · have ha13 : a < 2 ^ 13 := of_decide_eq_true ((List.all_eq_true.mp hbnd) a ha)
    have hb13 : b < 2 ^ 13 := of_decide_eq_true ((List.all_eq_true.mp hbnd) b hb)
    have hmema : decode 13 a ∈ bs.toFinset.image (decode 13) :=
      Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha)
    have hmemb : decode 13 b ∈ bs.toFinset.image (decode 13) :=
      Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hb)
    have hdeq : decode 13 a ≠ decode 13 b := by
      intro hd
      have henc : encode (decode 13 a) = encode (decode 13 b) := by rw [hd]
      rw [encode_decode ha13, encode_decode hb13] at henc
      exact hab henc
    have hcap := hV.2.1 _ hmema _ hmemb hdeq
    have henc : encode (decode 13 a ∩ decode 13 b) = a &&& b := by
      rw [encode_inter, encode_decode ha13, encode_decode hb13]
    have hcard : (decode 13 a ∩ decode 13 b).card = count (a &&& b) := by
      rw [← count_encode (decode 13 a ∩ decode 13 b), henc]
    have hcnt : count (a &&& b) ≤ 1 := by rwa [hcard] at hcap
    have hz : (clear (a &&& b) == 0) = true := by
      rw [clear_zero_test]
      exact decide_eq_true_eq.mpr hcnt
    simp [hab, hz]

theorem validCostBits_true_of_validFam {bs : List ℕ}
    (hwf : wfBlocks bs = true)
    (hV : E19WeightedDegreeDeletion.ValidFam (bs.toFinset.image (decode 13))) :
    validCostBits bs = true := by
  rw [validCostBits, decide_eq_true_eq, costL_eq hwf]
  exact hV.2.2

/-- Forward reflection: successful executable validation implies semantic big-line validity. -/
theorem validFam_of_validBlocksBits {bs : List ℕ}
    (h : validBlocksBits bs = true) :
    E19WeightedDegreeDeletion.ValidFam (bs.toFinset.image (decode 13)) := by
  simp only [validBlocksBits, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hwf, hsize⟩, hpair⟩, hcost⟩
  rw [validSizeBits] at hsize
  rw [validPairwiseBits] at hpair
  rw [validCostBits] at hcost
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [Finset.mem_image] at hu
    rcases hu with ⟨b, hb, rfl⟩
    have hbList := List.mem_toFinset.mp hb
    have hs := (List.all_eq_true.mp hsize) b hbList
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [card_decode]
    exact hs
  · intro u hu v hv hne
    rw [Finset.mem_image] at hu hv
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    have haList := List.mem_toFinset.mp ha
    have hbList := List.mem_toFinset.mp hb
    have hpred : (decide (a = b) || (clear (a &&& b) == 0)) = true := by
      rw [allPairsBool] at hpair
      exact (List.all_eq_true.mp ((List.all_eq_true.mp hpair) a haList)) b hbList
    rw [Bool.or_eq_true] at hpred
    rcases hpred with heq | hz
    · have hab : a = b := of_decide_eq_true heq
      subst hab
      exact False.elim (hne rfl)
    · rw [wfBlocks] at hwf
      rcases Bool.and_eq_true_iff.mp hwf with ⟨hbnd, _hnodup⟩
      have ha13 : a < 2 ^ 13 := of_decide_eq_true ((List.all_eq_true.mp hbnd) a haList)
      have hb13 : b < 2 ^ 13 := of_decide_eq_true ((List.all_eq_true.mp hbnd) b hbList)
      rw [clear_zero_test] at hz
      have hcnt : count (a &&& b) ≤ 1 := of_decide_eq_true hz
      have henc : encode (decode 13 a ∩ decode 13 b) = a &&& b := by
        rw [encode_inter, encode_decode ha13, encode_decode hb13]
      have hcard : (decode 13 a ∩ decode 13 b).card = count (a &&& b) := by
        rw [← count_encode (decode 13 a ∩ decode 13 b), henc]
      rw [hcard]
      exact hcnt
  · have hc := of_decide_eq_true hcost
    rw [costL_eq hwf] at hc
    exact hc

/-- Exact reflection for well-formed catalog rows. -/
theorem validBlocksBits_iff_validFam {bs : List ℕ}
    (hwf : wfBlocks bs = true) :
    validBlocksBits bs = true ↔
      E19WeightedDegreeDeletion.ValidFam (bs.toFinset.image (decode 13)) := by
  constructor
  · exact validFam_of_validBlocksBits
  · intro hV
    simp only [validBlocksBits, Bool.and_eq_true]
    exact ⟨⟨⟨hwf, validSizeBits_true_of_validFam hV⟩,
      validPairwiseBits_true_of_validFam hwf hV⟩,
      validCostBits_true_of_validFam hwf hV⟩

#print axioms validFam_of_validBlocksBits
#print axioms validBlocksBits_iff_validFam

end E19ValidBlocksBitsReflection
