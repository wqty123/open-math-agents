import E19m.Mod
import SplitCertificateNatTransport
import LinearSpacePuncturedCompletion

/-!
Pure representation lemmas relating split-certificate mask completion to abstract
`completionIn` completion.
-/

namespace SplitCertificateCompletionRepresentation

open Finset
open scoped Classical
open E19AtomicMask
open SplitCert
open SplitCertSoundness
open SplitCertificateNatTransport
open LinearSpacePuncturedCompletion

theorem mem_pairMasks_iff (n m : Nat) :
    m ∈ pairMasks n ↔ ∃ i j : Nat, i < j ∧ j < n ∧ m = (1 <<< i) ||| (1 <<< j) := by
  rw [pairMasks, List.mem_flatMap]
  constructor
  · rintro ⟨j,hj,hm⟩
    rw [List.mem_range] at hj
    rcases List.mem_map.mp hm with ⟨i,hi,rfl⟩
    rw [List.mem_range] at hi
    exact ⟨i,j,hi,hj,rfl⟩
  · rintro ⟨i,j,hij,hjn,rfl⟩
    exact ⟨j,List.mem_range.mpr hjn,List.mem_map.mpr ⟨i,List.mem_range.mpr hij,rfl⟩⟩

theorem encode_mem_pairMasks_iff_card2 {n : Nat} (A : Finset (Fin n)) :
    encode A ∈ pairMasks n ↔ A.card = 2 := by
  constructor
  · intro hm
    rcases (mem_pairMasks_iff n (encode A)).mp hm with ⟨i,j,hij,hjn,hm⟩
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft] at hm
    exact (pair_mask_iff A).mpr ⟨⟨i,hij.trans hjn⟩,⟨j,hjn⟩,hij,hm⟩
  · intro hcard
    rcases (pair_mask_iff A).mp hcard with ⟨i,j,hij,hm⟩
    rw [← Nat.one_shiftLeft, ← Nat.one_shiftLeft] at hm
    exact (mem_pairMasks_iff n (encode A)).mpr ⟨i.val,j.val,hij,j.isLt,hm⟩


theorem card_inter_le_one_iff_not_subset_of_card2
    {α : Type*} [DecidableEq α] {A B : Finset α} (hcard : A.card = 2) :
    (A ∩ B).card ≤ 1 ↔ ¬ A ⊆ B := by
  constructor
  · intro hle hsub
    rw [Finset.inter_eq_left.mpr hsub, hcard] at hle
    omega
  · intro hnot
    by_contra hle
    have hge : 2 ≤ (A ∩ B).card := by omega
    have hleA : (A ∩ B).card ≤ 2 := by
      rw [← hcard]
      exact Finset.card_le_card Finset.inter_subset_left
    have hcardinter : (A ∩ B).card = 2 := by omega
    have hAcardle : A.card ≤ (A ∩ B).card := by omega
    have heq : A ∩ B = A :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left hAcardle
    have hsub : A ⊆ B := by
      intro x hx
      have hxinter : x ∈ A ∩ B := by rw [heq]; exact hx
      exact (Finset.mem_inter.mp hxinter).2
    exact hnot hsub

theorem fits_encode_iff_not_subset
    {n : Nat} (blocks : List Nat) (hb : blocks.all (· < 2 ^ n) = true)
    {A : Finset (Fin n)} (hcard : A.card = 2) :
    SplitCert.fits blocks (encode A) = true ↔
      ∀ B ∈ blocks.toFinset.image (decode n), ¬ A ⊆ B := by
  classical
  have hbound : ∀ u ∈ blocks, u < 2 ^ n := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hb
  rw [SplitCert.fits, List.all_eq_true]
  constructor
  · intro hall B hB hsub
    rcases Finset.mem_image.mp hB with ⟨u,hu,rfl⟩
    have hulist : u ∈ blocks := List.mem_toFinset.mp hu
    have huall := hall u hulist
    have hcountle : count (encode A &&& u) ≤ 1 := by
      have hceq : (E19Atomic.clear (encode A &&& u) == 0) = true := huall
      rw [clear_zero_test] at hceq
      rw [decide_eq_true_eq] at hceq
      exact hceq
    have hcardle : (A ∩ decode n u).card ≤ 1 := by
      rw [← count_encode (A ∩ decode n u)]
      rwa [encode_inter, encode_decode (hbound u hulist)]
    have hnot := (card_inter_le_one_iff_not_subset_of_card2 hcard).mp hcardle
    exact hnot hsub
  · intro hnotall u hu
    have hnot := hnotall (decode n u) (Finset.mem_image.mpr ⟨u,List.mem_toFinset.mpr hu,rfl⟩)
    have hcardle := (card_inter_le_one_iff_not_subset_of_card2 hcard).mpr hnot
    have hcountle : count (encode A &&& u) ≤ 1 := by
      rw [← count_encode (A ∩ decode n u)] at hcardle
      rwa [encode_inter, encode_decode (hbound u hu)] at hcardle
    have hceq : (E19Atomic.clear (encode A &&& u) == 0) = true := by
      rw [clear_zero_test]
      rw [decide_eq_true_eq]
      exact hcountle
    exact hceq


theorem pairMask_lt {n i j : Nat} (hij : i < j) (hj : j < n) :
    (1 <<< i) ||| (1 <<< j) < 2 ^ n := by
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  apply Nat.or_lt_two_pow
  · exact Nat.pow_lt_pow_right (by decide) (hij.trans hj)
  · exact Nat.pow_lt_pow_right (by decide) hj

theorem completionFamily_eq_completionIn
    (n : Nat) (blocks : List Nat)
    (hb : blocks.all (· < 2 ^ n) = true) :
    completionFamily n blocks =
      completionIn Finset.univ (blocks.toFinset.image (decode n)) := by
  classical
  have hbound : ∀ u ∈ blocks, u < 2 ^ n := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hb
  ext A
  rw [completionFamily]
  constructor
  · intro hA
    rcases Finset.mem_image.mp hA with ⟨m,hm,rfl⟩
    have hmline : m ∈ completionLines n blocks := List.mem_toFinset.mp hm
    rw [completionLines, List.mem_append] at hmline
    rcases hmline with hblock | hpair
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr ⟨m,List.mem_toFinset.mpr hblock,rfl⟩
    · apply Finset.mem_union.mpr
      right
      have hpf : m ∈ (pairMasks n).filter (fits blocks) := hpair
      have hpm : m ∈ pairMasks n := (List.mem_filter.mp hpf).1
      have hfit : fits blocks m = true := (List.mem_filter.mp hpf).2
      rcases (mem_pairMasks_iff n m).mp hpm with ⟨i,j,hij,hjn,hm⟩
      have hmlt : m < 2 ^ n := by
        rw [hm]
        exact pairMask_lt hij hjn
      have henc : encode (decode n m) = m := encode_decode hmlt
      have hcard : (decode n m).card = 2 := by
        rw [← encode_mem_pairMasks_iff_card2]
        rwa [henc]
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powersetCard.mpr
        constructor
        · exact Finset.subset_univ _
        · exact hcard
      · intro B hB hsub
        have hfitenc : fits blocks (encode (decode n m)) = true := by
          rwa [henc]
        have hns := (fits_encode_iff_not_subset blocks hb hcard).mp hfitenc B hB
        exact hns hsub
  · intro hA
    rcases Finset.mem_union.mp hA with hl | hp
    · apply Finset.mem_image.mpr
      rcases Finset.mem_image.mp hl with ⟨u,hu,rfl⟩
      refine ⟨u, ?_, rfl⟩
      apply List.mem_toFinset.mpr
      rw [completionLines, List.mem_append]
      exact Or.inl (List.mem_toFinset.mp hu)
    · apply Finset.mem_image.mpr
      have hpU : A ∈ Finset.univ.powersetCard 2 := (Finset.mem_filter.mp hp).1
      have hunc : ∀ B ∈ blocks.toFinset.image (decode n), ¬ A ⊆ B := (Finset.mem_filter.mp hp).2
      have hcard : A.card = 2 := (Finset.mem_powersetCard.mp hpU).2
      refine ⟨encode A, ?_, decode_encode A⟩
      apply List.mem_toFinset.mpr
      rw [completionLines, List.mem_append]
      right
      apply List.mem_filter.mpr
      constructor
      · exact (encode_mem_pairMasks_iff_card2 A).mpr hcard
      · exact (fits_encode_iff_not_subset blocks hb hcard).mpr hunc

#print axioms encode_mem_pairMasks_iff_card2
#print axioms fits_encode_iff_not_subset

/-- Positive-natural form of the representation equality.  This avoids any `completionIn`
over `ℕ` (which is not a Fintype): the abstract completion remains in `Fin 12`, and only the
final finset is transported by `posEmbedding`. -/
theorem natCompletionFamily_eq_image_completionIn
    (blocks : List Nat)
    (hb : blocks.all (· < 2 ^ 12) = true) :
    natCompletionFamily blocks =
      (completionIn Finset.univ (blocks.toFinset.image (decode 12))).image
        (Finset.map posEmbedding) := by
  rw [natCompletionFamily, completionFamily_eq_completionIn 12 blocks hb]

#print axioms completionFamily_eq_completionIn
#print axioms natCompletionFamily_eq_image_completionIn

end SplitCertificateCompletionRepresentation
