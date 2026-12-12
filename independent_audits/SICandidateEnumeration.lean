import E19m.Sat

open Finset
open E19Sat E19AtomicMask

namespace E19SICandidateEnumeration

/-- Counting completeness of a fixed-size mask list: if it has the binomial number of
distinct 13-bit masks and every mask has exactly `k` bits, then every `k`-element vertex
set is represented.  This deliberately uses counting rather than the artifact's order. -/
theorem fixedSizeMaskList_complete (masks : List ℕ) (k : ℕ)
    (hlen : masks.length = Nat.choose 13 k)
    (hbound : ∀ m ∈ masks, m < 8192)
    (hpop : ∀ m ∈ masks, popc m = k)
    (hnodup : masks.Nodup)
    (B : Finset (Fin 13)) (hB : B.card = k) :
    encode B ∈ masks := by
  classical
  let S : Finset (Finset (Fin 13)) := masks.toFinset.image (decode 13)
  have hinj : Set.InjOn (decode 13) (masks.toFinset : Set ℕ) := dec_inj hbound
  have hcardS : S.card = Nat.choose 13 k := by
    calc S.card = masks.toFinset.card := Finset.card_image_of_injOn hinj
      _ = masks.length := List.toFinset_card_of_nodup hnodup
      _ = Nat.choose 13 k := hlen
  have hsub : S ⊆ Finset.univ.powersetCard k := by
    intro A hA
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ A, ?_⟩
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hA
    rw [card_decode]
    exact hpop m (List.mem_toFinset.mp hm)
  have htargetcard : (Finset.univ.powersetCard k : Finset (Finset (Fin 13))).card = Nat.choose 13 k := by
    rw [Finset.card_powersetCard]
    simp
  have hSeq : S = Finset.univ.powersetCard k := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [htargetcard, hcardS]
  have hmemB : B ∈ Finset.univ.powersetCard k := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ B, hB⟩
  have hmemS : B ∈ S := hSeq.symm ▸ hmemB
  obtain ⟨m, hm, hmB⟩ := Finset.mem_image.mp hmemS
  have hmleaf : m ∈ masks := List.mem_toFinset.mp hm
  have hm13 : m < 2 ^ 13 := hbound m hmleaf
  have hmenc : encode B = m := by
    rw [← hmB, encode_decode hm13]
  rwa [hmenc]

theorem choose13_size3 : Nat.choose 13 3 = 286 := by norm_num
theorem choose13_size4 : Nat.choose 13 4 = 715 := by norm_num
theorem choose13_size5 : Nat.choose 13 5 = 1287 := by norm_num

/-- The scan uses exactly sizes 3, 4, and 5. -/
def scanSize (k : ℕ) : Prop := k = 3 ∨ k = 4 ∨ k = 5

theorem fixedSizeMaskList_complete_scan (masks : List ℕ) (k : ℕ)
    (_hk : scanSize k) (hlen : masks.length = Nat.choose 13 k)
    (hbound : ∀ m ∈ masks, m < 8192) (hpop : ∀ m ∈ masks, popc m = k)
    (hnodup : masks.Nodup) (B : Finset (Fin 13)) (hB : B.card = k) :
    encode B ∈ masks :=
  fixedSizeMaskList_complete masks k hlen hbound hpop hnodup B hB

#print axioms fixedSizeMaskList_complete
#print axioms fixedSizeMaskList_complete_scan

end E19SICandidateEnumeration
