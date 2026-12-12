import E19m.TerminalColoringBridge
import E19m.SplitCompute
import E19m.GroupBits

namespace TerminalCompleteBlocksReflection

open Finset E19TerminalColoringBridge E19Split E19AtomicMask

theorem decode_pairMask13 {i j : Nat} (hi : i < j) (hj : j < 13) :
    decode 13 (E19Split.pairMask (i,j)) = {⟨i, by omega⟩, ⟨j,hj⟩} := by
  ext x
  simp only [decode, mem_filter, mem_univ, true_and]
  rw [show E19Split.pairMask (i,j) = (1 <<< i) ||| (1 <<< j) by rfl]
  rw [E19AtomicMask.pairMask_bit]
  simp
  constructor
  · intro h
    rcases h with h|h
    · left
      ext
      exact h
    · right
      ext
      exact h
  · intro h
    rcases h with h|h
    · left
      exact congrArg Fin.val h
    · right
      exact congrArg Fin.val h

theorem card_decode_pairMask13 {i j : Nat} (hi : i < j) (hj : j < 13) :
    (decode 13 (E19Split.pairMask (i,j))).card = 2 := by
  rw [decode_pairMask13 hi hj]
  exact Finset.card_pair (by
    intro hEq
    have hv := congrArg Fin.val hEq
    simp at hv
    omega)

theorem pairMask13_lt (i j : Nat) (hi : i < 13) (hj : j < 13) :
    E19Split.pairMask (i,j) < 2^13 := by
  unfold E19Split.pairMask E19Split.bit
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
  exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) hi)
    (Nat.pow_lt_pow_right (by decide) hj)

theorem pair_linear_of_not_covered {large : List Nat} {i j : Nat}
    (hi : i < j) (hj : j < 13)
    (hzero : coverCount large (E19Split.pairMask (i,j)) = 0) :
    ∀ U ∈ large.toFinset.image (decode 13),
      ((decode 13 (E19Split.pairMask (i,j))) ∩ U).card ≤ 1 := by
  intro U hU
  rw [Finset.mem_image] at hU
  rcases hU with ⟨m,hm,rfl⟩
  have hnotmem : m ∉ large.filter fun b => covers b (E19Split.pairMask (i,j)) := by
    intro hx
    have hpos : 0 < coverCount large (E19Split.pairMask (i,j)) := by
      unfold coverCount
      exact List.length_pos_iff_exists_mem.mpr ⟨m,hx⟩
    omega
  rw [List.mem_filter] at hnotmem
  push_neg at hnotmem
  have hncov := hnotmem (List.mem_toFinset.mp hm)
  simp [covers, decide_eq_true_eq] at hncov
  have hne : (E19Split.pairMask (i,j)) &&& m ≠ E19Split.pairMask (i,j) := hncov
  have hinter : decode 13 ((E19Split.pairMask (i,j)) &&& m) =
      decode 13 (E19Split.pairMask (i,j)) ∩ decode 13 m := by
    simpa using E19GroupBits.decode_and13 (E19Split.pairMask (i,j)) m
  rw [← hinter]
  have hsubset : decode 13 ((E19Split.pairMask (i,j)) &&& m) ⊆
      decode 13 (E19Split.pairMask (i,j)) := by
    intro x hx
    simp only [decode, mem_filter, mem_univ, true_and] at hx ⊢
    rw [Nat.testBit_and] at hx
    simp only [Bool.and_eq_true] at hx
    exact hx.1
  have hneSet : decode 13 ((E19Split.pairMask (i,j)) &&& m) ≠
      decode 13 (E19Split.pairMask (i,j)) := by
    intro hd
    apply hne
    have hp13 := pairMask13_lt i j (by omega) hj
    have hand13 : (E19Split.pairMask (i,j)) &&& m < 2^13 := by
      have hle : (E19Split.pairMask (i,j)) &&& m ≤ E19Split.pairMask (i,j) := Nat.and_le_left
      omega
    have he := congrArg encode hd
    rw [encode_decode hand13, encode_decode hp13] at he
    exact he
  have hp2 : (decode 13 (E19Split.pairMask (i,j))).card = 2 := card_decode_pairMask13 hi hj
  have hltcard : (decode 13 ((E19Split.pairMask (i,j)) &&& m)).card < 2 := by
    have hsne : decode 13 ((E19Split.pairMask (i,j)) &&& m) ⊂
        decode 13 (E19Split.pairMask (i,j)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsubset,hneSet⟩
    have hlt := Finset.card_lt_card hsne
    rw [hp2] at hlt
    exact hlt
  omega

theorem eligible_completeBlock {large : List Nat} {A : Finset (Fin 13)}
    (hA : A ∈ (completeBlocks 13 large).toFinset.image (decode 13)) :
    eligibleLike (large.toFinset.image (decode 13)) A := by
  rw [Finset.mem_image] at hA
  rcases hA with ⟨m,hm,rfl⟩
  have hmcomp : m ∈ large ++ implicitPairBlocks 13 large := by
    simpa [completeBlocks] using List.mem_toFinset.mp hm
  rw [List.mem_append] at hmcomp
  rcases hmcomp with hmLarge | hmImp
  · left
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hmLarge)
  · right
    unfold implicitPairBlocks at hmImp
    rw [List.mem_filterMap] at hmImp
    rcases hmImp with ⟨ij,hijmem,hcond⟩
    cases hcov : coverCount large (E19Split.pairMask ij) <;>
      simp [hcov] at hcond
    rcases hcond with rfl
    have hpair : ij ∈ pairIndicesX 13 := hijmem
    have hijord : ij.1 < ij.2 ∧ ij.2 < 13 := by
      -- direct structural fact for pairIndicesX
      unfold pairIndicesX at hpair
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hpair
      rcases hpair with ⟨i,hi,j,hj,hij⟩
      subst ij
      simp at hj
      omega
    refine ⟨card_decode_pairMask13 hijord.1 hijord.2, ?_⟩
    exact pair_linear_of_not_covered hijord.1 hijord.2 hcov

theorem properColoring_completeBlocks_of_terminalCertificate
    {large : List Nat}
    (hterm : TerminalCertificateColoring (large.toFinset.image (decode 13))) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  rcases hterm with ⟨c,hc⟩
  refine ⟨c,?_⟩
  intro A B hA hB hne hmeet
  exact hc A B (eligible_completeBlock hA) (eligible_completeBlock hB) hne hmeet

end TerminalCompleteBlocksReflection
