import Order8ShapeExactness
import Order8CoverProfileGlue
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Order8BitDFS
open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open ExactCoverTreeReflection

/-- A row incidence digit is the vertex-membership indicator of the represented clique. -/
theorem row_incidence_digit_eq_indicator (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) (v : Fin 8) :
    anib (candIncAdd.getD (rowOfClique C hcard2 hcard5 hclique).val 0) v.val =
      if v ∈ C then 1 else 0 := by
  have hspec := rowOfClique_spec C hcard2 hcard5 hclique
  rw [hspec.2.2.1]
  rw [← bitwise_nib_eq_anib]
  exact incAddOf_nib_vertexMaskOfFinset C hcard2 hcard5 hclique v

#print axioms row_incidence_digit_eq_indicator

/-- Vertex-coordinate incidence sums reindex exactly to the semantic incidence profile. -/
theorem rowIndexed_incidence_digit_sum_eq_incidenceAt
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) (v : Fin 8) :
    (∑ r ∈ rowIndexedFamily F, anib (candIncAdd.getD r.val 0) v.val) =
      incidenceAt F v := by
  rw [sum_rowIndexedFamily F hclique hsize (fun r => anib (candIncAdd.getD r.val 0) v.val)]
  rw [incidenceAt_eq_sum_indicator]
  apply Finset.sum_congr rfl
  intro C hC
  have hclC : isCliqueMask (vertexMaskOfFinset C) = true :=
    (isCliqueMask_vertexMask_iff_isOrder8Clique C).mpr (hclique C hC)
  rw [rowOfCliqueTotal_eq_rowOfClique C (hsize C hC).1 (hsize C hC).2 hclC]
  exact row_incidence_digit_eq_indicator C (hsize C hC).1 (hsize C hC).2 hclC v

#print axioms rowIndexed_incidence_digit_sum_eq_incidenceAt

theorem inc_unit_le_pow16_seven (vm i : Nat) (hi : i ≤ 7) :
    (if bitNat vm i then 1 <<< (4*i) else 0) ≤ 16^7 := by
  split_ifs with h
  · rw [Nat.one_shiftLeft]
    have hp : 2^(4*i) ≤ 2^(4*7) :=
      Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.mul_le_mul_left 4 hi)
    calc
      2^(4*i) ≤ 2^(4*7) := hp
      _ = 16^7 := by norm_num [show 16 = 2^4 by decide, ← Nat.pow_mul]
  · omega

theorem incAddOf_lt_pow16_eight (vm : Nat) : incAddOf vm < 16^8 := by
  unfold incAddOf
  have h0 := inc_unit_le_pow16_seven vm 0 (by decide)
  have h1 := inc_unit_le_pow16_seven vm 1 (by decide)
  have h2 := inc_unit_le_pow16_seven vm 2 (by decide)
  have h3 := inc_unit_le_pow16_seven vm 3 (by decide)
  have h4 := inc_unit_le_pow16_seven vm 4 (by decide)
  have h5 := inc_unit_le_pow16_seven vm 5 (by decide)
  have h6 := inc_unit_le_pow16_seven vm 6 (by decide)
  have h7 := inc_unit_le_pow16_seven vm 7 (by decide)
  calc
    (if bitNat vm 0 then 1 <<< (4*0) else 0) + (if bitNat vm 1 then 1 <<< (4*1) else 0) +
      (if bitNat vm 2 then 1 <<< (4*2) else 0) + (if bitNat vm 3 then 1 <<< (4*3) else 0) +
      (if bitNat vm 4 then 1 <<< (4*4) else 0) + (if bitNat vm 5 then 1 <<< (4*5) else 0) +
      (if bitNat vm 6 then 1 <<< (4*6) else 0) + (if bitNat vm 7 then 1 <<< (4*7) else 0)
        ≤ 8 * 16^7 := by omega
    _ < 16^8 := by norm_num

#print axioms incAddOf_lt_pow16_eight

theorem incAddOf_anib_eq_zero_of_eight_le (vm : Nat) {i : Nat} (hi : 8 ≤ i) :
    anib (incAddOf vm) i = 0 := by
  apply anib_eq_zero_of_lt_pow16
  have hp : 16^8 ≤ 16^i := Nat.pow_le_pow_right (by decide : 16 > 0) hi
  exact lt_of_lt_of_le (incAddOf_lt_pow16_eight vm) hp

theorem rowIndexed_incidence_digit_sum_eq_zero_of_eight_le
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    {i : Nat} (hi : 8 ≤ i) :
    (∑ r ∈ rowIndexedFamily F, anib (candIncAdd.getD r.val 0) i) = 0 := by
  rw [sum_rowIndexedFamily F hclique hsize (fun r => anib (candIncAdd.getD r.val 0) i)]
  apply Finset.sum_eq_zero
  intro C hC
  have hclC : isCliqueMask (vertexMaskOfFinset C) = true :=
    (isCliqueMask_vertexMask_iff_isOrder8Clique C).mpr (hclique C hC)
  rw [rowOfCliqueTotal_eq_rowOfClique C (hsize C hC).1 (hsize C hC).2 hclC]
  have hspec := rowOfClique_spec C (hsize C hC).1 (hsize C hC).2 hclC
  rw [hspec.2.2.1]
  exact incAddOf_anib_eq_zero_of_eight_le (vertexMaskOfFinset C) hi

theorem rowIndexed_aux_coordinate_bound
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5) (i : Nat) :
    anib 0 i + (∑ r ∈ rowIndexedFamily F, anib (candIncAdd.getD r.val 0) i) ≤ 5 := by
  by_cases hi : i < 8
  · let v : Fin 8 := ⟨i,hi⟩
    have hsum := rowIndexed_incidence_digit_sum_eq_incidenceAt F hclique hsize v
    have hzero : anib 0 i = 0 := by simp [anib]
    rw [hzero, zero_add]
    change (∑ r ∈ rowIndexedFamily F, anib (candIncAdd.getD r.val 0) v.val) ≤ 5
    rw [hsum]
    exact hinc v
  · have hi8 : 8 ≤ i := Nat.le_of_not_lt hi
    rw [rowIndexed_incidence_digit_sum_eq_zero_of_eight_le F hclique hsize hi8]
    simp [anib]

#print axioms rowIndexed_aux_coordinate_bound

end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open ExactCoverTreeReflection

/-- No-carry digit expansion of the packed scalar incidence accumulator. -/
theorem rowIndexed_aux_scalar_digit_expansion
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5) (i : Nat) :
    anib (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) i =
      ∑ r ∈ rowIndexedFamily F, anib (candIncAdd.getD r.val 0) i := by
  have hbound : ∀ j, anib 0 j +
      (∑ r ∈ rowIndexedFamily F, anib (candIncAdd.getD r.val 0) j) ≤ 5 :=
    rowIndexed_aux_coordinate_bound F hclique hsize hinc
  have h := anib_finset_sum_of_digitwise_bounded
    (packed := fun r : Fin 79 => candIncAdd.getD r.val 0)
    (vec := fun r : Fin 79 => fun j => anib (candIncAdd.getD r.val 0) j)
    (hvec := by intro r j; rfl)
    (bound := fun _ => 5) (hbbase := by intro j; decide)
    (x := 0) (T := rowIndexedFamily F) hbound i
  simpa [anib] using h

#print axioms rowIndexed_aux_scalar_digit_expansion
end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open ExactCoverTreeReflection

theorem rowIndexed_aux_scalar_digit_eq_incidenceAt
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5) (v : Fin 8) :
    anib (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) v.val =
      incidenceAt F v := by
  rw [rowIndexed_aux_scalar_digit_expansion F hclique hsize hinc v.val]
  exact rowIndexed_incidence_digit_sum_eq_incidenceAt F hclique hsize v

theorem rowIndexed_aux_incOk
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5) :
    incOk (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) = true := by
  set x := ∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0
  unfold incOk nib
  rw [bitwise_nib_eq_anib x 0, bitwise_nib_eq_anib x 1, bitwise_nib_eq_anib x 2,
    bitwise_nib_eq_anib x 3, bitwise_nib_eq_anib x 4, bitwise_nib_eq_anib x 5,
    bitwise_nib_eq_anib x 6, bitwise_nib_eq_anib x 7]
  have h0 : anib x 0 = incidenceAt F ⟨0,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨0,by decide⟩
  have h1 : anib x 1 = incidenceAt F ⟨1,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨1,by decide⟩
  have h2 : anib x 2 = incidenceAt F ⟨2,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨2,by decide⟩
  have h3 : anib x 3 = incidenceAt F ⟨3,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨3,by decide⟩
  have h4 : anib x 4 = incidenceAt F ⟨4,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨4,by decide⟩
  have h5 : anib x 5 = incidenceAt F ⟨5,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨5,by decide⟩
  have h6 : anib x 6 = incidenceAt F ⟨6,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨6,by decide⟩
  have h7 : anib x 7 = incidenceAt F ⟨7,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨7,by decide⟩
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hinc ⟨0,by decide⟩, hinc ⟨1,by decide⟩⟩, hinc ⟨2,by decide⟩⟩,
    hinc ⟨3,by decide⟩⟩, hinc ⟨4,by decide⟩⟩, hinc ⟨5,by decide⟩⟩,
    hinc ⟨6,by decide⟩⟩, hinc ⟨7,by decide⟩⟩

#print axioms rowIndexed_aux_incOk
end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open E19Order8ArithmeticGlue
open ExactCoverTreeReflection

theorem fin8_sum_explicit (f : Fin 8 → Nat) :
  ∑ i : Fin 8, f i = f ⟨0,by decide⟩ + f ⟨1,by decide⟩ + f ⟨2,by decide⟩ + f ⟨3,by decide⟩ +
    f ⟨4,by decide⟩ + f ⟨5,by decide⟩ + f ⟨6,by decide⟩ + f ⟨7,by decide⟩ := by
  rw [Fin.sum_univ_def]
  simp [List.finRange]
  ring

/-- The executable packed-incidence cost is exactly the semantic incidence-list cost. -/
theorem rowIndexed_aux_lcost_eq_incCost
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5) :
    lcost (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) =
      incCost (incidenceList F) := by
  set x := ∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0
  rw [incCost, incidenceList, List.map_map, finRange_map_sum_eq_finset_sum]
  simp only [Function.comp_apply]
  rw [fin8_sum_explicit fun i => costOf (incidenceAt F i)]
  unfold lcost costNib nib
  rw [bitwise_nib_eq_anib x 0, bitwise_nib_eq_anib x 1, bitwise_nib_eq_anib x 2,
    bitwise_nib_eq_anib x 3, bitwise_nib_eq_anib x 4, bitwise_nib_eq_anib x 5,
    bitwise_nib_eq_anib x 6, bitwise_nib_eq_anib x 7]
  have h0 : anib x 0 = incidenceAt F ⟨0,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨0,by decide⟩
  have h1 : anib x 1 = incidenceAt F ⟨1,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨1,by decide⟩
  have h2 : anib x 2 = incidenceAt F ⟨2,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨2,by decide⟩
  have h3 : anib x 3 = incidenceAt F ⟨3,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨3,by decide⟩
  have h4 : anib x 4 = incidenceAt F ⟨4,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨4,by decide⟩
  have h5 : anib x 5 = incidenceAt F ⟨5,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨5,by decide⟩
  have h6 : anib x 6 = incidenceAt F ⟨6,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨6,by decide⟩
  have h7 : anib x 7 = incidenceAt F ⟨7,by decide⟩ := by
    simpa [x] using rowIndexed_aux_scalar_digit_eq_incidenceAt F hclique hsize hinc ⟨7,by decide⟩
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
  rfl

theorem rowIndexed_auxValid
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) :
    incOk (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) = true ∧
      lcost (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) ≤ 23 := by
  constructor
  · exact rowIndexed_aux_incOk F hclique hsize hinc
  · rw [rowIndexed_aux_lcost_eq_incCost F hclique hsize hinc]
    exact hcost

#print axioms rowIndexed_aux_lcost_eq_incCost
#print axioms rowIndexed_auxValid
end Order8BitDFS
