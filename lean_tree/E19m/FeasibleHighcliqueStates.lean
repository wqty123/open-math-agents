import E19m.HighcliqueLegality
import E19m.AnchoredReachability

/-!
Broad feasible-state catalog for the highclique exact-support branch.

This catalog deliberately does not quotient by vertex permutations.  One-step closure is
therefore purely mathematical: legality already contains all cost/support/linearity
constraints needed for insertion feasibility.  Finite terminal enumeration completeness is
*not* claimed here.
-/

namespace E19FeasibleHighcliqueStates

open Finset
open E19HighcliqueLegality
open E19SupportReachability

def FeasibleHighclique (T : ℕ) (S : Finset (Finset (Fin 13))) : Prop :=
  (∀ A ∈ S, 3 ≤ A.card ∧ A.card ≤ 5) ∧
  (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) ∧
  familyCost S ≤ 23 ∧
  (familySupport S).card ≤ T ∧
  T ≤ (familySupport S).card + 3 * ((23 - familyCost S) / 2)

theorem familyCost_image_perm (S : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13) :
    familyCost (S.image (Finset.map e.toEmbedding)) = familyCost S := by
  classical
  unfold familyCost
  rw [Finset.sum_image]
  · simp [excessCost]
  · intro A _ B _ h
    exact Finset.map_injective e.toEmbedding h

theorem familySupport_image_perm (S : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13) :
    familySupport (S.image (Finset.map e.toEmbedding)) =
      (familySupport S).map e.toEmbedding := by
  ext x
  constructor
  · intro hx
    rw [familySupport, Finset.mem_biUnion] at hx
    obtain ⟨A,hA,hxA⟩ := hx
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    change x ∈ B.map e.toEmbedding at hxA
    rw [Finset.mem_map] at hxA
    obtain ⟨y,hyB,rfl⟩ := hxA
    apply Finset.mem_map.mpr
    exact ⟨y, by rw [familySupport]; exact Finset.mem_biUnion.mpr ⟨B,hB,hyB⟩, rfl⟩
  · intro hx
    rw [Finset.mem_map] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [familySupport, Finset.mem_biUnion] at hy
    obtain ⟨B,hB,hyB⟩ := hy
    rw [familySupport, Finset.mem_biUnion]
    refine ⟨B.map e.toEmbedding, Finset.mem_image.mpr ⟨B,hB,rfl⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨y,hyB,rfl⟩

theorem card_familySupport_image_perm (S : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13) :
    ((S.image (Finset.map e.toEmbedding)).biUnion id).card = (S.biUnion id).card := by
  rw [← familySupport, ← familySupport, familySupport_image_perm, Finset.card_map]

theorem feasibleHighclique_image_perm {T : ℕ} {S : Finset (Finset (Fin 13))}
    (h : FeasibleHighclique T S) (e : Fin 13 ≃ Fin 13) :
    FeasibleHighclique T (S.image (Finset.map e.toEmbedding)) := by
  classical
  obtain ⟨hsize,hlin,hcost,hsup,hreach⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    simpa using hsize B hB
  · intro A hA B hB hne
    obtain ⟨A0,hA0,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B0,hB0,rfl⟩ := Finset.mem_image.mp hB
    have hne0 : A0 ≠ B0 := by
      intro hEq
      apply hne
      rw [hEq]
    rw [← Finset.map_inter, Finset.card_map]
    exact hlin A0 hA0 B0 hB0 hne0
  · rw [familyCost_image_perm]
    exact hcost
  · rw [familySupport_image_perm, Finset.card_map]
    exact hsup
  · rw [familySupport_image_perm, Finset.card_map, familyCost_image_perm]
    exact hreach

theorem feasibleHighclique_insert_of_legal {T : ℕ}
    {W : Finset (Finset (Fin 13))} {B : Finset (Fin 13)}
    (hW : FeasibleHighclique T W) (hB : LegalHighclique T W B) :
    FeasibleHighclique T (insert B W) := by
  classical
  obtain ⟨hsize,hlin,hcost,hsup,hreach⟩ := hW
  obtain ⟨hBlo,hBhi,hBlin,hBinsCost,hBinsSup,hBinsReach⟩ := hB
  refine ⟨?_,?_,hBinsCost,hBinsSup,hBinsReach⟩
  · intro A hA
    rw [Finset.mem_insert] at hA
    rcases hA with rfl | hA
    · exact ⟨hBlo,hBhi⟩
    · exact hsize A hA
  · intro A hA C hC hne
    rw [Finset.mem_insert] at hA hC
    rcases hA with rfl | hA
    · rcases hC with rfl | hC
      · exact absurd rfl hne
      · exact hBlin C hC
    · rcases hC with rfl | hC
      · rw [Finset.inter_comm]
        exact hBlin A hA
      · exact hlin A hA C hC hne

/-- The broad feasible catalog, as a subtype-indexed `states` function. -/
def feasibleStates (T : ℕ) : {S : Finset (Finset (Fin 13)) // FeasibleHighclique T S} →
    Finset (Finset (Fin 13)) := fun i => i.1

theorem map_symm_map_eq_self (e : Fin 13 ≃ Fin 13) (A : Finset (Fin 13)) :
    (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
  ext x
  simp

theorem image_perm_eq_self_trans {S W : Finset (Finset (Fin 13))} (e : Fin 13 ≃ Fin 13)
    (h : S = W.image (Finset.map e.toEmbedding)) :
    W = S.image (Finset.map e.symm.toEmbedding) := by
  rw [h]
  ext A
  constructor
  · intro hA
    apply Finset.mem_image.mpr
    exact ⟨A.map e.toEmbedding, Finset.mem_image.mpr ⟨A,hA,rfl⟩, map_symm_map_eq_self e A⟩
  · intro hA
    obtain ⟨C,hC,hCA⟩ := Finset.mem_image.mp hA
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hC
    have hid := map_symm_map_eq_self e B
    have : A = B := by
      rw [← hCA, hid]
    rw [this]
    exact hB

theorem legalStepProp_feasibleStates (T : ℕ) :
    AnchoredInduction.legalStepProp (feasibleStates T) (LegalHighclique T) := by
  classical
  intro i W e hS B hlegal
  have hWeq : W = i.1.image (Finset.map e.symm.toEmbedding) :=
    image_perm_eq_self_trans e hS
  have hWfeas0 : FeasibleHighclique T W := by
    rw [hWeq]
    exact feasibleHighclique_image_perm i.2 e.symm
  have hins : FeasibleHighclique T (insert B W) :=
    feasibleHighclique_insert_of_legal hWfeas0 hlegal
  let S1 := (insert B W).image (Finset.map e.toEmbedding)
  have hS1 : FeasibleHighclique T S1 := feasibleHighclique_image_perm hins e
  refine ⟨⟨S1,hS1⟩, e, rfl⟩

#print axioms E19FeasibleHighcliqueStates.legalStepProp_feasibleStates

end E19FeasibleHighcliqueStates
