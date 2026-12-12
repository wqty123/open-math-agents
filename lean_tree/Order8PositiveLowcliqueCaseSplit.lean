import Order8PositiveGeometricInstantiation
import Order8CostSlackExtraBlocks

/-!
# Positive-scan unified order-8 lowclique indexed-core obstruction

This is the positive exact-cover replacement for the scalar exceptional-arithmetic case split.
It combines the positive scan contradiction in the equality case `m=8` with the cost-21 raw-min
obstruction in the strict embedding case `8<m`.
-/

namespace Order8PositiveLowcliqueCaseSplit

open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open Order8BitDFS

/-- Points occurring in at least one ambient large block. -/
def ambientPoints {α : Type*} [DecidableEq α] {m : Nat} (A : Fin m → Finset α) : Finset α :=
  Finset.univ.biUnion fun j => A j

theorem fin8_mcase_of_injective {m : Nat} {embed : Fin 8 → Fin m}
    (hinj : Function.Injective embed) : m = 8 ∨ 8 < m := by
  have hle : Fintype.card (Fin 8) ≤ Fintype.card (Fin m) :=
    Fintype.card_le_of_injective embed hinj
  simp at hle
  omega

theorem corePoints_eq_ambientPoints_of_injective_fin8
    {α : Type*} [DecidableEq α]
    (A : Fin 8 → Finset α) (embed : Fin 8 → Fin 8)
    (hinj : Function.Injective embed) :
    corePoints (fun i => A (embed i)) = ambientPoints A := by
  classical
  have hsurj : Function.Surjective embed := Finite.injective_iff_surjective.mp hinj
  apply Finset.ext
  intro p
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨i,_,hpi⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨embed i, Finset.mem_univ _, hpi⟩
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨j,_,hpj⟩
    rcases hsurj j with ⟨i,rfl⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ _, hpj⟩

/-- Unified positive-scan obstruction for a canonically aligned embedded order-8 core.
High incidence cost from the positive scan first excludes every extra ambient block, so the
embedding is necessarily the equality case `m=8`; support then transfers to the indexed core. -/
theorem no_embedded_geometry_order8_positive
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j →
      (((A (embed i)) ∩ (A (embed j))).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  classical
  let coreB : Fin 8 → Finset α := fun i => A (embed i)
  let costs : Fin m → Nat := fun j => (A j).card * ((A j).card - 1) / 2 - 1
  have hcorecost23 : (∑ i : Fin 8, ((coreB i).card * ((coreB i).card - 1) / 2 - 1)) ≤ 23 := by
    change (∑ i : Fin 8, costs (embed i)) ≤ 23
    let core : Finset (Fin m) := Finset.univ.image embed
    have hcoresum : (∑ x ∈ core, costs x) = ∑ i : Fin 8, costs (embed i) := by
      unfold core
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact hinj hab
    have hle : (∑ x ∈ core, costs x) ≤ ∑ j : Fin m, costs j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ core)
        (by intro x _ _; exact Nat.zero_le _)
    have hbudgetcost : (∑ j : Fin m, costs j) ≤ 23 := hbudget
    calc (∑ i : Fin 8, costs (embed i)) = ∑ x ∈ core, costs x := hcoresum.symm
      _ ≤ ∑ j : Fin m, costs j := hle
      _ ≤ 23 := hbudgetcost
  have harithcore := PositiveScan.positiveTree_pointCliqueCover_arithmetic coreB linear adj_iff
    (fun i => hsize (embed i)) hcorecost23
  have hci22geom : 22 ≤ E19Order8ArithmeticGlue.incCost
      (incidenceList (pointCliqueCover coreB)) := by
    rw [← PositiveScan.incCostVec_eq_incCost]
    exact harithcore.1
  have hlarge : ∀ j : Fin m, 3 ≤ (A j).card := fun j => (hsize j).1
  have hbudgetactual : (∑ j : Fin m,
      E19Order8LargeBlockCost.actualPairCost ((A j).card)) ≤ 23 := by
    simpa [E19Order8LargeBlockCost.actualPairCost] using hbudget
  have hm8 : m = 8 := by
    dsimp [coreB] at hci22geom
    exact E19Order8CostSlackExtraBlocks.eq_eight_of_incCost22
      A embed hinj linear hlarge hbudgetactual hci22geom
  subst m
  have hcoresupp : (corePoints coreB).card = 12 ∨ (corePoints coreB).card = 13 := by
    dsimp [coreB]
    rwa [corePoints_eq_ambientPoints_of_injective_fin8 A embed hinj]
  exact PositiveScan.no_pointCliqueCover_of_exact_support_positive_scan coreB linear adj_iff
    (fun i => hsize (embed i)) hcorecost23 hcoresupp

#print axioms no_embedded_geometry_order8_positive

/-- Final positive-scan obstruction for a core canonical up to relabeling. -/
theorem no_embedded_geometry_order8_of_relabelled_alignment_positive
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (halign : ∃ σ : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, i ≠ j →
      (((A (embed i)) ∩ (A (embed j))).Nonempty ↔ adjacent (σ i) (σ j) = true))
    (hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  rcases halign with ⟨σ,hσ⟩
  let embed' : Fin 8 → Fin m := fun i => embed (σ.symm i)
  have hinj' : Function.Injective embed' := hinj.comp σ.symm.injective
  have linear' : ∀ i j : Fin 8, i ≠ j →
      ((A (embed' i)) ∩ (A (embed' j))).card ≤ 1 := by
    intro i j hij
    exact linear (σ.symm i) (σ.symm j) (by
      intro h
      exact hij (σ.symm.injective h))
  have adj' : ∀ i j : Fin 8, i ≠ j →
      (((A (embed' i)) ∩ (A (embed' j))).Nonempty ↔ adjacent i j = true) := by
    intro i j hij
    have hneq : σ.symm i ≠ σ.symm j := by
      intro h
      exact hij (σ.symm.injective h)
    have h := hσ (σ.symm i) (σ.symm j) hneq
    simpa [embed'] using h
  exact no_embedded_geometry_order8_positive A embed' hinj' linear' adj'
    hsize hbudget hsupport

#print axioms no_embedded_geometry_order8_of_relabelled_alignment_positive

/-- Natural lower-size-only form: the upper size bound is derived from true pair-cost budget. -/
theorem no_embedded_geometry_order8_of_relabelled_alignment_positive_lower
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (halign : ∃ σ : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, i ≠ j →
      (((A (embed i)) ∩ (A (embed j))).Nonempty ↔ adjacent (σ i) (σ j) = true))
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  have hbudgetactual : (∑ j : Fin m,
      E19Order8LargeBlockCost.actualPairCost ((A j).card)) ≤ 23 := by
    simpa [E19Order8LargeBlockCost.actualPairCost] using hbudget
  have hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5 := by
    intro j
    exact ⟨hlarge j,
      E19Order8LargeBlockCost.ambient_block_card_le_five_of_cost23 A embed hinj hlarge
        hbudgetactual j⟩
  exact no_embedded_geometry_order8_of_relabelled_alignment_positive
    A embed hinj linear halign hsize hbudget hsupport

#print axioms no_embedded_geometry_order8_of_relabelled_alignment_positive_lower

end Order8PositiveLowcliqueCaseSplit
