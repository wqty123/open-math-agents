import Order8M9GeometricGlue
import Order8ScalarExactSupportObstruction

/-!
# Unified scalar-route order-8 lowclique indexed-core obstruction

The order-8 lowclique branch splits into exact support `12/13` (the `m=8` geometric case)
and strict embedding `8<m`.  This file combines the corresponding end-to-end obstructions.
-/

namespace Order8ScalarLowcliqueCaseSplit

open E19Order8CoverCounting E19Order8ArithmeticGlue
open Order8BitDFS Order8RawMinSemantic

/-- Unified embedded order-8 obstruction.  The first disjunct is the scalar exact-support case;
the second is the strict embedding case.  In both branches the linear order-8 core geometry is
impossible. -/
theorem no_embedded_geometry_order8
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j →
      (((A (embed i)) ∩ (A (embed j))).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hcases :
      ((corePoints (fun i => A (embed i))).card = 12 ∨
        (corePoints (fun i => A (embed i))).card = 13) ∨ 8 < m) :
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
  rcases hcases with hsupport | hm9
  · exact no_pointCliqueCover_of_exact_support_scalar coreB linear adj_iff
      (fun i => hsize (embed i)) hcorecost23 hsupport
  · exact no_embedded_geometry_m9 A embed hinj hm9 linear adj_iff hsize hbudget

#print axioms no_embedded_geometry_order8


/-- Injective indexing of eight core blocks already forces the ambient family either to be
exactly those eight blocks or to have a strict extra block. -/
theorem fin8_mcase_of_injective {m : Nat} {embed : Fin 8 → Fin m}
    (hinj : Function.Injective embed) : m = 8 ∨ 8 < m := by
  have hle : Fintype.card (Fin 8) ≤ Fintype.card (Fin m) :=
    Fintype.card_le_of_injective embed hinj
  simp at hle
  omega

/-- Points occurring in at least one ambient large block. -/
def ambientPoints {α : Type*} [DecidableEq α] {m : Nat} (A : Fin m → Finset α) : Finset α :=
  Finset.univ.biUnion fun j => A j

/-- In the equality case `m=8`, an injective indexing of the eight core blocks is surjective,
so core support is exactly the full ambient support. -/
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

/-- Stronger support-indexed case split.  In the equality case `m=8`, exact support of the
whole embedded family transfers to the indexed core because the injective embedding is a
permutation.  In the strict case `8<m`, the extra-block cost argument applies. -/
theorem no_embedded_geometry_order8_of_full_support
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j →
      (((A (embed i)) ∩ (A (embed j))).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hmcase : m = 8 ∨ 8 < m)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  rcases hmcase with hm8 | hm9
  · subst m
    have hcoresupp : (corePoints (fun i => A (embed i))).card = 12 ∨
        (corePoints (fun i => A (embed i))).card = 13 := by
      rwa [corePoints_eq_ambientPoints_of_injective_fin8 A embed hinj]
    exact no_embedded_geometry_order8 A embed hinj linear adj_iff hsize hbudget
      (Or.inl hcoresupp)
  · exact no_embedded_geometry_order8 A embed hinj linear adj_iff hsize hbudget
      (Or.inr hm9)

#print axioms corePoints_eq_ambientPoints_of_injective_fin8
#print axioms no_embedded_geometry_order8_of_full_support


/-- Canonical alignment transported across a graph relabeling.  If the core intersection
relation is the order-8 lowclique graph up to a permutation `σ`, then the core can be
reindexed by `σ.symm`; all embedding, support, size, and cost inputs are unchanged. -/
theorem no_embedded_geometry_order8_of_relabelled_alignment
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (halign : ∃ σ : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, i ≠ j →
      (((A (embed i)) ∩ (A (embed j))).Nonempty ↔ adjacent (σ i) (σ j) = true))
    (hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hmcase : m = 8 ∨ 8 < m)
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
  exact no_embedded_geometry_order8_of_full_support A embed' hinj' linear' adj'
    hsize hbudget hmcase hsupport

#print axioms no_embedded_geometry_order8_of_relabelled_alignment




/-- Final relabelled order-8 obstruction with no separate `m=8∨8<m` hypothesis: the case
split follows from injectivity of the eight-block embedding. -/
theorem no_embedded_geometry_order8_of_relabelled_alignment_full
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
  exact no_embedded_geometry_order8_of_relabelled_alignment A embed hinj linear halign
    hsize hbudget (fin8_mcase_of_injective hinj) hsupport

#print axioms no_embedded_geometry_order8_of_relabelled_alignment_full

end Order8ScalarLowcliqueCaseSplit
