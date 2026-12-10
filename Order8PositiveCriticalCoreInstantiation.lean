import Order8PositiveLowcliqueCaseSplit
import Order8CanonicalDecompositionFromPerm
import Order8ComplementCensusOutcome
import Order8CriticalGraphBridge

/-!
# Positive-scan critical-core instantiation

This packages the finite complement-census interface for the positive exact-cover route.  A
census certificate only needs to produce a three-way complement outcome or a canonical
permutation; no scalar exceptional arithmetic is used downstream.
-/

namespace Order8PositiveCriticalCoreInstantiation

open E19Order8CoverCounting
open Order8PositiveLowcliqueCaseSplit
open Order8CriticalCensus

/-- Intersection graph of the eight indexed core blocks. -/
def coreIntersectionGraph {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m) : SimpleGraph (Fin 8) where
  Adj i j := i ≠ j ∧ ((A (embed i)) ∩ (A (embed j))).Nonempty
  symm := ⟨fun i j h => by
    refine ⟨h.1.symm,?_⟩
    simpa [Finset.inter_comm] using h.2⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- Adjacency in the core intersection graph is decidable, hence so is complement adjacency. -/
instance coreIntersectionGraphDecidableRel {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m) :
    DecidableRel (coreIntersectionGraph A embed).Adj := by
  intro i j
  unfold coreIntersectionGraph
  infer_instance

/-- Positive-scan obstruction from a labelled `C5+3K1` complement decomposition. -/
theorem no_embedded_geometry_order8_of_complement_decomposition_positive
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (D : C5IsolatedDecomposition (coreIntersectionGraph A embed)ᶜ)
    (hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  have halignG := D.exists_relabelled_alignment_of_complementDecomposition
  rcases halignG with ⟨σ,hσ⟩
  have halign : ∃ σ : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, i ≠ j →
      (((A (embed i)) ∩ (A (embed j))).Nonempty ↔ adjacent (σ i) (σ j) = true) := by
    refine ⟨σ,?_⟩
    intro i j hij
    have h := hσ i j hij
    change (i ≠ j ∧ ((A (embed i)) ∩ (A (embed j))).Nonempty) ↔
      adjacent (σ i) (σ j) = true at h
    constructor
    · intro hp
      exact h.mp ⟨hij,hp⟩
    · intro hc
      exact (h.mpr hc).2
  exact no_embedded_geometry_order8_of_relabelled_alignment_positive
    A embed hinj linear halign hsize hbudget hsupport

#print axioms no_embedded_geometry_order8_of_complement_decomposition_positive

/-- Positive-scan obstruction from the permutation-level canonical complement certificate. -/
theorem no_embedded_geometry_order8_of_canonical_complement_perm_positive
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (π : Fin 8 ≃ Fin 8)
    (hiso : ∀ i j : Fin 8, i ≠ j →
      ((coreIntersectionGraph A embed)ᶜ.Adj i j ↔ canonicalComplementAdj (π i) (π j) = true))
    (hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  exact no_embedded_geometry_order8_of_complement_decomposition_positive
    A embed hinj linear
    (c5IsolatedDecompositionOfCanonicalPerm (coreIntersectionGraph A embed)ᶜ π hiso)
    hsize hbudget hsupport

#print axioms no_embedded_geometry_order8_of_canonical_complement_perm_positive

/-- Positive-scan obstruction from the three-way finite-census outcome. -/
theorem no_embedded_geometry_order8_of_criticalComplementOutcome_positive
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hfree : (coreIntersectionGraph A embed).CliqueFree 6)
    (hnot5 : ¬ (coreIntersectionGraph A embed).Colorable 5)
    (out : CriticalComplementOutcome (coreIntersectionGraph A embed))
    (hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  have D := c5IsolatedDecomposition_of_criticalComplementOutcome
    (coreIntersectionGraph A embed) hfree hnot5 out
  exact no_embedded_geometry_order8_of_complement_decomposition_positive
    A embed hinj linear D hsize hbudget hsupport

#print axioms no_embedded_geometry_order8_of_criticalComplementOutcome_positive

/-- Lower-size-only positive critical-outcome interface. -/
theorem no_embedded_geometry_order8_of_criticalComplementOutcome_positive_lower
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hfree : (coreIntersectionGraph A embed).CliqueFree 6)
    (hnot5 : ¬ (coreIntersectionGraph A embed).Colorable 5)
    (out : CriticalComplementOutcome (coreIntersectionGraph A embed))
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
  exact no_embedded_geometry_order8_of_criticalComplementOutcome_positive
    A embed hinj linear hfree hnot5 out hsize hbudget hsupport

#print axioms no_embedded_geometry_order8_of_criticalComplementOutcome_positive_lower

/-- Vertex-criticality gives the complement degree cap needed by the finite census scan. -/
theorem complement_degree_le_two_of_vertexCritical_five
    (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (hcrit : IsVertexCritical G 5) :
    ∀ v, Gᶜ.degree v ≤ 2 := by
  exact complement_degree_le_two_of_min_degree_five G
    (fun v => five_le_degree_of_isVertexCritical_five G hcrit v)

#print axioms complement_degree_le_two_of_vertexCritical_five

/-- Vertex-critical form of the positive critical-outcome obstruction. -/
theorem no_embedded_geometry_order8_of_vertexCritical_outcome_positive_lower
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hfree : (coreIntersectionGraph A embed).CliqueFree 6)
    (hcrit : IsVertexCritical (coreIntersectionGraph A embed) 5)
    (out : CriticalComplementOutcome (coreIntersectionGraph A embed))
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  exact no_embedded_geometry_order8_of_criticalComplementOutcome_positive_lower
    A embed hinj linear hfree hcrit.1 out hlarge hbudget hsupport

#print axioms no_embedded_geometry_order8_of_vertexCritical_outcome_positive_lower

end Order8PositiveCriticalCoreInstantiation
