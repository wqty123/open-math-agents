import Order8CriticalCoreExtraction

namespace Order8LowcliqueOMAAdapter

open scoped Classical
open Order8CriticalCoreExtraction
open Order8PositiveLowcliqueCaseSplit

/-- Large blocks of a finite family on `Fin n`. -/
def largeBlocks {n : Nat} (L : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  L.filter fun a => 3 ≤ a.card

/-- Canonical indexing of the large-block subfamily. -/
noncomputable def indexedLargeBlocks {n : Nat} (L : Finset (Finset (Fin n))) :
    Fin (largeBlocks L).card → Finset (Fin n) :=
  fun i => ((largeBlocks L).equivFin.symm i).1

theorem indexedLargeBlocks_mem {n : Nat} (L : Finset (Finset (Fin n)))
    (i : Fin (largeBlocks L).card) : indexedLargeBlocks L i ∈ largeBlocks L := by
  exact ((largeBlocks L).equivFin.symm i).2

theorem indexedLargeBlocks_large {n : Nat} (L : Finset (Finset (Fin n)))
    (i : Fin (largeBlocks L).card) : 3 ≤ (indexedLargeBlocks L i).card := by
  have h := indexedLargeBlocks_mem L i
  exact (Finset.mem_filter.mp h).2

theorem indexedLargeBlocks_injective {n : Nat} (L : Finset (Finset (Fin n))) :
    Function.Injective (indexedLargeBlocks L) := by
  intro i j hij
  apply (largeBlocks L).equivFin.symm.injective
  exact Subtype.ext hij

theorem sum_cost_indexedLargeBlocks {n : Nat} (L : Finset (Finset (Fin n))) :
    (∑ j : Fin (largeBlocks L).card,
      ((indexedLargeBlocks L j).card * ((indexedLargeBlocks L j).card - 1) / 2 - 1)) =
    ∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1) := by
  let cost (a : Finset (Fin n)) := a.card * (a.card - 1) / 2 - 1
  have hsub :
      (∑ x : largeBlocks L, cost x.1) =
      ∑ j : Fin (largeBlocks L).card, cost ((largeBlocks L).equivFin.symm j).1 := by
    exact Fintype.sum_equiv (largeBlocks L).equivFin (fun x => cost x.1)
      (fun j => cost ((largeBlocks L).equivFin.symm j).1) (by intro x; simp)
  calc (∑ j : Fin (largeBlocks L).card,
        ((indexedLargeBlocks L j).card * ((indexedLargeBlocks L j).card - 1) / 2 - 1))
        = ∑ x : largeBlocks L, cost x.1 := hsub.symm
    _ = ∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1) :=
          Finset.sum_coe_sort (largeBlocks L) cost

theorem ambientPoints_indexedLargeBlocks {n : Nat} (L : Finset (Finset (Fin n))) :
    ambientPoints (indexedLargeBlocks L) = (largeBlocks L).biUnion id := by
  ext x
  constructor
  · intro hx
    rw [ambientPoints, Finset.mem_biUnion] at hx
    obtain ⟨i,_,hxi⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨indexedLargeBlocks L i,indexedLargeBlocks_mem L i,hxi⟩
  · intro hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨a,ha,hxa⟩ := hx
    let j := (largeBlocks L).equivFin ⟨a,ha⟩
    have haj : indexedLargeBlocks L j = a := by
      unfold indexedLargeBlocks j
      simp
    rw [ambientPoints, Finset.mem_biUnion]
    exact ⟨j,Finset.mem_univ j,by simpa [haj] using hxa⟩

/-- OMA/finset-family form of the order-eight lowclique critical-core obstruction.  The finite
large-block subfamily is canonically reindexed; linearity is inherited from the original family,
while cost and support may be stated directly over the large-block finset. -/
theorem false_of_largeFamily_order8_indexedCriticalCore
    {n : Nat} (L : Finset (Finset (Fin n)))
    (hexists : ∃ S : Finset (Fin (largeBlocks L).card), S.card = 8 ∧
      E19CriticalSubgraph.IsVertexCritical
        ((indexedIntersectionGraph (indexedLargeBlocks L)).induce (↑S : Set (Fin (largeBlocks L).card))) 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23)
    (hsupport : ((largeBlocks L).biUnion id).card = 12 ∨ ((largeBlocks L).biUnion id).card = 13) :
    False := by
  let A := indexedLargeBlocks L
  have linearIdx : ∀ x y : Fin (largeBlocks L).card, x ≠ y → ((A x) ∩ (A y)).card ≤ 1 := by
    intro x y hxy
    exact hlin (A x) ((Finset.mem_filter.mp (indexedLargeBlocks_mem L x)).1) (A y) ((Finset.mem_filter.mp (indexedLargeBlocks_mem L y)).1)
      (fun hEq => hxy ((indexedLargeBlocks_injective L) hEq))
  have hlargeIdx : ∀ j : Fin (largeBlocks L).card, 3 ≤ (A j).card := by
    intro j
    exact indexedLargeBlocks_large L j
  have hcostIdx :
      (∑ j : Fin (largeBlocks L).card, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23 := by
    rw [sum_cost_indexedLargeBlocks]
    exact hcost
  have hsupportIdx : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13 := by
    rw [ambientPoints_indexedLargeBlocks]
    exact hsupport
  exact no_embedded_geometry_order8_of_exists_vertexCritical_indexed_core
    A hexists linearIdx hlargeIdx hcostIdx hsupportIdx

#print axioms false_of_largeFamily_order8_indexedCriticalCore

end Order8LowcliqueOMAAdapter
