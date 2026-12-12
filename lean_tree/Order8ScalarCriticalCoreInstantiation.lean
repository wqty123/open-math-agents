import Order8ScalarLowcliqueCaseSplit
import Order8CanonicalDecompositionFromPerm

set_option maxRecDepth 1000000

/-!
# Critical-core instantiation through the canonical complement decomposition

This file connects the scalar order-8 lowclique obstruction to the finite census interface.
The only graph-census obligation remaining for a critical core is a labelled decomposition of
the complement of its intersection graph as `C5 + 3K1`.
-/

namespace Order8ScalarCriticalCoreInstantiation

open E19Order8CoverCounting
open Order8ScalarLowcliqueCaseSplit
open Order8CriticalCensus

/-- Intersection graph of the eight indexed core blocks.  Vertices are core indices; adjacency
means distinct blocks share at least one point. -/
def coreIntersectionGraph {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m) : SimpleGraph (Fin 8) where
  Adj i j := i ≠ j ∧ ((A (embed i)) ∩ (A (embed j))).Nonempty
  symm := ⟨fun i j h => by
    refine ⟨h.1.symm,?_⟩
    simpa [Finset.inter_comm] using h.2⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- If the complement of the indexed-core intersection graph has the canonical `C5+3K1`
decomposition, the full scalar-route order-8 obstruction applies.  Besides the census
decomposition, the inputs are exactly the geometric critical-core facts: injective embedding,
linearity, block sizes three to five, global pair-cost budget 23, and ambient support 12/13. -/
theorem no_embedded_geometry_order8_of_complement_decomposition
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
  exact no_embedded_geometry_order8_of_relabelled_alignment_full
    A embed hinj linear halign hsize hbudget hsupport

#print axioms coreIntersectionGraph
#print axioms no_embedded_geometry_order8_of_complement_decomposition

/-- Permutation-level census interface: a certificate only needs to relabel the complement of
the core-intersection graph onto the canonical `C5+3K1` mask. -/
theorem no_embedded_geometry_order8_of_canonical_complement_perm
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
  exact no_embedded_geometry_order8_of_complement_decomposition
    A embed hinj linear
    (c5IsolatedDecompositionOfCanonicalPerm (coreIntersectionGraph A embed)ᶜ π hiso)
    hsize hbudget hsupport

#print axioms no_embedded_geometry_order8_of_canonical_complement_perm

end Order8ScalarCriticalCoreInstantiation
