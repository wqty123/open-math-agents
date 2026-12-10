import E19m.EnumSixCoreTransport
import E19m.TerminalColoringBridge

/-!
Finite representative-case reduction skeleton for highclique covers.

`EnumSixCoreTransport` reduces an arbitrary six-clique core to one of fifteen anchored
representatives, transported by a vertex permutation.  This file packages the remaining proofcert
obligation as one representative-case endpoint per `ci : Fin 15`.
-/

namespace E19HighcliqueRepresentativeReduction

open E19EnumSixCoreTransport
open E19TerminalColoringBridge

/-- The proofcert obligation for one anchored representative: whenever some vertex-permutation
image of its unordered root family occurs inside the ambient large-block family, the ambient cover
has a proper coloring.  Compact-v10/v11 endpoints are expected to instantiate exactly this shape. -/
def HighcliqueRepresentativeCase
    (L : Finset (Finset (Fin 13))) (ci : Fin 15) : Prop :=
  (∃ σ : Fin 13 ≃ Fin 13,
    img13 σ (coreRootFamily ci) ⊆ L.filter (fun b => 3 ≤ b.card)) →
    CoverProperColoring L

/-- Finite fifteen-case reduction: if every anchored representative endpoint is available, every
ambient cover containing a suitable pairwise-intersecting six-clique core is properly colorable.

This theorem is intentionally proofcert-agnostic.  It does not assert enumeration completeness or
terminal-coloring correctness; those remain exactly the fifteen `HighcliqueRepresentativeCase`
assumptions. -/
theorem coverProperColoring_of_highclique_core_of_representative_cases
    (L C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (hcases : ∀ ci : Fin 15, HighcliqueRepresentativeCase L ci) :
    CoverProperColoring L := by
  obtain ⟨ci, σ, hsubimg⟩ := exists_highclique_root_family_transport_of_enumSix
    L C T hC hsub hsize hcost hsupport hT12 hlinC hpairC
  exact hcases ci ⟨σ, hsubimg⟩

#print axioms coverProperColoring_of_highclique_core_of_representative_cases

end E19HighcliqueRepresentativeReduction
