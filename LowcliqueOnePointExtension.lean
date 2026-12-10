import Mathlib.Tactic
import LowcliqueMissingColor

/-!
# One-point support reduction in the `r=0` high-pair case

If no large block passes through `v`, then the large-block support is contained in the other
twelve vertices.  Under the exact H4 support lower bound this support is therefore exactly
`univ.erase v`.  This is the finite structural entry point to the one-point-extension view.
-/

namespace LowcliqueOnePointExtension

open Finset
open scoped Classical
open LowcliqueHighPairLocalCases

/-- Union of all large blocks. -/
def largeSupport (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  (L.filter fun b => 3 ≤ b.card).biUnion id

/-- In the `r=0` case, H4's support lower bound forces the large-block support to be exactly
the twelve vertices other than `v`. -/
theorem largeSupport_eq_univ_erase_of_largeRep_zero_of_twelve_le
    (L : Finset (Finset (Fin 13))) (v : Fin 13)
    (hrep0 : largeRep L v = 0)
    (hsupport : 12 ≤ (largeSupport L).card) :
    largeSupport L = Finset.univ.erase v := by
  classical
  have hvnot : v ∉ largeSupport L := by
    intro hv
    rw [largeSupport, Finset.mem_biUnion] at hv
    rcases hv with ⟨B, hB, hvB⟩
    have hBlarge : B ∈ L.filter fun b => 3 ≤ b.card := hB
    have hBinc : B ∈ largeIncident L v := by
      rw [largeIncident, Finset.mem_filter]
      exact ⟨hBlarge, hvB⟩
    have hpos : 0 < largeRep L v := Finset.card_pos.mpr ⟨B, hBinc⟩
    omega
  have hsub : largeSupport L ⊆ Finset.univ.erase v := by
    intro x hx
    by_cases hxv : x = v
    · subst x
      exact False.elim (hvnot hx)
    · exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
  have hcard_erase : (Finset.univ.erase v : Finset (Fin 13)).card = 12 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  apply Finset.eq_of_subset_of_card_le hsub
  rw [hcard_erase]
  exact hsupport

/-- The high-pair `r=0` branch is precisely a twelve-point large-support branch: no large
block contains `v`, all twelve other vertices are in the large support, and `v` has twelve
partners in pair blocks. -/
theorem r0_one_point_support_package
    (L : Finset (Finset (Fin 13)))
    (hrep0 : largeRep L v = 0)
    (hpd : pairDeg L v = 12)
    (hsupport : 12 ≤ (largeSupport L).card) :
    largeSupport L = Finset.univ.erase v ∧
      v ∉ largeSupport L ∧ pairDeg L v = 12 := by
  have hs := largeSupport_eq_univ_erase_of_largeRep_zero_of_twelve_le L v hrep0 hsupport
  refine ⟨hs, ?_, hpd⟩
  rw [hs]
  simp

#print axioms largeSupport_eq_univ_erase_of_largeRep_zero_of_twelve_le
#print axioms r0_one_point_support_package

end LowcliqueOnePointExtension
