import Order8PositiveCriticalCoreInstantiation
import Order8ComplementScanReflection

/-!
# Positive lowclique interface to a complement-scan certificate

This file consumes only the propositional semantic output of the complement bitmask scan.
No scalar exact-cover or exceptional-shape arithmetic is used.
-/

namespace Order8PositiveComplementScanInterface

open E19Order8CoverCounting
open Order8ComplementBitmask
open Order8PositiveCriticalCoreInstantiation
open Order8PositiveLowcliqueCaseSplit
open Order8CriticalCensus

/-- Positive obstruction from the propositional three-way complement-scan outcome. -/
theorem no_embedded_geometry_order8_of_criticalComplementOutcomeProp_positive_lower
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hfree : (coreIntersectionGraph A embed).CliqueFree 6)
    (hnot5 : ¬ (coreIntersectionGraph A embed).Colorable 5)
    (out : CriticalComplementOutcomeProp (coreIntersectionGraph A embed))
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  rcases out with hindep | hcover | hcanonical
  · rcases hindep with ⟨S,hcard,hindep⟩
    exact hfree S (isNClique6_of_compl_independent6 (coreIntersectionGraph A embed) S hcard hindep)
  · rcases hcover with ⟨C,hcov,hclique⟩
    exact hnot5 (colorable5_of_finsetCliqueCover_compl (coreIntersectionGraph A embed) C hcov hclique)
  · rcases hcanonical with ⟨π,hπ⟩
    have hbudgetactual : (∑ j : Fin m,
        E19Order8LargeBlockCost.actualPairCost ((A j).card)) ≤ 23 := by
      simpa [E19Order8LargeBlockCost.actualPairCost] using hbudget
    have hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5 := by
      intro j
      exact ⟨hlarge j,
        E19Order8LargeBlockCost.ambient_block_card_le_five_of_cost23 A embed hinj hlarge
          hbudgetactual j⟩
    exact no_embedded_geometry_order8_of_canonical_complement_perm_positive
      A embed hinj linear π hπ hsize hbudget hsupport

#print axioms no_embedded_geometry_order8_of_criticalComplementOutcomeProp_positive_lower

/-- Full positive obstruction from a kernel-validated complement scan tree, a mask representing
the complement of the indexed-core intersection graph, and the scan-side degree cap. -/
theorem no_embedded_geometry_order8_of_complementScan_positive_lower
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hfree : (coreIntersectionGraph A embed).CliqueFree 6)
    (hnot5 : ¬ (coreIntersectionGraph A embed).Colorable 5)
    (node : CNode) (fuel full : Nat)
    (hvalid : validCNode fuel 0 0 node = true)
    (hmask : ∀ u v : Fin 8,
      (graphOfMask full).Adj u v ↔ (coreIntersectionGraph A embed)ᶜ.Adj u v)
    (hdegcomp : ∀ v : Fin 8, (coreIntersectionGraph A embed)ᶜ.degree v ≤ 2)
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  have hmaxmask := degreeMask_le_two_of_mask_degree
    (G := (coreIntersectionGraph A embed)ᶜ) full hmask hdegcomp
  have out := criticalOutcomeProp_of_validCNode_root
    (coreIntersectionGraph A embed) full node fuel hvalid hmask hmaxmask
  exact no_embedded_geometry_order8_of_criticalComplementOutcomeProp_positive_lower
    A embed hinj linear hfree hnot5 out hlarge hbudget hsupport

#print axioms no_embedded_geometry_order8_of_complementScan_positive_lower

end Order8PositiveComplementScanInterface
