import Order8PositiveComplementScanInterface
import Order8ComplementScanComposition
import Order8GraphMaskRepresentation

/-!
# Positive interface using the composed complement-scan root certificate
-/

namespace Order8PositiveComplementScanCompositionInterface

open E19Order8CoverCounting
open Order8ComplementBitmask
open Order8ComplementScanComposition
open Order8PositiveComplementScanInterface
open Order8PositiveCriticalCoreInstantiation
open Order8PositiveLowcliqueCaseSplit

/-- Positive obstruction using the kernel-composed complement-scan root certificate. -/
theorem no_embedded_geometry_order8_of_complementScanCertificate_positive_lower
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hfree : (coreIntersectionGraph A embed).CliqueFree 6)
    (hnot5 : ¬ (coreIntersectionGraph A embed).Colorable 5)
    (hdegcomp : ∀ v : Fin 8, (coreIntersectionGraph A embed)ᶜ.degree v ≤ 2)
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  let G := (coreIntersectionGraph A embed)ᶜ
  have hmask : ∀ u v : Fin 8,
      (graphOfMask (maskOfGraph G)).Adj u v ↔ G.Adj u v :=
    fun u v => graphOfMask_maskOfGraph_adj_iff G u v
  exact no_embedded_geometry_order8_of_complementScan_positive_lower
    A embed hinj linear hfree hnot5 complementScanRootNodeHeavy 29 (maskOfGraph G)
    complement_scan_root_valid_heavy hmask hdegcomp hlarge hbudget hsupport

#print axioms no_embedded_geometry_order8_of_complementScanCertificate_positive_lower

/-- Vertex-critical form: the composed census scan needs no separate degree or mask input. -/
theorem no_embedded_geometry_order8_of_vertexCritical_complementScan_positive_lower
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hfree : (coreIntersectionGraph A embed).CliqueFree 6)
    (hcrit : IsVertexCritical (coreIntersectionGraph A embed) 5)
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  have hdegcomp : ∀ v : Fin 8, (coreIntersectionGraph A embed)ᶜ.degree v ≤ 2 :=
    complement_degree_le_two_of_vertexCritical_five _ hcrit
  exact no_embedded_geometry_order8_of_complementScanCertificate_positive_lower
    A embed hinj linear hfree hcrit.1 hdegcomp hlarge hbudget hsupport

#print axioms no_embedded_geometry_order8_of_vertexCritical_complementScan_positive_lower

end Order8PositiveComplementScanCompositionInterface
