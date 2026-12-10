import Order8PositiveComplementScanCompositionInterface

/-!
# Vertex-critical form of the composed positive complement-scan obstruction
-/

namespace Order8PositiveVertexCriticalScanInterface

open E19Order8CoverCounting
open Order8ComplementBitmask
open Order8PositiveComplementScanCompositionInterface
open Order8PositiveCriticalCoreInstantiation
open Order8PositiveLowcliqueCaseSplit

/-- Positive order-eight lowclique obstruction for a five-vertex-critical indexed-core
intersection graph, using the composed finite complement-census certificate.  The six-clique-free
and degree-cap inputs are both derived from criticality. -/
theorem no_embedded_geometry_order8_of_vertexCritical_complementScanCertificate_positive_lower
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hcrit : IsVertexCritical (coreIntersectionGraph A embed) 5)
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  have hdegcomp : ∀ v : Fin 8, (coreIntersectionGraph A embed)ᶜ.degree v ≤ 2 :=
    complement_degree_le_two_of_vertexCritical_five (coreIntersectionGraph A embed) hcrit
  have hfree : (coreIntersectionGraph A embed).CliqueFree 6 :=
    cliqueFree_six_of_isVertexCritical_five (coreIntersectionGraph A embed) hcrit
  exact no_embedded_geometry_order8_of_complementScanCertificate_positive_lower
    A embed hinj linear hfree hcrit.1 hdegcomp hlarge hbudget hsupport

#print axioms no_embedded_geometry_order8_of_vertexCritical_complementScanCertificate_positive_lower

end Order8PositiveVertexCriticalScanInterface
