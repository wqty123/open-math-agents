import CriticalSubgraph
import Order8PositiveVertexCriticalScanInterface
import CriticalSubgraphIsoTransport

namespace Order8CriticalCoreExtraction

open scoped Classical
open E19CriticalSubgraph
open Order8PositiveCriticalCoreInstantiation
open Order8PositiveVertexCriticalScanInterface
open Order8PositiveLowcliqueCaseSplit
open E19CriticalTransport

/-- Indexed intersection graph of a finite family of blocks. -/
def indexedIntersectionGraph {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ ((A i) ∩ (A j)).Nonempty
  symm := ⟨fun i j h => by
    refine ⟨h.1.symm,?_⟩
    simpa [Finset.inter_comm] using h.2⟩
  loopless := ⟨fun i h => h.1 rfl⟩

noncomputable def subtypeEquivFin8 {m : Nat} (S : Finset (Fin m)) (hcard : S.card = 8) :
    {x // x ∈ (↑S : Set (Fin m))} ≃ Fin 8 :=
  Fintype.equivFinOfCardEq (by
    calc Fintype.card {x // x ∈ (↑S : Set (Fin m))} = S.card := Fintype.card_coe S
      _ = 8 := hcard)

noncomputable def embedOfSubtypeEquivFin8 {m : Nat} (S : Finset (Fin m)) (hcard : S.card = 8) :
    Fin 8 → Fin m :=
  fun i => ((subtypeEquivFin8 S hcard).symm i).1

theorem embedOfSubtypeEquivFin8_injective {m : Nat} (S : Finset (Fin m)) (hcard : S.card = 8) :
    Function.Injective (embedOfSubtypeEquivFin8 S hcard) := by
  intro i j hij
  apply (subtypeEquivFin8 S hcard).symm.injective
  exact Subtype.ext hij

noncomputable def coreToInducedIso {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (S : Finset (Fin m)) (hcard : S.card = 8) :
    coreIntersectionGraph A (embedOfSubtypeEquivFin8 S hcard) ≃g
      (indexedIntersectionGraph A).induce (↑S : Set (Fin m)) where
  toEquiv := (subtypeEquivFin8 S hcard).symm
  map_rel_iff' := by
    intro i j
    rw [SimpleGraph.induce_adj]
    unfold indexedIntersectionGraph coreIntersectionGraph embedOfSubtypeEquivFin8
    constructor
    · intro h
      refine ⟨?_,h.2⟩
      intro hij
      apply h.1
      subst j
      rfl
    · intro h
      refine ⟨?_,h.2⟩
      intro hij
      apply h.1
      exact (embedOfSubtypeEquivFin8_injective S hcard) hij

#print axioms coreToInducedIso


/-- Transported vertex-critical order-eight core obstruction.  The core may be supplied as a
cardinality-eight vertex subset of the ambient indexed intersection graph; this theorem constructs
the corresponding `Fin 8` embedding internally. -/
theorem no_embedded_geometry_order8_of_vertexCritical_indexed_core
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (S : Finset (Fin m)) (hcard : S.card = 8)
    (hcrit : E19CriticalSubgraph.IsVertexCritical
      ((indexedIntersectionGraph A).induce (↑S : Set (Fin m))) 5)
    (linear : ∀ x y : Fin m, x ≠ y → ((A x) ∩ (A y)).card ≤ 1)
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  let embed := embedOfSubtypeEquivFin8 S hcard
  have hinj : Function.Injective embed := embedOfSubtypeEquivFin8_injective S hcard
  have linearCore : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1 := by
    intro i j hij
    exact linear (embed i) (embed j) (fun hEq => hij (hinj hEq))
  have hcritCore0 : E19CriticalSubgraph.IsVertexCritical (coreIntersectionGraph A embed) 5 := by
    exact E19CriticalTransport.isVertexCritical_of_iso_forward (coreToInducedIso A S hcard) hcrit
  have hcritCore : _root_.IsVertexCritical (coreIntersectionGraph A embed) 5 := by
    exact hcritCore0
  exact no_embedded_geometry_order8_of_vertexCritical_complementScanCertificate_positive_lower
    A embed hinj linearCore hcritCore hlarge hbudget hsupport

/-- Existential form of the transported order-eight core obstruction.  Upstream only needs to
produce one cardinality-eight vertex-critical induced core of the ambient indexed intersection
graph; all relabelling, embedding, scan, degree, clique-free, positive-cover and extra-block
steps are internal here. -/
theorem no_embedded_geometry_order8_of_exists_vertexCritical_indexed_core
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α)
    (hexists : ∃ S : Finset (Fin m), S.card = 8 ∧
      E19CriticalSubgraph.IsVertexCritical
        ((indexedIntersectionGraph A).induce (↑S : Set (Fin m))) 5)
    (linear : ∀ x y : Fin m, x ≠ y → ((A x) ∩ (A y)).card ≤ 1)
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  obtain ⟨S,hcard,hcrit⟩ := hexists
  exact no_embedded_geometry_order8_of_vertexCritical_indexed_core
    A S hcard hcrit linear hlarge hbudget hsupport

#print axioms no_embedded_geometry_order8_of_vertexCritical_indexed_core
#print axioms no_embedded_geometry_order8_of_exists_vertexCritical_indexed_core



/-- Critical-core extraction form.  From non-5-colorability of the ambient indexed
intersection graph, the generic finite critical-subgraph theorem supplies a vertex-critical
induced core.  If the ambient order/cost case analysis has ruled out every other critical-core
size, this endpoint completes the order-eight case. -/
theorem no_embedded_geometry_order8_of_noncolorable_indexedGraph_of_critical_card8
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α)
    (hnot5 : ¬ (indexedIntersectionGraph A).Colorable 5)
    (hcardcrit : ∀ S : Finset (Fin m),
      E19CriticalSubgraph.IsVertexCritical
        ((indexedIntersectionGraph A).induce (↑S : Set (Fin m))) 5 →
      S.card = 8)
    (linear : ∀ x y : Fin m, x ≠ y → ((A x) ∩ (A y)).card ≤ 1)
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  obtain ⟨S,hcrit,_hdeg⟩ :=
    E19CriticalSubgraph.exists_vertex_critical_induced_core (indexedIntersectionGraph A) 5 hnot5
  exact no_embedded_geometry_order8_of_exists_vertexCritical_indexed_core
    A ⟨S,hcardcrit S hcrit,hcrit⟩ linear hlarge hbudget hsupport

#print axioms no_embedded_geometry_order8_of_noncolorable_indexedGraph_of_critical_card8

end Order8CriticalCoreExtraction
