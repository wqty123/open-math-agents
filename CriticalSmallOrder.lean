import CriticalSubgraph

namespace E19CriticalSmallOrder

open E19CriticalSubgraph

/-- A five-vertex-critical graph on six vertices is complete: criticality forces minimum
degree at least five, which is already the maximum possible degree on six vertices. -/
theorem eq_top_of_isVertexCritical_five_fin6 (G : SimpleGraph (Fin 6))
    (hcrit : IsVertexCritical G 5) : G = ⊤ := by
  classical
  rw [SimpleGraph.eq_top_iff_forall_isUniversal]
  intro v
  have hge := degree_ge_of_isVertexCritical hcrit v
  have hle : G.degree v ≤ 5 := by
    have hlt := G.degree_lt_card_verts v
    simp only [Fintype.card_fin] at hlt
    omega
  have hdeg : G.degree v = 5 := Nat.le_antisymm hle hge
  have hcard : G.degree v = Fintype.card (Fin 6) - 1 := by
    simp [hdeg]
  exact (SimpleGraph.degree_eq_card_sub_one G v).mp hcard

#print axioms eq_top_of_isVertexCritical_five_fin6


/-- A five-vertex-critical graph on any six-vertex type is complete.  This is the transportable
form of the `Fin 6` fact, useful for subtype vertices of extracted block cores. -/
theorem eq_top_of_isVertexCritical_five_card6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcardv : Fintype.card V = 6)
    (hcrit : E19CriticalSubgraph.IsVertexCritical G 5) : G = ⊤ := by
  classical
  rw [SimpleGraph.eq_top_iff_forall_isUniversal]
  intro v
  have hge := E19CriticalSubgraph.degree_ge_of_isVertexCritical hcrit v
  have hle : G.degree v ≤ 5 := by
    have hlt := G.degree_lt_card_verts v
    omega
  have hdeg : G.degree v = 5 := Nat.le_antisymm hle hge
  have hcard : G.degree v = Fintype.card V - 1 := by
    rw [hdeg, hcardv]
  exact (SimpleGraph.degree_eq_card_sub_one G v).mp hcard

#print axioms eq_top_of_isVertexCritical_five_card6

/-- The complete order-six critical core is exactly the high-clique obstruction: its universe is
a six-clique. -/
theorem isNClique6_univ_of_eq_top_fin6 {G : SimpleGraph (Fin 6)} (h : G = ⊤) :
    G.IsNClique 6 Finset.univ := by
  subst G
  constructor
  · intro x hx y hy hxy
    simp at hxy ⊢
    exact hxy
  · simp

#print axioms isNClique6_univ_of_eq_top_fin6

end E19CriticalSmallOrder
