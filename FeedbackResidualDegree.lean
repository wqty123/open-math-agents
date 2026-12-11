import Mathlib.Tactic

/-!
# Residual-degree cardinality for feedback deletion

If deletion leaves a vertex at the original degree cap, no incident edge can have been deleted.
This avoids subtraction arithmetic in Fournier feedback arguments.
-/

namespace FeedbackResidualDegree

open Finset
open scoped Classical

/-- Edges of a finite family incident to a vertex. -/
def incidentEdges (E : Finset (Finset (Fin 13))) (v : Fin 13) :
    Finset (Finset (Fin 13)) :=
  E.filter fun e => v ∈ e

/-- A residual-degree-eight vertex under a global degree cap eight has original degree eight
and is untouched by every deleted edge. -/
theorem degree8_untouched_of_residual_degree8
    (E U : Finset (Finset (Fin 13)))
    (_hUsub : U ⊆ E)
    (hdegcap : ∀ v : Fin 13, (incidentEdges E v).card ≤ 8)
    {v : Fin 13}
    (hcrit : ((incidentEdges E v) \ U).card = 8) :
    (incidentEdges E v).card = 8 ∧ ∀ f ∈ U, v ∉ f := by
  classical
  let G := incidentEdges E v
  change (G \ U).card = 8 at hcrit
  have hsub : G \ U ⊆ G := Finset.sdiff_subset
  have hRleG : (G \ U).card ≤ G.card := Finset.card_le_card hsub
  have hGleR : G.card ≤ (G \ U).card := by
    have hcap : G.card ≤ 8 := hdegcap v
    omega
  have heq : G \ U = G := Finset.eq_of_subset_of_card_le hsub hGleR
  have hG8 : G.card = 8 := by omega
  refine ⟨hG8, ?_⟩
  intro f hfU hv
  have hfG : f ∈ G := by
    dsimp [G, incidentEdges]
    rw [Finset.mem_filter]
    constructor
    · exact _hUsub hfU
    · exact hv
  have hfR : f ∈ G \ U := by
    rw [← heq] at hfG
    exact hfG
  exact (Finset.mem_sdiff.mp hfR).2 hfU

#print axioms degree8_untouched_of_residual_degree8

end FeedbackResidualDegree
