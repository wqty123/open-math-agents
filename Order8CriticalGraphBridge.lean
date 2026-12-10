import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Order-8 critical-graph census: first graph bridge lemmas

These are the small graph-theoretic inputs to the complement census. They close
three bridge steps independent of component classification:

* vertex-criticality gives a six-coloring by reinserting one deleted vertex with a new color;
* minimum degree at least five on eight vertices gives maximum degree at most two in the complement;
* exclusion of a primal six-clique gives independence number at most five in the complement.
-/

open SimpleGraph

/-- Vertex-criticality in the usual coloring sense. -/
def IsVertexCritical {W : Type*} (G : SimpleGraph W) (k : Nat) : Prop :=
  ¬ G.Colorable k ∧ ∀ v : W, (G.induce {w | w ≠ v}).Colorable k

/-- Reinsert a deleted vertex with one fresh color. -/
theorem colorable_succ_of_delete_colorable {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (k : Nat) (v : V)
    (h : (G.induce {w | w ≠ v}).Colorable k) : G.Colorable (k+1) := by
  obtain ⟨C⟩ := h
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => if hx : x = v then Fin.last k else Fin.castSucc (C ⟨x,hx⟩)) ?_⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst x; subst y; exact (G.ne_of_adj hxy rfl).elim
  · simp [hx,hy]
    exact (Fin.castSucc_ne_last (C ⟨y,hy⟩)).symm
  · simp [hx,hy]
  · simp [hx,hy]
    have hadj : (G.induce {w | w ≠ v}).Adj ⟨x,hx⟩ ⟨y,hy⟩ := hxy
    have hne := C.valid hadj
    exact fun hcast => hne hcast

/-- A 5-vertex-critical graph on eight vertices is six-colorable. -/
theorem colorable_six_of_isVertexCritical_five (G : SimpleGraph (Fin 8))
    (hcrit : IsVertexCritical G 5) : G.Colorable 6 := by
  exact colorable_succ_of_delete_colorable G 5 0 (hcrit.2 0)

/-- Hence its chromatic behavior is exactly the six/non-five dichotomy. -/
theorem exact_six_of_isVertexCritical_five (G : SimpleGraph (Fin 8))
    (hcrit : IsVertexCritical G 5) :
    G.Colorable 6 ∧ ¬ G.Colorable 5 :=
  ⟨colorable_six_of_isVertexCritical_five G hcrit,hcrit.1⟩

/-- Minimum degree at least five on eight vertices implies maximum degree at most two
in the complement. -/
theorem complement_degree_le_two_of_min_degree_five (G : SimpleGraph (Fin 8))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (hdeg : ∀ v, 5 ≤ G.degree v) : ∀ v, Gᶜ.degree v ≤ 2 := by
  intro v
  have h := G.degree_compl v
  have hd := hdeg v
  simp at h
  omega

/-- No primal six-clique implies independence number at most five in the complement. -/
theorem complement_indepNum_le_five_of_cliquefree_six (G : SimpleGraph (Fin 8))
    (hfree : G.CliqueFree 6) : Gᶜ.indepNum ≤ 5 := by
  rw [SimpleGraph.indepNum_compl]
  by_contra hnot
  have hge : 6 ≤ G.cliqueNum := by omega
  obtain ⟨s,hs⟩ := G.exists_isNClique_cliqueNum
  have hcard : s.card = G.cliqueNum := hs.card_eq
  obtain ⟨t,hts,htcard⟩ := Finset.exists_subset_card_eq (s := s) (by omega : 6 ≤ s.card)
  have htclique : G.IsClique t := hs.isClique.subset hts
  have ht6 : G.IsNClique 6 t := ⟨htclique, htcard⟩
  exact hfree t ht6

#print axioms colorable_succ_of_delete_colorable
#print axioms colorable_six_of_isVertexCritical_five
#print axioms exact_six_of_isVertexCritical_five
#print axioms complement_degree_le_two_of_min_degree_five
#print axioms complement_indepNum_le_five_of_cliquefree_six
