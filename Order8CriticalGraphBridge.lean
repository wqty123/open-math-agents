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


/-- A five-vertex-critical graph on eight vertices has no six-clique: deleting any vertex
outside such a clique would still leave a non-five-colorable clique. -/
theorem cliqueFree_six_of_isVertexCritical_five (G : SimpleGraph (Fin 8))
    (hcrit : IsVertexCritical G 5) : G.CliqueFree 6 := by
  intro s hs
  have hlt : s.card < (Finset.univ : Finset (Fin 8)).card := by
    simp [hs.card_eq]
  obtain ⟨v, _hvuniv, hvnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hcf : (G.induce {w | w ≠ v}).CliqueFree 6 :=
    (hcrit.2 v).cliqueFree (by decide : 5 < 6)
  have hcfon := (SimpleGraph.cliqueFree_induce_iff G {w | w ≠ v} 6).mp hcf
  have hsub : ↑s ⊆ ({w | w ≠ v} : Set (Fin 8)) := by
    intro x hx
    exact fun hxv => hvnot (hxv ▸ hx)
  exact hcfon hsub hs

#print axioms cliqueFree_six_of_isVertexCritical_five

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

/-- A 5-vertex-critical graph has minimum degree at least five: a vertex of degree at most
four could be reinserted into a five-coloring of its deletion using an unused color. -/
theorem five_le_degree_of_isVertexCritical_five (G : SimpleGraph (Fin 8))
    [DecidableRel G.Adj]
    (hcrit : IsVertexCritical G 5) (v : Fin 8) : 5 ≤ G.degree v := by
  classical
  by_contra hnot
  have hle4 : G.degree v ≤ 4 := by omega
  obtain ⟨C⟩ := hcrit.2 v
  let used : Finset (Fin 5) := (G.neighborFinset v).image fun w =>
    if hw : w ≠ v then C ⟨w,hw⟩ else 0
  have hcardused : used.card ≤ 4 := by
    calc used.card ≤ (G.neighborFinset v).card := Finset.card_image_le
      _ = G.degree v := rfl
      _ ≤ 4 := hle4
  have hex : ∃ c : Fin 5, c ∉ used := by
    by_contra hno
    have hall : ∀ c : Fin 5, c ∈ used := not_exists_not.mp hno
    have hsub : (Finset.univ : Finset (Fin 5)) ⊆ used := by
      intro c hc
      exact hall c
    have hcardle := Finset.card_le_card hsub
    simp at hcardle
    omega
  obtain ⟨c,hcunused⟩ := hex
  apply hcrit.1
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => if hx : x = v then c else C ⟨x,hx⟩) ?_⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst x; subst y; exact (G.ne_of_adj hxy rfl).elim
  · subst x
    have hmem : C ⟨y,hy⟩ ∈ used := by
      apply Finset.mem_image.mpr
      refine ⟨y,?_,?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        exact hxy
      · simp [hy]
    simp [hy]
    intro hcEq
    rw [← hcEq] at hmem
    exact hcunused hmem
  · subst y
    have hmem : C ⟨x,hx⟩ ∈ used := by
      apply Finset.mem_image.mpr
      refine ⟨x,?_,?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        exact hxy.symm
      · simp [hx]
    simp [hx]
    intro hcEq
    rw [hcEq] at hmem
    exact hcunused hmem
  · simp [hx,hy]
    have hadj : (G.induce {w | w ≠ v}).Adj ⟨x,hx⟩ ⟨y,hy⟩ := hxy
    exact C.valid hadj

#print axioms five_le_degree_of_isVertexCritical_five

#print axioms colorable_succ_of_delete_colorable
#print axioms colorable_six_of_isVertexCritical_five
#print axioms exact_six_of_isVertexCritical_five
#print axioms complement_degree_le_two_of_min_degree_five
#print axioms complement_indepNum_le_five_of_cliquefree_six
