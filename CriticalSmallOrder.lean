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


/-- Collapse two disjoint nonedges.  This yields a proper coloring with two repeated colors. -/
noncomputable def collapseTwoColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x₁ y₁ x₂ y₂ : V)
    (hx1y1 : x₁ ≠ y₁) (hx2y2 : x₂ ≠ y₂)
    (hd12 : x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ y₁ ≠ x₂ ∧ y₁ ≠ y₂)
    (hxy1 : ¬ G.Adj x₁ y₁) (hxy2 : ¬ G.Adj x₂ y₂) :
    G.Coloring (↥((Finset.univ : Finset V).image fun z => if z = y₁ then x₁ else if z = y₂ then x₂ else z)) := by
  classical
  let f : V → V := fun z => if z = y₁ then x₁ else if z = y₂ then x₂ else z
  refine SimpleGraph.Coloring.mk
    (fun z => ⟨f z, Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩⟩) ?_
  intro a b hab heq
  have hval : f a = f b := congrArg Subtype.val heq
  unfold f at hval
  split_ifs at hval <;> subst_vars <;> first | exact G.irrefl hab | grind [SimpleGraph.adj_symm]


#print collapseTwoColoring

/-- If a seven-vertex graph has two disjoint nonedges, it is five-colorable: collapse each
nonedge to one color and compress the at-most-five-color image. -/
theorem colorable5_of_two_disjoint_nonedges_fin7
    (G : SimpleGraph (Fin 7)) (x₁ y₁ x₂ y₂ : Fin 7)
    (hx1y1 : x₁ ≠ y₁) (hx2y2 : x₂ ≠ y₂)
    (hd12 : x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ y₁ ≠ x₂ ∧ y₁ ≠ y₂)
    (hxy1 : ¬ G.Adj x₁ y₁) (hxy2 : ¬ G.Adj x₂ y₂) :
    G.Colorable 5 := by
  classical
  let f : Fin 7 → Fin 7 := fun z => if z = y₁ then x₁ else if z = y₂ then x₂ else z
  let IMG : Finset (Fin 7) := (Finset.univ : Finset (Fin 7)).image f
  have C : G.Coloring ↥IMG := collapseTwoColoring G x₁ y₁ x₂ y₂ hx1y1 hx2y2 hd12 hxy1 hxy2
  have hy1not : y₁ ∉ IMG := by
    intro hy
    obtain ⟨z,hz,hzf⟩ := Finset.mem_image.mp hy
    dsimp [f] at hzf
    by_cases hz1 : z = y₁
    · simp [hz1] at hzf
      exact hx1y1 hzf
    · by_cases hz2 : z = y₂
      · have h21 : y₂ ≠ y₁ := fun h => hd12.2.2.2 h.symm
        simp [hz2, h21] at hzf
        exact hd12.2.2.1 hzf.symm
      · simp [hz1, hz2] at hzf
  have hy2not : y₂ ∉ IMG := by
    intro hy
    obtain ⟨z,hz,hzf⟩ := Finset.mem_image.mp hy
    dsimp [f] at hzf
    by_cases hz1 : z = y₁
    · simp [hz1] at hzf
      exact hd12.2.1 hzf
    · by_cases hz2 : z = y₂
      · have h21 : y₂ ≠ y₁ := fun h => hd12.2.2.2 h.symm
        simp [hz2, h21] at hzf
        exact hx2y2 hzf
      · simp [hz1, hz2] at hzf
  have himgsub : IMG ⊆ ((Finset.univ.erase y₁).erase y₂) := by
    intro z hz
    rw [Finset.mem_erase, Finset.mem_erase]
    constructor
    · intro hzy2
      exact hy2not (hzy2 ▸ hz)
    constructor
    · intro hzy1
      exact hy1not (hzy1 ▸ hz)
    · exact Finset.mem_univ z
  have hcardIMG : IMG.card ≤ 5 := by
    calc IMG.card ≤ (((Finset.univ.erase y₁).erase y₂) : Finset (Fin 7)).card := Finset.card_le_card himgsub
      _ = 5 := by
          have h21 : y₂ ≠ y₁ := fun h => hd12.2.2.2 h.symm
          simp [h21]
  have hftcard : Fintype.card ↥IMG = IMG.card := by simp
  have hcolsmall : G.Colorable (Fintype.card ↥IMG) := C.colorable
  exact (hcolsmall.mono (by omega : Fintype.card ↥IMG ≤ 5))

#print axioms colorable5_of_two_disjoint_nonedges_fin7


/-- Two distinct nonneighbors of the same vertex in a five-critical graph on seven vertices
already contradict the critical minimum-degree lower bound. -/
theorem not_two_nonedges_same_vertex_of_isVertexCritical_fin7
    (G : SimpleGraph (Fin 7))
    (hcrit : E19CriticalSubgraph.IsVertexCritical G 5)
    {x y z : Fin 7} (hxyne : x ≠ y) (hxzne : x ≠ z) (hyz : y ≠ z)
    (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) : False := by
  classical
  have hge := E19CriticalSubgraph.degree_ge_of_isVertexCritical hcrit x
  have hsub : G.neighborFinset x ⊆ (((Finset.univ.erase x).erase y).erase z) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
    constructor
    · intro hwx
      subst w
      exact hxz hw
    constructor
    · intro hwy
      subst w
      exact hxy hw
    constructor
    · intro hwx2
      subst w
      exact G.irrefl hw
    · exact Finset.mem_univ w
  have hcardle : G.degree x ≤ 4 := by
    calc G.degree x = (G.neighborFinset x).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ ((((Finset.univ.erase x).erase y).erase z) : Finset (Fin 7)).card := Finset.card_le_card hsub
      _ = 4 := by
        have hmemy : y ∈ (Finset.univ : Finset (Fin 7)).erase x := by
          rw [Finset.mem_erase]
          exact ⟨hxyne.symm, Finset.mem_univ y⟩
        have hmemz : z ∈ ((Finset.univ : Finset (Fin 7)).erase x).erase y := by
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨hyz.symm, hxzne.symm, Finset.mem_univ z⟩
        rw [Finset.card_erase_of_mem hmemz, Finset.card_erase_of_mem hmemy,
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  omega

#print axioms not_two_nonedges_same_vertex_of_isVertexCritical_fin7


/-- In a five-critical graph on seven vertices there is at most one unordered nonedge:
two disjoint nonedges would give a five-coloring, while two nonedges sharing a vertex
contradict minimum degree five. -/
theorem nonedge_pair_eq_of_isVertexCritical_fin7
    (G : SimpleGraph (Fin 7))
    (hcrit : E19CriticalSubgraph.IsVertexCritical G 5)
    {x y z w : Fin 7} (hxyne : x ≠ y) (hzwne : z ≠ w)
    (hxy : ¬ G.Adj x y) (hzw : ¬ G.Adj z w) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  classical
  by_contra hnot
  have hxz : x ≠ z := by
    intro h
    subst z
    have hyw : y ≠ w := by
      intro hyw
      exact hnot (Or.inl ⟨rfl,hyw⟩)
    have hxw : x ≠ w := by
      intro hxw
      exact hzwne hxw
    exact not_two_nonedges_same_vertex_of_isVertexCritical_fin7
      G hcrit hxyne hxw hyw hxy hzw
  have hxw : x ≠ w := by
    intro h
    subst w
    have hyz' : y ≠ z := by
      intro hyz'
      exact hnot (Or.inr ⟨rfl,hyz'⟩)
    have hxz' : x ≠ z := by
      intro hxz'
      exact hzwne hxz'.symm
    have hzx' : ¬ G.Adj x z := fun hadj => hzw (G.adj_symm hadj)
    exact not_two_nonedges_same_vertex_of_isVertexCritical_fin7
      G hcrit hxyne hxz' hyz' hxy hzx'
  have hyz : y ≠ z := by
    intro h
    subst z
    have hxw' : x ≠ w := by
      intro hxw'
      exact hnot (Or.inr ⟨hxw',rfl⟩)
    have hyw' : y ≠ w := by
      intro hyw'
      exact hzwne hyw'
    have hyx' : ¬ G.Adj y x := fun hadj => hxy (G.adj_symm hadj)
    exact not_two_nonedges_same_vertex_of_isVertexCritical_fin7
      G hcrit hxyne.symm hyw' hxw' hyx' hzw
  have hyw : y ≠ w := by
    intro h
    subst w
    have hxz' : x ≠ z := by
      intro hxz'
      exact hnot (Or.inl ⟨hxz',rfl⟩)
    have hyz' : y ≠ z := by
      intro hyz'
      exact hzwne hyz'.symm
    have hyx' : ¬ G.Adj y x := fun hadj => hxy (G.adj_symm hadj)
    have hzy' : ¬ G.Adj y z := fun hadj => hzw (G.adj_symm hadj)
    exact not_two_nonedges_same_vertex_of_isVertexCritical_fin7
      G hcrit hxyne.symm hyz' hxz' hyx' hzy'
  exact hcrit.1 (colorable5_of_two_disjoint_nonedges_fin7
    G x y z w hxyne hzwne ⟨hxz,hxw,hyz,hyw⟩ hxy hzw)

#print axioms nonedge_pair_eq_of_isVertexCritical_fin7


/-- There is no five-vertex-critical graph on seven vertices.  Minimum degree five implies
that distinct nonedges cannot share a vertex; two disjoint nonedges would collapse to a
five-coloring.  Hence there is at most one nonedge, and deleting an endpoint leaves a
six-clique, contradicting five-colorability of the deletion. -/
theorem not_isVertexCritical_five_fin7
    (G : SimpleGraph (Fin 7)) :
    ¬ E19CriticalSubgraph.IsVertexCritical G 5 := by
  classical
  intro hcrit
  by_cases hnon : ∃ x y : Fin 7, x ≠ y ∧ ¬ G.Adj x y
  · obtain ⟨x,y,hxyne,hxy⟩ := hnon
    have hcolor := hcrit.2 x
    have hclique : (G.induce {w | w ≠ x}).IsNClique 6 Finset.univ := by
      constructor
      · intro a _ha b _hb habne
        rw [SimpleGraph.induce_adj]
        by_contra hnadj
        have habval : a.1 ≠ b.1 := fun h => habne (Subtype.ext h)
        have hp := nonedge_pair_eq_of_isVertexCritical_fin7
          G hcrit hxyne habval hxy hnadj
        rcases hp with ⟨h1,_h2⟩ | ⟨h1,_h2⟩
        · exact a.2 h1.symm
        · exact b.2 h1.symm
      · rw [Finset.card_univ]
        rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin 7)).erase x) (by intro w; simp)]
        simp
    exact (hcolor.cliqueFree (by decide : 5 < 6)) Finset.univ hclique
  · let v : Fin 7 := ⟨0, by decide⟩
    have hcolor := hcrit.2 v
    have hclique : (G.induce {w | w ≠ v}).IsNClique 6 Finset.univ := by
      constructor
      · intro a _ha b _hb habne
        rw [SimpleGraph.induce_adj]
        by_contra hnadj
        have habval : a.1 ≠ b.1 := fun h => habne (Subtype.ext h)
        exact hnon ⟨a.1,b.1,habval,hnadj⟩
      · rw [Finset.card_univ]
        rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin 7)).erase v) (by intro w; simp)]
        simp
    exact (hcolor.cliqueFree (by decide : 5 < 6)) Finset.univ hclique

#print axioms not_isVertexCritical_five_fin7


end E19CriticalSmallOrder
