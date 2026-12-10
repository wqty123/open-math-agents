import Mathlib

set_option maxRecDepth 1000000

/-!
Semantic counting interfaces for order-8 lowclique exact covers.

The first theorem is independent of the concrete order-8 graph: if a family of blocks covers
every edge of a finite edge set exactly once, then edge count equals the sum of the numbers of
covered edges inside the blocks.  The remaining definitions instantiate the order-8 type split
used by the aggregate kernel certificate.
-/

namespace E19Order8CoverCounting

open Finset

/-- Edges are two-element vertex sets. -/
abbrev Edge8 := Finset (Fin 8)

def coversEdgeBool (C : Finset (Fin 8)) (e : Edge8) : Bool :=
  (List.finRange 8).all fun v => decide (v ∈ e → v ∈ C)

/-- Boolean endpoint containment, with a semantic subset interface. -/
def coversEdge (C : Finset (Fin 8)) (e : Edge8) : Prop :=
  coversEdgeBool C e = true

theorem coversEdge_iff_subset (C : Finset (Fin 8)) (e : Edge8) :
    coversEdge C e ↔ e ⊆ C := by
  unfold coversEdge coversEdgeBool
  constructor
  · intro h x hx
    have hxl : x ∈ List.finRange 8 := List.mem_finRange x
    have hb := List.all_eq_true.mp h x hxl
    exact (of_decide_eq_true hb) hx
  · intro hsub
    apply List.all_eq_true.mpr
    intro x hxl
    apply decide_eq_true
    exact fun hxe => hsub hxe

/-- Exact cover of a finite edge set by a family of vertex blocks. -/
def ExactCover (E : Finset Edge8) (F : Finset (Finset (Fin 8))) : Prop :=
  ∀ e ∈ E, ∃ C, C ∈ F ∧ coversEdge C e ∧
    ∀ D, D ∈ F → coversEdge D e → D = C

def edgesOfIn (E : Finset Edge8) (C : Finset (Fin 8)) : Finset Edge8 :=
  E.filter fun e => coversEdgeBool C e = true

theorem edgeSet_eq_biUnion_edgesOfIn
    (E : Finset Edge8) (F : Finset (Finset (Fin 8))) (h : ExactCover E F) :
    E = F.biUnion fun C => edgesOfIn E C := by
  ext e
  constructor
  · intro he
    obtain ⟨C, hCF, heC, -⟩ := h e he
    apply Finset.mem_biUnion.mpr
    refine ⟨C, hCF, ?_⟩
    exact Finset.mem_filter.mpr ⟨he, heC⟩
  · intro he
    obtain ⟨C, hCF, heC⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp heC).1

theorem edgesOfIn_pairwise_disjoint
    (E : Finset Edge8) (F : Finset (Finset (Fin 8))) (h : ExactCover E F) :
    Set.PairwiseDisjoint (↑F : Set (Finset (Fin 8))) (fun C => edgesOfIn E C) := by
  intro C hC D hD hCD
  apply Finset.disjoint_left.mpr
  intro e heC heD
  have heE : e ∈ E := (Finset.mem_filter.mp heC).1
  obtain ⟨C0, hC0F, heC0, huniq⟩ := h e heE
  have hCC0 : C = C0 := by
    have hce : coversEdge C e := (Finset.mem_filter.mp heC).2
    exact huniq C hC hce
  have hDC0 : D = C0 := by
    have hde : coversEdge D e := (Finset.mem_filter.mp heD).2
    exact huniq D hD hde
  exact hCD (hCC0.trans hDC0.symm)

/-- Exact-cover edge counting, before shape aggregation. -/
theorem exactCover_card_eq_sum_edgesOfIn
    (E : Finset Edge8) (F : Finset (Finset (Fin 8))) (h : ExactCover E F) :
    E.card = ∑ C ∈ F, (edgesOfIn E C).card := by
  calc
    E.card = (F.biUnion fun C => edgesOfIn E C).card :=
      congrArg Finset.card (edgeSet_eq_biUnion_edgesOfIn E F h)
    _ = ∑ C ∈ F, (edgesOfIn E C).card :=
      Finset.card_biUnion (edgesOfIn_pairwise_disjoint E F h)

/-- Exact cover restricts to any subset of edges. -/
theorem exactCover_subset
    {E E0 : Finset Edge8} {F : Finset (Finset (Fin 8))}
    (h : ExactCover E F) (hsub : E0 ⊆ E) : ExactCover E0 F := by
  intro e he
  exact h e (hsub he)

/-- Vertex-type split: A = vertices 0,...,4 and B = vertices 5,...,7. -/
def isA (v : Fin 8) : Bool := v.val < 5

def aCount (X : Finset (Fin 8)) : ℕ :=
  (X.filter fun v => isA v = true).card

def isAAEdge (e : Edge8) : Bool := aCount e = 2
def isABEdge (e : Edge8) : Bool := aCount e = 1
def isBBEdge (e : Edge8) : Bool := aCount e = 0

/-- Concrete adjacency masks of the order-8 lowclique graph. -/
def adjMasks : List ℕ := [236,248,241,227,230,223,191,127]

def adjacent (u v : Fin 8) : Bool :=
  Nat.testBit (adjMasks.getD u.val 0) v.val

def orderedPairs : Finset (Fin 8 × Fin 8) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2

def edgeOfPair (p : Fin 8 × Fin 8) : Edge8 := {p.1, p.2}

/-- All graph edges as two-element finsets. -/
def graphEdges : Finset Edge8 :=
  (orderedPairs.filter fun p => adjacent p.1 p.2 = true).image edgeOfPair

def graphAAEdges : Finset Edge8 := graphEdges.filter fun e => isAAEdge e = true
def graphABEdges : Finset Edge8 := graphEdges.filter fun e => isABEdge e = true
def graphBBEdges : Finset Edge8 := graphEdges.filter fun e => isBBEdge e = true

theorem graphAAEdges_subset : graphAAEdges ⊆ graphEdges := by
  intro e he
  exact (Finset.mem_filter.mp he).1

theorem graphABEdges_subset : graphABEdges ⊆ graphEdges := by
  intro e he
  exact (Finset.mem_filter.mp he).1

theorem graphBBEdges_subset : graphBBEdges ⊆ graphEdges := by
  intro e he
  exact (Finset.mem_filter.mp he).1

/-- Concrete order-8 edge-type totals. -/
theorem graph_edge_type_cards :
    graphAAEdges.card = 5 ∧ graphABEdges.card = 15 ∧ graphBBEdges.card = 3 := by
  decide

/-- A block is a graph clique when every two distinct vertices are adjacent. -/
def IsOrder8Clique (C : Finset (Fin 8)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → adjacent u v = true

def aaContribution (C : Finset (Fin 8)) : ℕ :=
  ((C.powersetCard 2).filter fun e => isAAEdge e = true).card

def abContribution (C : Finset (Fin 8)) : ℕ :=
  ((C.powersetCard 2).filter fun e => isABEdge e = true).card

def bbContribution (C : Finset (Fin 8)) : ℕ :=
  ((C.powersetCard 2).filter fun e => isBBEdge e = true).card

/-- Finite semantic check of the aggregate coefficients: for every order-8 clique, the number
of same/cross-type internal pairs is exactly the coefficient used in the 63 aggregate rows. -/
theorem clique_contribution_coefficients (C : Finset (Fin 8)) :
    aaContribution C = (aCount C) * (aCount C - 1) / 2 ∧
    abContribution C = (aCount C) * (C.card - aCount C) ∧
    bbContribution C = (C.card - aCount C) * (C.card - aCount C - 1) / 2 := by
  -- finite reflection over the 256 vertex subsets
  revert C
  decide

#print axioms E19Order8CoverCounting.exactCover_card_eq_sum_edgesOfIn
#print axioms E19Order8CoverCounting.graph_edge_type_cards
#print axioms E19Order8CoverCounting.clique_contribution_coefficients

end E19Order8CoverCounting
