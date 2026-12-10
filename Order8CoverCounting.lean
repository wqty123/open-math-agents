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

def isOrder8CliqueBool (C : Finset (Fin 8)) : Bool :=
  (List.finRange 8).all fun u =>
    (List.finRange 8).all fun v =>
      if u ∈ C ∧ v ∈ C ∧ u ≠ v then adjacent u v else true

/-- A block is a graph clique when every two distinct vertices are adjacent. -/
abbrev IsOrder8Clique (C : Finset (Fin 8)) : Prop :=
  isOrder8CliqueBool C = true

def aaContribution (C : Finset (Fin 8)) : ℕ :=
  ((C.powersetCard 2).filter fun e => isAAEdge e = true).card

def abContribution (C : Finset (Fin 8)) : ℕ :=
  ((C.powersetCard 2).filter fun e => isABEdge e = true).card

def bbContribution (C : Finset (Fin 8)) : ℕ :=
  ((C.powersetCard 2).filter fun e => isBBEdge e = true).card

/-- Under the clique hypothesis, type-restricted graph edges inside a block are exactly all
same-type unordered pairs of the block.  These are finite reflected equalities over the 256
vertex subsets. -/
theorem graphAA_edgesOfIn_eq_powerset (C : Finset (Fin 8)) (h : IsOrder8Clique C) :
    edgesOfIn graphAAEdges C = (C.powersetCard 2).filter fun e => isAAEdge e = true := by
  revert C
  decide

theorem graphAB_edgesOfIn_eq_powerset (C : Finset (Fin 8)) (h : IsOrder8Clique C) :
    edgesOfIn graphABEdges C = (C.powersetCard 2).filter fun e => isABEdge e = true := by
  revert C
  decide

theorem graphBB_edgesOfIn_eq_powerset (C : Finset (Fin 8)) (h : IsOrder8Clique C) :
    edgesOfIn graphBBEdges C = (C.powersetCard 2).filter fun e => isBBEdge e = true := by
  revert C
  decide

/-- Finite semantic check of the aggregate coefficients: for every order-8 clique, the number
of same/cross-type internal pairs is exactly the coefficient used in the 63 aggregate rows. -/
theorem clique_contribution_coefficients (C : Finset (Fin 8)) :
    aaContribution C = (aCount C) * (aCount C - 1) / 2 ∧
    abContribution C = (aCount C) * (C.card - aCount C) ∧
    bbContribution C = (C.card - aCount C) * (C.card - aCount C - 1) / 2 := by
  -- finite reflection over the 256 vertex subsets
  revert C
  decide

/-- Exact-cover counting transferred to the three clique-contribution functions. -/
theorem exactCover_aa_sum_contribution
    (F : Finset (Finset (Fin 8))) (h : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C) :
    5 = ∑ C ∈ F, aaContribution C := by
  have hsub := exactCover_subset h graphAAEdges_subset
  have hcount := exactCover_card_eq_sum_edgesOfIn graphAAEdges F hsub
  have hcard : graphAAEdges.card = 5 := graph_edge_type_cards.1
  have hsum : (∑ C ∈ F, (edgesOfIn graphAAEdges C).card) =
      ∑ C ∈ F, aaContribution C := by
    apply Finset.sum_congr rfl
    intro C hC
    rw [graphAA_edgesOfIn_eq_powerset C (hclique C hC)]
    rfl
  rw [hcard, hsum] at hcount
  exact hcount

theorem exactCover_ab_sum_contribution
    (F : Finset (Finset (Fin 8))) (h : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C) :
    15 = ∑ C ∈ F, abContribution C := by
  have hsub := exactCover_subset h graphABEdges_subset
  have hcount := exactCover_card_eq_sum_edgesOfIn graphABEdges F hsub
  have hcard : graphABEdges.card = 15 := graph_edge_type_cards.2.1
  have hsum : (∑ C ∈ F, (edgesOfIn graphABEdges C).card) =
      ∑ C ∈ F, abContribution C := by
    apply Finset.sum_congr rfl
    intro C hC
    rw [graphAB_edgesOfIn_eq_powerset C (hclique C hC)]
    rfl
  rw [hcard, hsum] at hcount
  exact hcount

theorem exactCover_bb_sum_contribution
    (F : Finset (Finset (Fin 8))) (h : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C) :
    3 = ∑ C ∈ F, bbContribution C := by
  have hsub := exactCover_subset h graphBBEdges_subset
  have hcount := exactCover_card_eq_sum_edgesOfIn graphBBEdges F hsub
  have hcard : graphBBEdges.card = 3 := graph_edge_type_cards.2.2
  have hsum : (∑ C ∈ F, (edgesOfIn graphBBEdges C).card) =
      ∑ C ∈ F, bbContribution C := by
    apply Finset.sum_congr rfl
    intro C hC
    rw [graphBB_edgesOfIn_eq_powerset C (hclique C hC)]
    rfl
  rw [hcard, hsum] at hcount
  exact hcount

/-- Number of B-type vertices in a block, written without a separate filter. -/
def bCount (C : Finset (Fin 8)) : ℕ := C.card - aCount C

/-- Aggregate shape key `(number of A vertices, number of B vertices)`. -/
def shapeKey (C : Finset (Fin 8)) : ℕ × ℕ := (aCount C, bCount C)

/-- The nine shape keys possible in an order-8 clique, in the certificate order
`(aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb)`. -/
def shapeKeys : Finset (ℕ × ℕ) :=
  {(2,0),(1,1),(0,2),(2,1),(1,2),(0,3),(2,2),(1,3),(2,3)}

/-- Finite reflection of the structural fact that order-8 cliques have at most two A vertices
(and of course at most three B vertices), hence exactly one of the nine certificate shapes. -/
theorem shapeKey_mem_shapeKeys_of_clique (C : Finset (Fin 8)) (h : IsOrder8Clique C)
    (hsize : 2 ≤ C.card ∧ C.card ≤ 5) :
    shapeKey C ∈ shapeKeys := by
  revert C
  decide

def shapeFiber (F : Finset (Finset (Fin 8))) (key : ℕ × ℕ) : Finset (Finset (Fin 8)) :=
  F.filter fun C => shapeKey C = key

theorem sum_aaContribution_eq_fiber_coefficients
    (F : Finset (Finset (Fin 8))) :
    ∑ key ∈ F.image shapeKey,
        (key.1 * (key.1 - 1) / 2) * (shapeFiber F key).card =
      ∑ C ∈ F, aaContribution C := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := F) (t := F.image shapeKey) (g := shapeKey)
    (fun C hC => Finset.mem_image_of_mem shapeKey hC) aaContribution
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro key hk
  symm
  unfold shapeFiber
  rw [Finset.sum_const_nat]
  · rw [Nat.mul_comm]
  · intro C hC
    have hkey : shapeKey C = key := (Finset.mem_filter.mp hC).2
    have hca : aCount C = key.1 := congrArg Prod.fst hkey
    have hcoeff := (clique_contribution_coefficients C).1
    rwa [hca] at hcoeff

theorem sum_aaContribution_eq_fixed_fiber_coefficients
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∑ key ∈ shapeKeys,
        (key.1 * (key.1 - 1) / 2) * (shapeFiber F key).card =
      ∑ C ∈ F, aaContribution C := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := F) (t := shapeKeys) (g := shapeKey)
    (fun C hC => shapeKey_mem_shapeKeys_of_clique C (hclique C hC) (hsize C hC)) aaContribution
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro key hk
  symm
  unfold shapeFiber
  rw [Finset.sum_const_nat]
  · rw [Nat.mul_comm]
  · intro C hC
    have hkey : shapeKey C = key := (Finset.mem_filter.mp hC).2
    have hca : aCount C = key.1 := congrArg Prod.fst hkey
    have hcoeff := (clique_contribution_coefficients C).1
    rwa [hca] at hcoeff

theorem sum_abContribution_eq_fixed_fiber_coefficients
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∑ key ∈ shapeKeys,
        (key.1 * key.2) * (shapeFiber F key).card =
      ∑ C ∈ F, abContribution C := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := F) (t := shapeKeys) (g := shapeKey)
    (fun C hC => shapeKey_mem_shapeKeys_of_clique C (hclique C hC) (hsize C hC)) abContribution
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro key hk
  symm
  unfold shapeFiber
  rw [Finset.sum_const_nat]
  · rw [Nat.mul_comm]
  · intro C hC
    have hkey : shapeKey C = key := (Finset.mem_filter.mp hC).2
    have hca : aCount C = key.1 := congrArg Prod.fst hkey
    have hcb : bCount C = key.2 := congrArg Prod.snd hkey
    have hcoeff := (clique_contribution_coefficients C).2.1
    unfold bCount at hcb
    have hcb' : C.card - key.1 = key.2 := by
      rwa [hca] at hcb
    rw [hca] at hcoeff
    rw [hcb'] at hcoeff
    exact hcoeff

theorem sum_bbContribution_eq_fixed_fiber_coefficients
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∑ key ∈ shapeKeys,
        (key.2 * (key.2 - 1) / 2) * (shapeFiber F key).card =
      ∑ C ∈ F, bbContribution C := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := F) (t := shapeKeys) (g := shapeKey)
    (fun C hC => shapeKey_mem_shapeKeys_of_clique C (hclique C hC) (hsize C hC)) bbContribution
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro key hk
  symm
  unfold shapeFiber
  rw [Finset.sum_const_nat]
  · rw [Nat.mul_comm]
  · intro C hC
    have hkey : shapeKey C = key := (Finset.mem_filter.mp hC).2
    have hcb : bCount C = key.2 := congrArg Prod.snd hkey
    have hcoeff := (clique_contribution_coefficients C).2.2
    unfold bCount at hcb
    rwa [hcb] at hcoeff

theorem sum_abContribution_eq_fiber_coefficients
    (F : Finset (Finset (Fin 8))) :
    ∑ key ∈ F.image shapeKey,
        (key.1 * key.2) * (shapeFiber F key).card =
      ∑ C ∈ F, abContribution C := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := F) (t := F.image shapeKey) (g := shapeKey)
    (fun C hC => Finset.mem_image_of_mem shapeKey hC) abContribution
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro key hk
  symm
  unfold shapeFiber
  rw [Finset.sum_const_nat]
  · rw [Nat.mul_comm]
  · intro C hC
    have hkey : shapeKey C = key := (Finset.mem_filter.mp hC).2
    have hca : aCount C = key.1 := congrArg Prod.fst hkey
    have hcb : bCount C = key.2 := congrArg Prod.snd hkey
    have hcoeff := (clique_contribution_coefficients C).2.1
    unfold bCount at hcb
    have hcb' : C.card - key.1 = key.2 := by
      rwa [hca] at hcb
    rw [hca] at hcoeff
    rw [hcb'] at hcoeff
    exact hcoeff

theorem sum_bbContribution_eq_fiber_coefficients
    (F : Finset (Finset (Fin 8))) :
    ∑ key ∈ F.image shapeKey,
        (key.2 * (key.2 - 1) / 2) * (shapeFiber F key).card =
      ∑ C ∈ F, bbContribution C := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := F) (t := F.image shapeKey) (g := shapeKey)
    (fun C hC => Finset.mem_image_of_mem shapeKey hC) bbContribution
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro key hk
  symm
  unfold shapeFiber
  rw [Finset.sum_const_nat]
  · rw [Nat.mul_comm]
  · intro C hC
    have hkey : shapeKey C = key := (Finset.mem_filter.mp hC).2
    have hcb : bCount C = key.2 := congrArg Prod.snd hkey
    have hcoeff := (clique_contribution_coefficients C).2.2
    unfold bCount at hcb
    rwa [hcb] at hcoeff

def countAA (F : Finset (Finset (Fin 8))) : ℕ := (shapeFiber F (2,0)).card
def countAB (F : Finset (Finset (Fin 8))) : ℕ := (shapeFiber F (1,1)).card
def countBB (F : Finset (Finset (Fin 8))) : ℕ := (shapeFiber F (0,2)).card
def countAAB (F : Finset (Finset (Fin 8))) : ℕ := (shapeFiber F (2,1)).card
def countABB (F : Finset (Finset (Fin 8))) : ℕ := (shapeFiber F (1,2)).card
def countBBB (F : Finset (Finset (Fin 8))) : ℕ := (shapeFiber F (0,3)).card
def countAABB (F : Finset (Finset (Fin 8))) : ℕ := (shapeFiber F (2,2)).card
def countABBB (F : Finset (Finset (Fin 8))) : ℕ := (shapeFiber F (1,3)).card
def countAABBB (F : Finset (Finset (Fin 8))) : ℕ := (shapeFiber F (2,3)).card

theorem aa_fixed_fiber_expansion (F : Finset (Finset (Fin 8))) :
    (∑ key ∈ shapeKeys, (key.1 * (key.1 - 1) / 2) * (shapeFiber F key).card) =
      countAA F + countAAB F + countAABB F + countAABBB F := by
  norm_num [shapeKeys, countAA, countAAB, countAABB, countAABBB]
  omega

theorem bb_fixed_fiber_expansion (F : Finset (Finset (Fin 8))) :
    (∑ key ∈ shapeKeys, (key.2 * (key.2 - 1) / 2) * (shapeFiber F key).card) =
      countBB F + countABB F + 3 * countBBB F + countAABB F +
        3 * countABBB F + 3 * countAABBB F := by
  norm_num [shapeKeys, countBB, countABB, countBBB, countAABB, countABBB, countAABBB]
  omega

theorem ab_fixed_fiber_expansion (F : Finset (Finset (Fin 8))) :
    (∑ key ∈ shapeKeys, (key.1 * key.2) * (shapeFiber F key).card) =
      countAB F + 2 * countAAB F + 2 * countABB F + 4 * countAABB F +
        3 * countABBB F + 6 * countAABBB F := by
  norm_num [shapeKeys, countAB, countAAB, countABB, countAABB, countABBB, countAABBB]
  omega

/-- Exact nine-variable aggregate equations induced by a geometric exact clique cover.
These equations are precisely the input validity conditions of `mem_enumAggregates_of_valid`
in the order-8 kernel certificate. -/
theorem exactCover_shape_count_equations
    (F : Finset (Finset (Fin 8))) (h : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    countAA F + countAAB F + countAABB F + countAABBB F = 5 ∧
    countBB F + countABB F + 3 * countBBB F + countAABB F +
      3 * countABBB F + 3 * countAABBB F = 3 ∧
    countAB F + 2 * countAAB F + 2 * countABB F + 4 * countAABB F +
      3 * countABBB F + 6 * countAABBB F = 15 := by
  have haaFixed := sum_aaContribution_eq_fixed_fiber_coefficients F hclique hsize
  rw [aa_fixed_fiber_expansion F] at haaFixed
  have haaTotal := exactCover_aa_sum_contribution F h hclique
  have hbbFixed := sum_bbContribution_eq_fixed_fiber_coefficients F hclique hsize
  rw [bb_fixed_fiber_expansion F] at hbbFixed
  have hbbTotal := exactCover_bb_sum_contribution F h hclique
  have habFixed := sum_abContribution_eq_fixed_fiber_coefficients F hclique hsize
  rw [ab_fixed_fiber_expansion F] at habFixed
  have habTotal := exactCover_ab_sum_contribution F h hclique
  exact ⟨haaFixed.trans haaTotal.symm, hbbFixed.trans hbbTotal.symm,
    habFixed.trans habTotal.symm⟩

/-- Fiber-level AA/AB/AB aggregate equations induced by every exact clique cover.  This is the
semantic input to the bounded integer aggregation certificate. -/
theorem exactCover_aggregate_fiber_equations
    (F : Finset (Finset (Fin 8))) (h : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C) :
    (∑ key ∈ F.image shapeKey,
        (key.1 * (key.1 - 1) / 2) * (shapeFiber F key).card = 5) ∧
    (∑ key ∈ F.image shapeKey,
        (key.1 * key.2) * (shapeFiber F key).card = 15) ∧
    (∑ key ∈ F.image shapeKey,
        (key.2 * (key.2 - 1) / 2) * (shapeFiber F key).card = 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_aaContribution_eq_fiber_coefficients F]
    exact (exactCover_aa_sum_contribution F h hclique).symm
  · rw [sum_abContribution_eq_fiber_coefficients F]
    exact (exactCover_ab_sum_contribution F h hclique).symm
  · rw [sum_bbContribution_eq_fiber_coefficients F]
    exact (exactCover_bb_sum_contribution F h hclique).symm


#print axioms E19Order8CoverCounting.exactCover_card_eq_sum_edgesOfIn
#print axioms E19Order8CoverCounting.graph_edge_type_cards
#print axioms E19Order8CoverCounting.graphAA_edgesOfIn_eq_powerset
#print axioms E19Order8CoverCounting.clique_contribution_coefficients
#print axioms E19Order8CoverCounting.exactCover_aggregate_fiber_equations
#print axioms E19Order8CoverCounting.exactCover_shape_count_equations

end E19Order8CoverCounting
