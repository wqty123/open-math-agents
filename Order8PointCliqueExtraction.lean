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




/-- The order-8 graph has clique number at most five, verified by finite reflection over all
vertex subsets. -/
theorem card_le_five_of_isOrder8Clique (C : Finset (Fin 8)) (h : IsOrder8Clique C) :
    C.card ≤ 5 := by
  revert C
  decide

/-! Arithmetic aggregation layer shared with the order-8 kernel certificate. -/

namespace Aggregate

def range (n : Nat) : List Nat := List.range n

/-- Bounded enumeration of aggregate shape-count vectors.  The loops cover the immediate
linear bounds; `aabbb` is determined by the AA edge equation and `ab` by the AB edge equation. -/
def enumAggregates : List (List Nat) :=
  (range 6).flatMap fun aa =>
  (range 6).flatMap fun aab =>
  (range 4).flatMap fun aabb =>
  (range 4).flatMap fun bb =>
  (range 4).flatMap fun abb =>
  (range 2).flatMap fun bbb =>
  (range 2).flatMap fun abbb =>
    let s := aa + aab + aabb
    if s ≤ 5 then
      let aabbb := 5 - s
      let t := 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb
      if t ≤ 15 then
        let ab := 15 - t
        if bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3 then
          [[aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb]]
        else []
      else []
    else []

def aggregateData : List (List Nat) := [
  [0, 1, 1, 3, 0, 0, 2, 0, 0],
  [0, 1, 0, 4, 0, 0, 0, 0, 1],
  [0, 1, 1, 4, 1, 0, 1, 0, 0],
  [0, 3, 2, 4, 0, 0, 1, 0, 0],
  [0, 2, 0, 5, 0, 0, 0, 1, 0],
  [0, 5, 0, 5, 0, 1, 0, 0, 0],
  [0, 1, 1, 5, 2, 0, 0, 0, 0],
  [0, 3, 2, 5, 1, 0, 0, 0, 0],
  [0, 5, 3, 5, 0, 0, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, 3, 0, 0],
  [1, 1, 0, 2, 1, 0, 2, 0, 0],
  [1, 3, 1, 2, 0, 0, 2, 0, 0],
  [1, 3, 0, 3, 0, 0, 0, 0, 1],
  [1, 1, 0, 3, 2, 0, 1, 0, 0],
  [1, 3, 1, 3, 1, 0, 1, 0, 0],
  [1, 5, 2, 3, 0, 0, 1, 0, 0],
  [1, 4, 0, 4, 0, 0, 0, 1, 0],
  [1, 7, 0, 4, 0, 1, 0, 0, 0],
  [1, 1, 0, 4, 3, 0, 0, 0, 0],
  [1, 3, 1, 4, 2, 0, 0, 0, 0],
  [1, 5, 2, 4, 1, 0, 0, 0, 0],
  [1, 7, 3, 4, 0, 0, 0, 0, 0],
  [2, 3, 0, 0, 0, 0, 3, 0, 0],
  [2, 3, 0, 1, 1, 0, 2, 0, 0],
  [2, 5, 1, 1, 0, 0, 2, 0, 0],
  [2, 5, 0, 2, 0, 0, 0, 0, 1],
  [2, 3, 0, 2, 2, 0, 1, 0, 0],
  [2, 5, 1, 2, 1, 0, 1, 0, 0],
  [2, 7, 2, 2, 0, 0, 1, 0, 0],
  [2, 6, 0, 3, 0, 0, 0, 1, 0],
  [2, 9, 0, 3, 0, 1, 0, 0, 0],
  [2, 3, 0, 3, 3, 0, 0, 0, 0],
  [2, 5, 1, 3, 2, 0, 0, 0, 0],
  [2, 7, 2, 3, 1, 0, 0, 0, 0],
  [2, 9, 3, 3, 0, 0, 0, 0, 0],
  [3, 5, 0, 0, 1, 0, 2, 0, 0],
  [3, 7, 1, 0, 0, 0, 2, 0, 0],
  [3, 7, 0, 1, 0, 0, 0, 0, 1],
  [3, 5, 0, 1, 2, 0, 1, 0, 0],
  [3, 7, 1, 1, 1, 0, 1, 0, 0],
  [3, 9, 2, 1, 0, 0, 1, 0, 0],
  [3, 8, 0, 2, 0, 0, 0, 1, 0],
  [3, 11, 0, 2, 0, 1, 0, 0, 0],
  [3, 5, 0, 2, 3, 0, 0, 0, 0],
  [3, 7, 1, 2, 2, 0, 0, 0, 0],
  [3, 9, 2, 2, 1, 0, 0, 0, 0],
  [3, 11, 3, 2, 0, 0, 0, 0, 0],
  [4, 9, 0, 0, 0, 0, 0, 0, 1],
  [4, 7, 0, 0, 2, 0, 1, 0, 0],
  [4, 9, 1, 0, 1, 0, 1, 0, 0],
  [4, 11, 2, 0, 0, 0, 1, 0, 0],
  [4, 10, 0, 1, 0, 0, 0, 1, 0],
  [4, 13, 0, 1, 0, 1, 0, 0, 0],
  [4, 7, 0, 1, 3, 0, 0, 0, 0],
  [4, 9, 1, 1, 2, 0, 0, 0, 0],
  [4, 11, 2, 1, 1, 0, 0, 0, 0],
  [4, 13, 3, 1, 0, 0, 0, 0, 0],
  [5, 12, 0, 0, 0, 0, 0, 1, 0],
  [5, 15, 0, 0, 0, 1, 0, 0, 0],
  [5, 9, 0, 0, 3, 0, 0, 0, 0],
  [5, 11, 1, 0, 2, 0, 0, 0, 0],
  [5, 13, 2, 0, 1, 0, 0, 0, 0],
  [5, 15, 3, 0, 0, 0, 0, 0, 0]]

def validAggregate : List Nat → Bool
  | [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] =>
      aa + aab + aabb + aabbb = 5 &&
      bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3 &&
      ab + 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb = 15
  | _ => false

/-- Simple bounds following immediately from the three linear edge-cover equations.
They justify exactly the bounded box and elimination used by `enumAggregates`. -/
theorem aggregate_bounds (aa ab bb aab abb bbb aabb abbb aabbb : Nat)
    (h1 : aa + aab + aabb + aabbb = 5)
    (h2 : bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3)
    (h3 : ab + 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb = 15) :
    aa ≤ 5 ∧ ab ≤ 15 ∧ bb ≤ 3 ∧ aab ≤ 5 ∧ abb ≤ 3 ∧ bbb ≤ 1 ∧
      aabb ≤ 3 ∧ abbb ≤ 1 ∧ aabbb ≤ 1 := by
  omega

/-- Enumerate compositions of `total` into `parts` parts, each at most5. -/
def comps : Nat → Nat → List (List Nat)
  | 0, total => if total = 0 then [[]] else []
  | parts+1, total =>
      (range 6).flatMap fun x =>
        if x ≤ total then (comps parts (total-x)).map fun xs => x :: xs else []

def suml (xs : List Nat) : Nat := xs.foldl (·+·) 0

def costOf (x : Nat) : Nat := if x ≤ 3 then 2 else if x = 4 then 5 else 9

def incCost (xs : List Nat) : Nat := suml (xs.map costOf)

def incDeficit (x : Nat) : Nat := if x < 3 then 3-x else 0

def incSupport (q : Nat) (xs : List Nat) : Nat := q + suml (xs.map incDeficit)

def aggregateQ : List Nat → Nat
  | [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] => aa+ab+bb+aab+abb+bbb+aabb+abbb+aabbb
  | _ => 0

def aggregateXA : List Nat → Nat
  | [aa,ab,_bb,aab,abb,_bbb,aabb,abbb,aabbb] => 2*aa+ab+2*aab+abb+2*aabb+abbb+2*aabbb
  | _ => 0

def aggregateXB : List Nat → Nat
  | [_aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] => ab+2*bb+aab+2*abb+3*bbb+2*aabb+3*abbb+3*aabbb
  | _ => 0

/-- Combined-incidence arithmetic filter.  If `n4,n5` are the numbers of incidence-4/5
vertices, cost≤23 leaves only `(n4,n5)=(0,0),(1,0),(2,0),(0,1)`.  For each such choice the
support deficit is exactly `24-X+n4+2*n5`, where `X` is total incidence, provided the residual
low-incidence total fits into the remaining low vertices. -/
def permitsCombinedArithmetic (q x : Nat) : Bool :=
  let test := fun n4 n5 =>
    let low := x - 4*n4 - 5*n5
    let k := 8 - n4 - n5
    4*n4 + 5*n5 ≤ x && low ≤ 3*k && 12 ≤ q + 24 - x + n4 + 2*n5
  test 0 0 || test 1 0 || test 2 0 || test 0 1

def permitsArithmetic (v : List Nat) : Bool :=
  permitsCombinedArithmetic (aggregateQ v) (aggregateXA v + aggregateXB v)

def exceptionalData : List (List Nat) := [
  [0, 1, 1, 3, 0, 0, 2, 0, 0],
  [0, 1, 0, 4, 0, 0, 0, 0, 1],
  [1, 1, 0, 1, 0, 0, 3, 0, 0],
  [1, 1, 0, 2, 1, 0, 2, 0, 0],
  [1, 3, 0, 3, 0, 0, 0, 0, 1],
  [2, 3, 0, 0, 0, 0, 3, 0, 0]]

/-- Semantic completeness of the bounded aggregate enumeration: every nonnegative integer
solution of the three exact edge equations occurs in `enumAggregates`. -/
theorem mem_enumAggregates_of_valid
    (aa ab bb aab abb bbb aabb abbb aabbb : Nat)
    (h1 : aa + aab + aabb + aabbb = 5)
    (h2 : bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3)
    (h3 : ab + 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb = 15) :
    [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ enumAggregates := by
  have hb := aggregate_bounds aa ab bb aab abb bbb aabb abbb aabbb h1 h2 h3
  rw [enumAggregates]
  rw [List.mem_flatMap]
  refine ⟨aa, ?_, ?_⟩
  · change aa ∈ List.range 6
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨aab, ?_, ?_⟩
  · change aab ∈ List.range 6
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨aabb, ?_, ?_⟩
  · change aabb ∈ List.range 4
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨bb, ?_, ?_⟩
  · change bb ∈ List.range 4
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨abb, ?_, ?_⟩
  · change abb ∈ List.range 4
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨bbb, ?_, ?_⟩
  · change bbb ∈ List.range 2
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨abbb, ?_, ?_⟩
  · change abbb ∈ List.range 2
    rw [List.mem_range]; omega
  dsimp only
  have hs : aa + aab + aabb ≤ 5 := by omega
  rw [if_pos hs]
  have ht : 2*aab + 2*abb + 4*aabb + 3*abbb + 6*(5 - (aa+aab+aabb)) ≤ 15 := by omega
  rw [if_pos ht]
  have hbbeq : bb + abb + 3*bbb + aabb + 3*abbb + 3*(5 - (aa+aab+aabb)) = 3 := by omega
  rw [if_pos hbbeq]
  have haabbb : aabbb = 5 - (aa + aab + aabb) := by omega
  have hab : ab = 15 - (2*aab + 2*abb + 4*aabb + 3*abbb + 6*(5 - (aa+aab+aabb))) := by omega
  simp [haabbb, hab]

end Aggregate

open Aggregate in
set_option maxRecDepth 100000 in
theorem aggregate_certificate_data :
    enumAggregates = aggregateData ∧
    aggregateData.length = 63 ∧
    aggregateData.all validAggregate = true ∧
    aggregateData.filter permitsArithmetic = exceptionalData ∧
    exceptionalData.length = 6 := by
  decide +kernel


/-- Quantified arithmetic compression: every valid aggregate shape-count vector passing the
combined cost/support arithmetic filter is one of the six explicit exceptional vectors. -/
theorem exceptional_aggregate_complete
    (aa ab bb aab abb bbb aabb abbb aabbb : Nat)
    (h1 : aa + aab + aabb + aabbb = 5)
    (h2 : bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3)
    (h3 : ab + 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb = 15)
    (hperm : Aggregate.permitsArithmetic [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] = true) :
    [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ Aggregate.exceptionalData := by
  have hm : [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ Aggregate.enumAggregates :=
    Aggregate.mem_enumAggregates_of_valid aa ab bb aab abb bbb aabb abbb aabbb h1 h2 h3
  have hmdata : [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ Aggregate.aggregateData := by
    rwa [aggregate_certificate_data.1] at hm
  have hf : [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈
      Aggregate.aggregateData.filter Aggregate.permitsArithmetic := by
    rw [List.mem_filter]
    exact ⟨hmdata, hperm⟩
  rwa [aggregate_certificate_data.2.2.2.1] at hf


/-- Exact arithmetic classification: the six exceptional vectors are precisely the valid
aggregate solutions passing the combined arithmetic filter. -/
theorem exceptional_aggregate_iff
    (aa ab bb aab abb bbb aabb abbb aabbb : Nat) :
    [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ Aggregate.exceptionalData ↔
      (aa + aab + aabb + aabbb = 5 ∧
       bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3 ∧
       ab + 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb = 15) ∧
      Aggregate.permitsArithmetic [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] = true := by
  constructor
  · intro hm
    simp [Aggregate.exceptionalData] at hm
    rcases hm with hvec|hvec|hvec|hvec|hvec|hvec
    all_goals
      obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
      subst aa; subst ab; subst bb; subst aab; subst abb; subst bbb; subst aabb; subst abbb; subst aabbb
      decide +kernel
  · intro h
    exact exceptional_aggregate_complete aa ab bb aab abb bbb aabb abbb aabbb
      h.1.1 h.1.2.1 h.1.2.2 h.2



section PointCliqueExtraction

variable {α : Type*} [DecidableEq α]
variable (B : Fin 8 → Finset α)

/-- Vertices of the dual cover represented by a geometric point: the indices of the core
blocks containing that point. -/
def pointMask (p : α) : Finset (Fin 8) :=
  Finset.univ.filter fun i => p ∈ B i

/-- Points occurring in at least one core block. -/
def corePoints : Finset α :=
  Finset.univ.biUnion fun i => B i

/-- Shared (non-private) core points: points lying in at least two indexed core blocks. -/
def sharedCorePoints : Finset α :=
  (corePoints B).filter fun p => 2 ≤ (pointMask B p).card

/-- The finite family of point-cliques, represented as subsets of the eight core indices. -/
def pointCliqueCover : Finset (Finset (Fin 8)) :=
  (sharedCorePoints B).image (pointMask B)

lemma mem_pointMask {p : α} {i : Fin 8} :
    i ∈ pointMask B p ↔ p ∈ B i := by
  simp [pointMask]

lemma mem_corePoints_of_mem_block {p : α} {i : Fin 8} (hp : p ∈ B i) :
    p ∈ corePoints B := by
  apply Finset.mem_biUnion.mpr
  exact ⟨i, Finset.mem_univ i, hp⟩

lemma adjacent_of_mem_pointMask
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    {p : α} {i j : Fin 8}
    (hi : i ∈ pointMask B p) (hj : j ∈ pointMask B p) (hij : i ≠ j) :
    adjacent i j = true := by
  have hpi : p ∈ B i := by simpa [pointMask] using hi
  have hpj : p ∈ B j := by simpa [pointMask] using hj
  have hpI : p ∈ B i ∩ B j := Finset.mem_inter.mpr ⟨hpi, hpj⟩
  exact (adj_iff i j hij).mp ⟨p,hpI⟩

/-- Every point mask is an order-8 graph clique, provided block adjacency is the specified
intersection relation. -/
theorem isOrder8Clique_pointMask
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (p : α) :
    IsOrder8Clique (pointMask B p) := by
  unfold IsOrder8Clique isOrder8CliqueBool
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro v hv
  by_cases huv : u ∈ pointMask B p ∧ v ∈ pointMask B p ∧ u ≠ v
  · rw [if_pos huv]
    exact adjacent_of_mem_pointMask B adj_iff huv.1 huv.2.1 huv.2.2
  · rw [if_neg huv]

/-- The point-clique cover exactly covers the order-8 graph edges, assuming the indexed core
blocks are linear and their intersection relation is the order-8 adjacency relation. -/
theorem pointCliqueCover_exactCover
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true)) :
    ExactCover graphEdges (pointCliqueCover B) := by
  intro e he
  have himg := Finset.mem_image.mp he
  obtain ⟨pr,hpr,rfl⟩ := himg
  have hprf := Finset.mem_filter.mp hpr
  have hpordered : pr ∈ orderedPairs := hprf.1
  have hadj : adjacent pr.1 pr.2 = true := hprf.2
  have horder : pr.1 < pr.2 := by
    have hp := (Finset.mem_filter.mp hpordered).2
    exact hp
  have hij : pr.1 ≠ pr.2 := ne_of_lt horder
  have hinter : (B pr.1 ∩ B pr.2).Nonempty := (adj_iff pr.1 pr.2 hij).mpr hadj
  obtain ⟨x,hx⟩ := hinter
  have hx1 : x ∈ B pr.1 := (Finset.mem_inter.mp hx).1
  have hx2 : x ∈ B pr.2 := (Finset.mem_inter.mp hx).2
  have hxmask1 : pr.1 ∈ pointMask B x := by
    rw [mem_pointMask]; exact hx1
  have hxmask2 : pr.2 ∈ pointMask B x := by
    rw [mem_pointMask]; exact hx2
  have hmask2 : 2 ≤ (pointMask B x).card := by
    have hlt : 1 < (pointMask B x).card :=
      Finset.one_lt_card.mpr ⟨pr.1,hxmask1,pr.2,hxmask2,hij⟩
    omega
  have hxshared : x ∈ sharedCorePoints B := by
    simp [sharedCorePoints, mem_corePoints_of_mem_block B hx1, hmask2]
  have hCmem : pointMask B x ∈ pointCliqueCover B := by
    exact Finset.mem_image.mpr ⟨x,hxshared,rfl⟩
  refine ⟨pointMask B x,hCmem,?_,?_⟩
  · rw [coversEdge_iff_subset]
    intro y hy
    simp [edgeOfPair] at hy
    rcases hy with rfl|rfl
    · exact hxmask1
    · exact hxmask2
  · intro D hD hDe
    obtain ⟨y,hy,hDy⟩ := Finset.mem_image.mp hD
    have hsub : edgeOfPair pr ⊆ D := (coversEdge_iff_subset D (edgeOfPair pr)).mp hDe
    have hy1 : pr.1 ∈ D := hsub (by simp [edgeOfPair])
    have hy2 : pr.2 ∈ D := hsub (by simp [edgeOfPair])
    rw [← hDy] at hy1 hy2
    have hyB1 : y ∈ B pr.1 := by simpa [pointMask] using hy1
    have hyB2 : y ∈ B pr.2 := by simpa [pointMask] using hy2
    have hyI : y ∈ B pr.1 ∩ B pr.2 := Finset.mem_inter.mpr ⟨hyB1,hyB2⟩
    have hcardle := linear pr.1 pr.2 hij
    have hyeqx : y = x := by
      exact Finset.card_le_one.mp hcardle y hyI x hx
    rw [← hDy, hyeqx]

/-- Every member of the point-clique cover is an order-8 clique. -/
theorem pointCliqueCover_all_clique
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true)) :
    ∀ C ∈ pointCliqueCover B, IsOrder8Clique C := by
  intro C hC
  obtain ⟨p,hp,hpC⟩ := Finset.mem_image.mp hC
  rw [← hpC]
  exact isOrder8Clique_pointMask B adj_iff p

/-- Every point mask is automatically at most five vertices, because it is an order-8 clique
and the order-8 clique number is five. -/
theorem pointMask_card_le_five
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (p : α) :
    (pointMask B p).card ≤ 5 :=
  card_le_five_of_isOrder8Clique (pointMask B p) (isOrder8Clique_pointMask B adj_iff p)

/-- Sizes of point-cliques are in the required `2..5` range. -/
theorem pointCliqueCover_sizes
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true)) :
    ∀ C ∈ pointCliqueCover B, 2 ≤ C.card ∧ C.card ≤ 5 := by
  intro C hC
  obtain ⟨p,hp,hpC⟩ := Finset.mem_image.mp hC
  have hpshared := (Finset.mem_filter.mp hp).2
  rw [← hpC]
  exact ⟨hpshared,pointMask_card_le_five B adj_iff p⟩

/-- Packaged extraction theorem: geometric point-cliques form an exact order-8 clique cover
satisfying all hypotheses of the counting theorem. -/
theorem pointCliqueCover_exact_cover_package
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true)) :
    ExactCover graphEdges (pointCliqueCover B) ∧
    (∀ C ∈ pointCliqueCover B, IsOrder8Clique C) ∧
    (∀ C ∈ pointCliqueCover B, 2 ≤ C.card ∧ C.card ≤ 5) :=
  ⟨pointCliqueCover_exactCover B linear adj_iff,
   pointCliqueCover_all_clique B adj_iff,
   pointCliqueCover_sizes B adj_iff⟩

/-- End-to-end geometric bridge: the extracted point-clique cover satisfies the nine-variable
aggregate equations of the order-8 kernel certificate. -/
theorem pointCliqueCover_shape_count_equations
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true)) :
    countAA (pointCliqueCover B) + countAAB (pointCliqueCover B) +
      countAABB (pointCliqueCover B) + countAABBB (pointCliqueCover B) = 5 ∧
    countBB (pointCliqueCover B) + countABB (pointCliqueCover B) +
      3 * countBBB (pointCliqueCover B) + countAABB (pointCliqueCover B) +
      3 * countABBB (pointCliqueCover B) + 3 * countAABBB (pointCliqueCover B) = 3 ∧
    countAB (pointCliqueCover B) + 2 * countAAB (pointCliqueCover B) +
      2 * countABB (pointCliqueCover B) + 4 * countAABB (pointCliqueCover B) +
      3 * countABBB (pointCliqueCover B) + 6 * countAABBB (pointCliqueCover B) = 15 := by
  exact exactCover_shape_count_equations (pointCliqueCover B)
    (pointCliqueCover_exactCover B linear adj_iff)
    (pointCliqueCover_all_clique B adj_iff)
    (pointCliqueCover_sizes B adj_iff)

/-- End-to-end arithmetic compression of the geometrically extracted cover: if its
cost/support arithmetic passes the combined filter, its nine shape counts are one of the six
exceptional aggregate vectors of the kernel certificate. -/
theorem pointCliqueCover_exceptional_aggregate
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hperm : Aggregate.permitsArithmetic
      [countAA (pointCliqueCover B), countAB (pointCliqueCover B), countBB (pointCliqueCover B),
       countAAB (pointCliqueCover B), countABB (pointCliqueCover B), countBBB (pointCliqueCover B),
       countAABB (pointCliqueCover B), countABBB (pointCliqueCover B), countAABBB (pointCliqueCover B)] = true) :
    [countAA (pointCliqueCover B), countAB (pointCliqueCover B), countBB (pointCliqueCover B),
     countAAB (pointCliqueCover B), countABB (pointCliqueCover B), countBBB (pointCliqueCover B),
     countAABB (pointCliqueCover B), countABBB (pointCliqueCover B), countAABBB (pointCliqueCover B)] ∈
      Aggregate.exceptionalData := by
  have h := pointCliqueCover_shape_count_equations B linear adj_iff
  exact exceptional_aggregate_complete
    (countAA (pointCliqueCover B)) (countAB (pointCliqueCover B)) (countBB (pointCliqueCover B))
    (countAAB (pointCliqueCover B)) (countABB (pointCliqueCover B)) (countBBB (pointCliqueCover B))
    (countAABB (pointCliqueCover B)) (countABBB (pointCliqueCover B)) (countAABBB (pointCliqueCover B))
    h.1 h.2.1 h.2.2 hperm

#print axioms pointCliqueCover_exceptional_aggregate

#print axioms card_le_five_of_isOrder8Clique
#print axioms pointCliqueCover_exactCover
#print axioms pointCliqueCover_exact_cover_package
#print axioms pointCliqueCover_shape_count_equations

end PointCliqueExtraction

#print axioms E19Order8CoverCounting.exactCover_card_eq_sum_edgesOfIn
#print axioms E19Order8CoverCounting.graph_edge_type_cards
#print axioms E19Order8CoverCounting.graphAA_edgesOfIn_eq_powerset
#print axioms E19Order8CoverCounting.clique_contribution_coefficients
#print axioms E19Order8CoverCounting.exactCover_aggregate_fiber_equations
#print axioms E19Order8CoverCounting.exactCover_shape_count_equations

end E19Order8CoverCounting
