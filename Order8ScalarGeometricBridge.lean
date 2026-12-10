import Order8ScalarSemanticInstance
import Order8PointCliqueExtraction
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Geometric bridge for scalar order-8 exact-cover certificates

This file transports an extracted point-clique cover of the order-8 critical graph into the
finite candidate-indexed exact-cover problem used by the scalar kernel trees.  Small finite
facts about the 256 vertex subsets and 23 edge indices are kernel-checked; the logical exact
cover transport is explicit.
-/

namespace Order8ScalarGeometricBridge

open Finset
open E19Order8CoverCounting
open Order8BitDFS
open Order8SemanticReflection
open ExactCoverTreeReflection

/-- Total constructor for a vertex of `Fin 8` from an endpoint-table entry. -/
def fin8OfNat (n : Nat) : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩

/-- The graph edge represented by a certificate edge index. -/
def edge8OfFin23 (e : Fin 23) : Edge8 :=
  let p := edgeEndpoints.getD e.val (0,0)
  {fin8OfNat p.1, fin8OfNat p.2}

/-- Bit mask of a subset of the eight core indices. -/
def maskOfFinset8 (C : Finset (Fin 8)) : Nat :=
  C.sum fun v => 2^v.val

/-- Computable inverse lookup in the 79-candidate clique table. -/
def candidateOfMask (vm : Nat) : Fin 79 :=
  let i := candVertices.findIdx fun x => x == vm
  if h : i < 79 then ⟨i,h⟩ else ⟨0,by decide⟩

/-- Candidate representing a point clique. -/
def candidateOfClique (C : Finset (Fin 8)) : Fin 79 :=
  candidateOfMask (maskOfFinset8 C)

/-- Scalar weight assigned to a shape key in certificate order. -/
def scalarWeightOfShapeKey (key : Nat × Nat) : Nat :=
  if key = (2,0) then 8128306 else
  if key = (1,1) then 17 else
  if key = (0,2) then 148 else
  if key = (2,1) then 3890452 else
  if key = (1,2) then 7586 else
  if key = (0,3) then 120227 else
  if key = (2,2) then 589 else
  if key = (1,3) then 2 else 9

set_option maxRecDepth 1000000 in
theorem graphEdges_eq_image_edge8OfFin23 :
    graphEdges = Finset.univ.image edge8OfFin23 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem edge8OfFin23_injective :
    Function.Injective edge8OfFin23 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem maskOfFinset8_injective :
    Function.Injective maskOfFinset8 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem candidateOfClique_vertices (C : Finset (Fin 8))
    (hclique : IsOrder8Clique C) (hsize : 2 ≤ C.card ∧ C.card ≤ 5) :
    candVertices.getD (candidateOfClique C).val 0 = maskOfFinset8 C := by
  revert C
  decide +kernel

set_option maxRecDepth 1000000 in
theorem candidate_edge_mem_iff (C : Finset (Fin 8)) (e : Fin 23)
    (hclique : IsOrder8Clique C) (hsize : 2 ≤ C.card ∧ C.card ≤ 5) :
    e ∈ edgeSetOfMask (candEdges.getD (candidateOfClique C).val 0) ↔
      edge8OfFin23 e ⊆ C := by
  revert C e
  decide +kernel

set_option maxRecDepth 1000000 in
theorem candidateOfClique_scalarShape (C : Finset (Fin 8))
    (hclique : IsOrder8Clique C) (hsize : 2 ≤ C.card ∧ C.card ≤ 5) :
    ScalarTreeScan.candScalarShape.getD (candidateOfClique C).val 0 =
      scalarWeightOfShapeKey (shapeKey C) := by
  revert C
  decide +kernel

theorem candidateOfClique_injective_on_valid {C D : Finset (Fin 8)}
    (hCclique : IsOrder8Clique C) (hCsize : 2 ≤ C.card ∧ C.card ≤ 5)
    (hDclique : IsOrder8Clique D) (hDsize : 2 ≤ D.card ∧ D.card ≤ 5)
    (h : candidateOfClique C = candidateOfClique D) : C = D := by
  have hCv := candidateOfClique_vertices C hCclique hCsize
  have hDv := candidateOfClique_vertices D hDclique hDsize
  have hmask : maskOfFinset8 C = maskOfFinset8 D := by
    rw [← hCv, ← hDv, h]
  exact maskOfFinset8_injective hmask


/-- Candidate-indexed image of a point-clique cover. -/
def candidateCover (F : Finset (Finset (Fin 8))) : Finset (Fin 79) :=
  F.image candidateOfClique

theorem candidate_edge8_mem_graphEdges (e : Fin 23) :
    edge8OfFin23 e ∈ graphEdges := by
  rw [graphEdges_eq_image_edge8OfFin23]
  exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩

/-- Exact covers map to pairwise edge-disjoint candidate cliques. -/
theorem candidateCover_pairwise_disjoint
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∀ c ∈ candidateCover F, ∀ d ∈ candidateCover F, c ≠ d →
      Disjoint (edgeSetOfMask (candEdges.getD c.val 0))
        (edgeSetOfMask (candEdges.getD d.val 0)) := by
  intro c hcT d hdT hne
  obtain ⟨C,hCF,rfl⟩ := Finset.mem_image.mp hcT
  obtain ⟨D,hDF,rfl⟩ := Finset.mem_image.mp hdT
  apply Finset.disjoint_left.mpr
  intro e hec hed
  have hCvalid := hclique C hCF
  have hCsz := hsize C hCF
  have hDvalid := hclique D hDF
  have hDsz := hsize D hDF
  have hsubC : edge8OfFin23 e ⊆ C :=
    (candidate_edge_mem_iff C e hCvalid hCsz).mp hec
  have hsubD : edge8OfFin23 e ⊆ D :=
    (candidate_edge_mem_iff D e hDvalid hDsz).mp hed
  have heG : edge8OfFin23 e ∈ graphEdges := candidate_edge8_mem_graphEdges e
  obtain ⟨C0,hC0F,hC0cov,huniq⟩ := hcover (edge8OfFin23 e) heG
  have hCcov : coversEdge C (edge8OfFin23 e) :=
    (coversEdge_iff_subset C (edge8OfFin23 e)).mpr hsubC
  have hDcov : coversEdge D (edge8OfFin23 e) :=
    (coversEdge_iff_subset D (edge8OfFin23 e)).mpr hsubD
  have hCC0 : C = C0 := huniq C hCF hCcov
  have hDC0 : D = C0 := huniq D hDF hDcov
  have hCD : C = D := hCC0.trans hDC0.symm
  exact hne (congrArg candidateOfClique hCD)

/-- Exact covers map to complete candidate covers of all 23 certificate edges. -/
theorem candidateCover_biUnion_eq_univ
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    (candidateCover F).biUnion (fun c => edgeSetOfMask (candEdges.getD c.val 0)) =
      Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro e
  have heG : edge8OfFin23 e ∈ graphEdges := candidate_edge8_mem_graphEdges e
  obtain ⟨C,hCF,hCcov,-⟩ := hcover (edge8OfFin23 e) heG
  have hsub : edge8OfFin23 e ⊆ C :=
    (coversEdge_iff_subset C (edge8OfFin23 e)).mp hCcov
  let c := candidateOfClique C
  have hcT : c ∈ candidateCover F := Finset.mem_image.mpr ⟨C,hCF,rfl⟩
  have hec : e ∈ edgeSetOfMask (candEdges.getD c.val 0) :=
    (candidate_edge_mem_iff C e (hclique C hCF) (hsize C hCF)).mpr hsub
  exact Finset.mem_biUnion.mpr ⟨c,hcT,hec⟩


/-- Scalar weights summed over a valid point-clique cover, written as the weighted count
vector in certificate order. -/
theorem sum_shapeWeights_eq_weighted_counts
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    (∑ C ∈ F, scalarWeightOfShapeKey (shapeKey C)) =
      8128306 * countAA F + 17 * countAB F + 148 * countBB F +
        3890452 * countAAB F + 7586 * countABB F + 120227 * countBBB F +
        589 * countAABB F + 2 * countABBB F + 9 * countAABBB F := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := F) (t := shapeKeys) (g := shapeKey)
    (fun C hC => shapeKey_mem_shapeKeys_of_clique C (hclique C hC) (hsize C hC))
    (fun C => scalarWeightOfShapeKey (shapeKey C))
  rw [← hfib]
  have hfiberform :
      (∑ key ∈ shapeKeys,
          ∑ C ∈ shapeFiber F key, scalarWeightOfShapeKey (shapeKey C)) =
        ∑ key ∈ shapeKeys, scalarWeightOfShapeKey key * (shapeFiber F key).card := by
    apply Finset.sum_congr rfl
    intro key hk
    symm
    unfold shapeFiber
    rw [Finset.sum_const_nat]
    · rw [Nat.mul_comm]
    · intro C hC
      have hkey : shapeKey C = key := (Finset.mem_filter.mp hC).2
      rw [hkey]
  change (∑ key ∈ shapeKeys,
      ∑ C ∈ shapeFiber F key, scalarWeightOfShapeKey (shapeKey C)) = _
  rw [hfiberform]
  norm_num [shapeKeys, shapeFiber, countAA, countAB, countBB, countAAB, countABB,
    countBBB, countAABB, countABBB, countAABBB, scalarWeightOfShapeKey]
  omega

/-- Shape sum over the candidate-indexed image equals the shape-weight sum over the original
point-clique cover. -/
theorem sum_candidateCover_scalarShape_eq_shapeWeights
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    (∑ c ∈ candidateCover F, ScalarTreeScan.candScalarShape.getD c.val 0) =
      ∑ C ∈ F, scalarWeightOfShapeKey (shapeKey C) := by
  unfold candidateCover
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro C hC
    exact candidateOfClique_scalarShape C (hclique C hC) (hsize C hC)
  · intro C hC D hD h
    exact candidateOfClique_injective_on_valid
      (hclique C hC) (hsize C hC) (hclique D hD) (hsize D hD) h


/-- Scalar target determined by the shape-count vector of a point-clique cover. -/
def scalarTargetOfCover (F : Finset (Finset (Fin 8))) : Nat :=
  8128306 * countAA F + 17 * countAB F + 148 * countBB F +
    3890452 * countAAB F + 7586 * countABB F + 120227 * countBBB F +
    589 * countAABB F + 2 * countABBB F + 9 * countAABBB F

/-- Transported candidate-indexed completion of the scalar exact-cover problem. -/
theorem completion_candidateCover_empty
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    Completion (scalarOrder8Problem (scalarTargetOfCover F))
      (⟨∅,0,0⟩ : State (Fin 23)) (candidateCover F) := by
  constructor
  · intro c hc
    simp [scalarOrder8Problem]
  constructor
  · exact candidateCover_pairwise_disjoint F hcover hclique hsize
  constructor
  · change ∅ ∪ (candidateCover F).biUnion
        (fun c => edgeSetOfMask (candEdges.getD c.val 0)) = Finset.univ
    rw [Finset.empty_union]
    exact candidateCover_biUnion_eq_univ F hcover hclique hsize
  · change 0 + (∑ c ∈ candidateCover F,
        ScalarTreeScan.candScalarShape.getD c.val 0) = scalarTargetOfCover F
    rw [zero_add, sum_candidateCover_scalarShape_eq_shapeWeights F hclique hsize,
      sum_shapeWeights_eq_weighted_counts F hclique hsize]
    rfl




/-- If the nine counts form one of the six exceptional aggregate rows, the scalar target is
the corresponding kernel-certificate target. -/
theorem scalarTargetOfCover_eq_exceptional_target
    (F : Finset (Finset (Fin 8)))
    (hm : [countAA F, countAB F, countBB F,
      countAAB F, countABB F, countBBB F,
      countAABB F, countABBB F, countAABBB F] ∈ E19Order8CoverCounting.Aggregate.exceptionalData) :
    scalarTargetOfCover F = ScalarTreeScan.scalarTarget0 ∨
    scalarTargetOfCover F = ScalarTreeScan.scalarTarget1 ∨
    scalarTargetOfCover F = ScalarTreeScan.scalarTarget2 ∨
    scalarTargetOfCover F = ScalarTreeScan.scalarTarget3 ∨
    scalarTargetOfCover F = ScalarTreeScan.scalarTarget4 ∨
    scalarTargetOfCover F = ScalarTreeScan.scalarTarget5 := by
  simp [E19Order8CoverCounting.Aggregate.exceptionalData] at hm
  rcases hm with hvec|hvec|hvec|hvec|hvec|hvec
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    left
    rw [scalarTargetOfCover, ScalarTreeScan.scalarTarget0,
      haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    right; left
    rw [scalarTargetOfCover, ScalarTreeScan.scalarTarget1,
      haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    right; right; left
    rw [scalarTargetOfCover, ScalarTreeScan.scalarTarget2,
      haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    right; right; right; left
    rw [scalarTargetOfCover, ScalarTreeScan.scalarTarget3,
      haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    right; right; right; right; left
    rw [scalarTargetOfCover, ScalarTreeScan.scalarTarget4,
      haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    right; right; right; right; right
    rw [scalarTargetOfCover, ScalarTreeScan.scalarTarget5,
      haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]

#print axioms scalarTargetOfCover_eq_exceptional_target

#print axioms completion_candidateCover_empty

#print axioms sum_shapeWeights_eq_weighted_counts
#print axioms sum_candidateCover_scalarShape_eq_shapeWeights

#print axioms candidateCover_pairwise_disjoint
#print axioms candidateCover_biUnion_eq_univ

#print axioms graphEdges_eq_image_edge8OfFin23
#print axioms candidate_edge_mem_iff
#print axioms candidateOfClique_scalarShape
#print axioms candidateOfClique_injective_on_valid

end Order8ScalarGeometricBridge
