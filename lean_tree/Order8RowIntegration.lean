import Order8SemanticInstance
import Order8CandidateReindexing
import Order8MaskReflection
import Order8PointCliqueExtraction

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Order8BitDFS

open Order8SemanticReflection
open E19Order8CoverCounting

/-!
# Row integration interfaces

This file connects the independently developed order-8 semantic clique vocabulary of
`Order8PointCliqueExtraction.lean` with the kernel candidate-row vocabulary of the exact-cover
certificate.  The main edge theorem says that a row selected by `rowOfClique` covers exactly
those edge indices whose two endpoint vertices lie in the semantic clique.
-/

/-- The two independently written order-8 clique checks agree on semantic vertex finsets. -/
theorem isCliqueMask_vertexMask_iff_isOrder8Clique (C : Finset (Fin 8)) :
    isCliqueMask (vertexMaskOfFinset C) = true ↔ IsOrder8Clique C := by
  revert C
  decide

/-- Row-edge semantics: the selected kernel row covers an edge index exactly when both
endpoints of that indexed edge belong to the semantic clique. -/
theorem row_edgeSet_semantics (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) (target : Nat) (e : Fin 23) :
    e ∈ (order8Problem target).edgeSet (rowOfClique C hcard2 hcard5 hclique) ↔
      endpointFin1 e ∈ C ∧ endpointFin2 e ∈ C := by
  have hspec := rowOfClique_spec C hcard2 hcard5 hclique
  change e ∈ edgeSetOfMask (candEdges.getD (rowOfClique C hcard2 hcard5 hclique).val 0) ↔ _
  rw [mem_edgeSetOfMask]
  rw [hspec.2.1]
  rw [edgeMaskOf_testBit_vertexMaskOfFinset C hcard2 hcard5 hclique e]
  exact decide_eq_true_iff

/-- Row-edge semantics specialized to a graph-theoretic order-8 clique hypothesis. -/
theorem row_edgeSet_semantics_of_isOrder8Clique (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : IsOrder8Clique C) (target : Nat) (e : Fin 23) :
    e ∈ (order8Problem target).edgeSet
        (rowOfClique C hcard2 hcard5 ((isCliqueMask_vertexMask_iff_isOrder8Clique C).mpr hclique)) ↔
      endpointFin1 e ∈ C ∧ endpointFin2 e ∈ C :=
  row_edgeSet_semantics C hcard2 hcard5
    ((isCliqueMask_vertexMask_iff_isOrder8Clique C).mpr hclique) target e

/-- Certificate order of the nine shape keys. -/
def shapeIndexOfKey (key : Nat × Nat) : Nat :=
  if key = (2,0) then 0 else
  if key = (1,1) then 1 else
  if key = (0,2) then 2 else
  if key = (2,1) then 3 else
  if key = (1,2) then 4 else
  if key = (0,3) then 5 else
  if key = (2,2) then 6 else
  if key = (1,3) then 7 else 8

/-- The executable mask shape index agrees with the semantic `(A-count,B-count)` shape key. -/
theorem shapeIndexOf_vertexMask_eq_shapeIndexOfKey (C : Finset (Fin 8)) :
    shapeIndexOf (vertexMaskOfFinset C) = shapeIndexOfKey (shapeKey C) := by
  revert C
  decide

/-- The packed shape row assigned to a semantic clique is the unit vector at its semantic
shape-key index. -/
theorem row_shape_eq_unit_of_shapeKey (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) :
    candShapeAdd.getD (rowOfClique C hcard2 hcard5 hclique).val 0 =
      1 <<< (4 * shapeIndexOfKey (shapeKey C)) := by
  have hspec := rowOfClique_spec C hcard2 hcard5 hclique
  rw [hspec.2.2.2]
  unfold shapeAddOf
  rw [shapeIndexOf_vertexMask_eq_shapeIndexOfKey C]

/-- The geometric two-vertex edge represented by an edge index. -/
def edgeFinsetOf (e : Fin 23) : Edge8 :=
  {endpointFin1 e, endpointFin2 e}

/-- Every edge index denotes an edge of the semantic order-8 graph. -/
theorem edgeFinsetOf_mem_graphEdges (e : Fin 23) :
    edgeFinsetOf e ∈ graphEdges := by
  unfold graphEdges
  apply Finset.mem_image.mpr
  refine ⟨(endpointFin1 e, endpointFin2 e),?_,?_⟩
  · rw [Finset.mem_filter]
    constructor
    · unfold orderedPairs
      rw [Finset.mem_filter]
      constructor
      · simp
      · change (endpointFin1 e).val < (endpointFin2 e).val
        exact endpoint_lt e
    · change Nat.testBit (adjMasks.getD (endpointOf e).1 0) (endpointOf e).2 = true
      exact endpoint_adjacent_mask e
  · rfl

/-- Conversely, every ordered adjacent pair is represented by one of the 23 edge indices. -/
theorem exists_edge_index_of_ordered_adjacent {u v : Fin 8}
    (hlt : u < v) (hadj : adjacent u v = true) :
    ∃ e : Fin 23, endpointFin1 e = u ∧ endpointFin2 e = v := by
  fin_cases u <;> fin_cases v <;> first
    | contradiction
    | decide

/-- The 23 edge indices exactly represent the semantic graph edges. -/
theorem edgeFinsetOf_surjective_on_graphEdges {x : Edge8} (hx : x ∈ graphEdges) :
    ∃ e : Fin 23, edgeFinsetOf e = x := by
  unfold graphEdges at hx
  rcases Finset.mem_image.mp hx with ⟨p,hp,rfl⟩
  have hpord : p ∈ orderedPairs := (Finset.mem_filter.mp hp).1
  have hlt : p.1 < p.2 := by
    unfold orderedPairs at hpord
    exact (Finset.mem_filter.mp hpord).2
  have hadj : adjacent p.1 p.2 = true := (Finset.mem_filter.mp hp).2
  obtain ⟨e,he1,he2⟩ := exists_edge_index_of_ordered_adjacent hlt hadj
  refine ⟨e,?_⟩
  unfold edgeFinsetOf edgeOfPair
  rw [he1, he2]

/-- Totalized row lookup.  Invalid inputs receive a dummy row; valid order-8 cliques use the
canonical reflected row.  Totality makes it easy to image a geometric cover into `Fin 79`. -/
noncomputable def rowOfCliqueTotal (C : Finset (Fin 8)) : Fin 79 := by
  classical
  exact if h : 2 ≤ C.card ∧ C.card ≤ 5 ∧ isCliqueMask (vertexMaskOfFinset C) = true then
    rowOfClique C h.1 h.2.1 h.2.2
  else ⟨0,by decide⟩

theorem rowOfCliqueTotal_eq_rowOfClique (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) :
    rowOfCliqueTotal C = rowOfClique C hcard2 hcard5 hclique := by
  unfold rowOfCliqueTotal
  rw [dif_pos ⟨hcard2,hcard5,hclique⟩]

theorem rowOfCliqueTotal_edgeSet_semantics (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) (target : Nat) (e : Fin 23) :
    e ∈ (order8Problem target).edgeSet (rowOfCliqueTotal C) ↔
      endpointFin1 e ∈ C ∧ endpointFin2 e ∈ C := by
  rw [rowOfCliqueTotal_eq_rowOfClique C hcard2 hcard5 hclique]
  exact row_edgeSet_semantics C hcard2 hcard5 hclique target e

/-- The row-indexed image of a geometric point-clique cover. -/
noncomputable def rowIndexedFamily (F : Finset (Finset (Fin 8))) : Finset (Fin 79) :=
  F.image rowOfCliqueTotal

/-- Edge-index exactness of the row-indexed image of a geometric exact cover.  This is the
first main conversion theorem from geometric point-clique covers to kernel exact-cover rows. -/
theorem rowIndexed_exact_cover_edges
    (F : Finset (Finset (Fin 8))) (target : Nat)
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∀ e : Fin 23,
      ∃ r : Fin 79, r ∈ rowIndexedFamily F ∧
        e ∈ (order8Problem target).edgeSet r ∧
        ∀ r2 : Fin 79, r2 ∈ rowIndexedFamily F →
          e ∈ (order8Problem target).edgeSet r2 → r2 = r := by
  intro e
  have heg : edgeFinsetOf e ∈ graphEdges := edgeFinsetOf_mem_graphEdges e
  obtain ⟨C,hCF,hCe,huniq⟩ := hcover (edgeFinsetOf e) heg
  have hsizeC := hsize C hCF
  have hclCbool : isCliqueMask (vertexMaskOfFinset C) = true :=
    (isCliqueMask_vertexMask_iff_isOrder8Clique C).mpr (hclique C hCF)
  refine ⟨rowOfCliqueTotal C,?_,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨C,hCF,rfl⟩
  · have hsem := rowOfCliqueTotal_edgeSet_semantics C hsizeC.1 hsizeC.2 hclCbool target e
    apply hsem.mpr
    have hsub : edgeFinsetOf e ⊆ C := (coversEdge_iff_subset C (edgeFinsetOf e)).mp hCe
    constructor
    · exact hsub (by simp [edgeFinsetOf])
    · exact hsub (by simp [edgeFinsetOf])
  · intro r2 hr2 he2
    rcases Finset.mem_image.mp hr2 with ⟨D,hDF,rfl⟩
    have hsizeD := hsize D hDF
    have hclDbool : isCliqueMask (vertexMaskOfFinset D) = true :=
      (isCliqueMask_vertexMask_iff_isOrder8Clique D).mpr (hclique D hDF)
    have hsemD := rowOfCliqueTotal_edgeSet_semantics D hsizeD.1 hsizeD.2 hclDbool target e
    have hDends : endpointFin1 e ∈ D ∧ endpointFin2 e ∈ D := hsemD.mp he2
    have hDe : coversEdge D (edgeFinsetOf e) := by
      rw [coversEdge_iff_subset]
      intro x hx
      simp [edgeFinsetOf] at hx
      rcases hx with rfl | rfl
      · exact hDends.1
      · exact hDends.2
    have hDC : D = C := huniq D hDF hDe
    rw [hDC]

/-- Edge coverage of the row-indexed exact-cover completion: the union of row edge sets is
the full 23-edge universe. -/
theorem rowIndexed_biUnion_edgeSet_eq_univ
    (F : Finset (Finset (Fin 8))) (target : Nat)
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    (rowIndexedFamily F).biUnion (order8Problem target).edgeSet = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro e
  obtain ⟨r,hrmem,hre,-⟩ := rowIndexed_exact_cover_edges F target hcover hclique hsize e
  exact Finset.mem_biUnion.mpr ⟨r,hrmem,hre⟩

/-- Edge disjointness of distinct rows in the row-indexed exact-cover completion. -/
theorem rowIndexed_pairwise_disjoint_edgeSet
    (F : Finset (Finset (Fin 8))) (target : Nat)
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∀ r ∈ rowIndexedFamily F, ∀ r2 ∈ rowIndexedFamily F, r ≠ r2 →
      Disjoint ((order8Problem target).edgeSet r) ((order8Problem target).edgeSet r2) := by
  intro r hr r2 hr2 hrr
  apply Finset.disjoint_left.mpr
  intro e he he2
  obtain ⟨r0,hr0mem,hr0e,huniq0⟩ := rowIndexed_exact_cover_edges F target hcover hclique hsize e
  have hr_eq : r = r0 := huniq0 r hr he
  have hr2_eq : r2 = r0 := huniq0 r2 hr2 he2
  exact hrr (hr_eq.trans hr2_eq.symm)

#print axioms isCliqueMask_vertexMask_iff_isOrder8Clique
#print axioms row_edgeSet_semantics
#print axioms row_edgeSet_semantics_of_isOrder8Clique
#print axioms shapeIndexOf_vertexMask_eq_shapeIndexOfKey
#print axioms row_shape_eq_unit_of_shapeKey
#print axioms edgeFinsetOf_mem_graphEdges
#print axioms exists_edge_index_of_ordered_adjacent
#print axioms edgeFinsetOf_surjective_on_graphEdges
#print axioms rowIndexed_exact_cover_edges
#print axioms rowIndexed_biUnion_edgeSet_eq_univ
#print axioms rowIndexed_pairwise_disjoint_edgeSet

end Order8BitDFS
