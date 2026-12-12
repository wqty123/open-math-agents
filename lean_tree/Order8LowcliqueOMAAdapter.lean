import Order8CriticalCoreExtraction

namespace Order8LowcliqueOMAAdapter

open scoped Classical
open Order8CriticalCoreExtraction
open Order8PositiveLowcliqueCaseSplit

/-- Large blocks of a finite family on `Fin n`. -/
def largeBlocks {n : Nat} (L : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  L.filter fun a => 3 ≤ a.card

/-- Canonical indexing of the large-block subfamily. -/
noncomputable def indexedLargeBlocks {n : Nat} (L : Finset (Finset (Fin n))) :
    Fin (largeBlocks L).card → Finset (Fin n) :=
  fun i => ((largeBlocks L).equivFin.symm i).1

theorem indexedLargeBlocks_mem {n : Nat} (L : Finset (Finset (Fin n)))
    (i : Fin (largeBlocks L).card) : indexedLargeBlocks L i ∈ largeBlocks L := by
  exact ((largeBlocks L).equivFin.symm i).2

theorem indexedLargeBlocks_large {n : Nat} (L : Finset (Finset (Fin n)))
    (i : Fin (largeBlocks L).card) : 3 ≤ (indexedLargeBlocks L i).card := by
  have h := indexedLargeBlocks_mem L i
  exact (Finset.mem_filter.mp h).2

theorem indexedLargeBlocks_injective {n : Nat} (L : Finset (Finset (Fin n))) :
    Function.Injective (indexedLargeBlocks L) := by
  intro i j hij
  apply (largeBlocks L).equivFin.symm.injective
  exact Subtype.ext hij

theorem sum_cost_indexedLargeBlocks {n : Nat} (L : Finset (Finset (Fin n))) :
    (∑ j : Fin (largeBlocks L).card,
      ((indexedLargeBlocks L j).card * ((indexedLargeBlocks L j).card - 1) / 2 - 1)) =
    ∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1) := by
  let cost (a : Finset (Fin n)) := a.card * (a.card - 1) / 2 - 1
  have hsub :
      (∑ x : largeBlocks L, cost x.1) =
      ∑ j : Fin (largeBlocks L).card, cost ((largeBlocks L).equivFin.symm j).1 := by
    exact Fintype.sum_equiv (largeBlocks L).equivFin (fun x => cost x.1)
      (fun j => cost ((largeBlocks L).equivFin.symm j).1) (by intro x; simp)
  calc (∑ j : Fin (largeBlocks L).card,
        ((indexedLargeBlocks L j).card * ((indexedLargeBlocks L j).card - 1) / 2 - 1))
        = ∑ x : largeBlocks L, cost x.1 := hsub.symm
    _ = ∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1) :=
          Finset.sum_coe_sort (largeBlocks L) cost

theorem ambientPoints_indexedLargeBlocks {n : Nat} (L : Finset (Finset (Fin n))) :
    ambientPoints (indexedLargeBlocks L) = (largeBlocks L).biUnion id := by
  ext x
  constructor
  · intro hx
    rw [ambientPoints, Finset.mem_biUnion] at hx
    obtain ⟨i,_,hxi⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨indexedLargeBlocks L i,indexedLargeBlocks_mem L i,hxi⟩
  · intro hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨a,ha,hxa⟩ := hx
    let j := (largeBlocks L).equivFin ⟨a,ha⟩
    have haj : indexedLargeBlocks L j = a := by
      unfold indexedLargeBlocks j
      simp
    rw [ambientPoints, Finset.mem_biUnion]
    exact ⟨j,Finset.mem_univ j,by simpa [haj] using hxa⟩

/-- OMA/finset-family form of the order-eight lowclique critical-core obstruction.  The finite
large-block subfamily is canonically reindexed; linearity is inherited from the original family,
while cost and support may be stated directly over the large-block finset. -/
theorem false_of_largeFamily_order8_indexedCriticalCore
    {n : Nat} (L : Finset (Finset (Fin n)))
    (hexists : ∃ S : Finset (Fin (largeBlocks L).card), S.card = 8 ∧
      E19CriticalSubgraph.IsVertexCritical
        ((indexedIntersectionGraph (indexedLargeBlocks L)).induce (↑S : Set (Fin (largeBlocks L).card))) 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23)
    (hsupport : ((largeBlocks L).biUnion id).card = 12 ∨ ((largeBlocks L).biUnion id).card = 13) :
    False := by
  let A := indexedLargeBlocks L
  have linearIdx : ∀ x y : Fin (largeBlocks L).card, x ≠ y → ((A x) ∩ (A y)).card ≤ 1 := by
    intro x y hxy
    exact hlin (A x) ((Finset.mem_filter.mp (indexedLargeBlocks_mem L x)).1) (A y) ((Finset.mem_filter.mp (indexedLargeBlocks_mem L y)).1)
      (fun hEq => hxy ((indexedLargeBlocks_injective L) hEq))
  have hlargeIdx : ∀ j : Fin (largeBlocks L).card, 3 ≤ (A j).card := by
    intro j
    exact indexedLargeBlocks_large L j
  have hcostIdx :
      (∑ j : Fin (largeBlocks L).card, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23 := by
    rw [sum_cost_indexedLargeBlocks]
    exact hcost
  have hsupportIdx : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13 := by
    rw [ambientPoints_indexedLargeBlocks]
    exact hsupport
  exact no_embedded_geometry_order8_of_exists_vertexCritical_indexed_core
    A hexists linearIdx hlargeIdx hcostIdx hsupportIdx


/-- Intersection graph on a finset of blocks, using the blocks themselves as vertices. -/
def finsetBlockIntersectionGraph {n : Nat} (C : Finset (Finset (Fin n))) :
    SimpleGraph C where
  Adj x y := x ≠ y ∧ (x.1 ∩ y.1).Nonempty
  symm := ⟨fun x y h => by
    refine ⟨h.1.symm,?_⟩
    simpa [Finset.inter_comm] using h.2⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- Canonical equivalence between a finset of subtype vertices and its image after forgetting
the subtype proof. -/
noncomputable def subtypeMapValEquiv {α : Type*} [DecidableEq α] {p : α → Prop} [DecidablePred p]
    (S : Finset {x // p x}) :
    ↥S ≃ ↥(S.map (Function.Embedding.subtype _)) := by
  let f : ↥S → ↥(S.map (Function.Embedding.subtype _)) := fun s =>
    ⟨s.1.1, Finset.mem_map_of_mem _ s.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    have hval0 : (f a).1 = (f b).1 := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext hval0)
  · intro x
    obtain ⟨s,hs,hseq⟩ := Finset.mem_map.mp x.2
    refine ⟨⟨s,hs⟩,?_⟩
    apply Subtype.ext
    exact hseq

theorem subtypeMapValEquiv_symm_val {α : Type*} [DecidableEq α] {p : α → Prop} [DecidablePred p]
    (S : Finset {x // p x}) (x : ↥(S.map (Function.Embedding.subtype _))) :
    (((subtypeMapValEquiv S).symm x).1).1 = x.1 := by
  have h := (subtypeMapValEquiv S).right_inv x
  have hv := congrArg Subtype.val h
  exact hv

/-- Isomorphism between the block graph of an extracted core and the corresponding induced
subgraph of the ambient large-block graph. -/
noncomputable def finsetBlockIsoInducedLargeSubset {n : Nat} (L : Finset (Finset (Fin n)))
    (S : Finset (largeBlocks L)) :
    finsetBlockIntersectionGraph (S.map (Function.Embedding.subtype _)) ≃g
      (finsetBlockIntersectionGraph (largeBlocks L)).induce (↑S : Set (largeBlocks L)) where
  toEquiv := (subtypeMapValEquiv S).symm
  map_rel_iff' := by
    intro x y
    rw [SimpleGraph.induce_adj]
    simp only [finsetBlockIntersectionGraph]
    rw [subtypeMapValEquiv_symm_val S x, subtypeMapValEquiv_symm_val S y]
    constructor
    · intro h
      constructor
      · intro hxy
        exact h.1 (congrArg Subtype.val (congrArg (subtypeMapValEquiv S).symm hxy))
      · exact h.2
    · intro h
      constructor
      · intro hxy
        exact h.1 (by
          apply Subtype.ext
          rw [← subtypeMapValEquiv_symm_val S x, ← subtypeMapValEquiv_symm_val S y]
          exact congrArg Subtype.val hxy)
      · exact h.2

/-- Canonical equivalence of a cardinality-eight core finset with `Fin 8`. -/
noncomputable def coreFinsetEquivFin8 {n : Nat} (C : Finset (Finset (Fin n))) (hcard : C.card = 8) :
    C ≃ Fin 8 :=
  C.equivFin.trans (finCongr hcard)

/-- Embed a cardinality-eight subfamily of the large blocks into the canonical large-block index
type. -/
noncomputable def embedLargeCore {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 8) :
    Fin 8 → Fin (largeBlocks L).card :=
  fun i =>
    let x := (coreFinsetEquivFin8 C hcard).symm i
    (largeBlocks L).equivFin ⟨x.1,hsub x.2⟩

theorem indexedLargeBlocks_embedLargeCore {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 8) (i : Fin 8) :
    indexedLargeBlocks L (embedLargeCore L C hsub hcard i) =
      ((coreFinsetEquivFin8 C hcard).symm i).1 := by
  simp [indexedLargeBlocks, embedLargeCore]

theorem embedLargeCore_injective {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 8) :
    Function.Injective (embedLargeCore L C hsub hcard) := by
  intro i j hij
  apply (coreFinsetEquivFin8 C hcard).symm.injective
  apply Subtype.ext
  have hcongr := congrArg (indexedLargeBlocks L) hij
  rw [indexedLargeBlocks_embedLargeCore,indexedLargeBlocks_embedLargeCore] at hcongr
  exact hcongr

/-- Isomorphism between the `Fin 8` indexed-core graph used by the positive scan and the natural
intersection graph on the core finset itself. -/
noncomputable def coreToFinsetBlockIso {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 8) :
    Order8PositiveCriticalCoreInstantiation.coreIntersectionGraph
      (indexedLargeBlocks L) (embedLargeCore L C hsub hcard) ≃g
      finsetBlockIntersectionGraph C where
  toEquiv := (coreFinsetEquivFin8 C hcard).symm
  map_rel_iff' := by
    intro i j
    simp [finsetBlockIntersectionGraph, Order8PositiveCriticalCoreInstantiation.coreIntersectionGraph,
      indexedLargeBlocks_embedLargeCore]


/-- Strong OMA/finset-family endpoint: the critical core may be given directly as a
cardinality-eight finset of large blocks, with vertex-criticality measured in its own block
intersection graph. No indexed graph-side core input remains. -/
theorem false_of_largeFamily_order8_vertexCriticalBlockCore
    {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 8)
    (hcrit : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23)
    (hsupport : ((largeBlocks L).biUnion id).card = 12 ∨ ((largeBlocks L).biUnion id).card = 13) :
    False := by
  let A := indexedLargeBlocks L
  let embed := embedLargeCore L C hsub hcard
  have hinj : Function.Injective embed := embedLargeCore_injective L C hsub hcard
  have linearCore : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1 := by
    intro i j hij
    exact hlin (A (embed i)) ((Finset.mem_filter.mp (indexedLargeBlocks_mem L (embed i))).1)
      (A (embed j)) ((Finset.mem_filter.mp (indexedLargeBlocks_mem L (embed j))).1)
      (fun hEq => hij (hinj ((indexedLargeBlocks_injective L) hEq)))
  have hlargeIdx : ∀ j : Fin (largeBlocks L).card, 3 ≤ (A j).card := by
    intro j
    exact indexedLargeBlocks_large L j
  have hcostIdx :
      (∑ j : Fin (largeBlocks L).card, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23 := by
    rw [sum_cost_indexedLargeBlocks]
    exact hcost
  have hsupportIdx : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13 := by
    rw [ambientPoints_indexedLargeBlocks]
    exact hsupport
  have hcritCore0 : E19CriticalSubgraph.IsVertexCritical
      (Order8PositiveCriticalCoreInstantiation.coreIntersectionGraph A embed) 5 := by
    exact E19CriticalTransport.isVertexCritical_of_iso_forward
      (coreToFinsetBlockIso L C hsub hcard) hcrit
  have hcritCore : _root_.IsVertexCritical
      (Order8PositiveCriticalCoreInstantiation.coreIntersectionGraph A embed) 5 := by
    exact hcritCore0
  exact Order8PositiveVertexCriticalScanInterface.no_embedded_geometry_order8_of_vertexCritical_complementScanCertificate_positive_lower
    A embed hinj linearCore hcritCore hlargeIdx hcostIdx hsupportIdx

#print axioms false_of_largeFamily_order8_vertexCriticalBlockCore

#print axioms false_of_largeFamily_order8_indexedCriticalCore


/-- Extract a vertex-critical core as an actual finset of large blocks from non-5-colorability of
the ambient large-block intersection graph. -/
theorem exists_vertexCriticalBlockCore_of_largeNoncolorable
    {n : Nat} (L : Finset (Finset (Fin n)))
    (hnot5 : ¬ (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5) :
    ∃ C : Finset (Finset (Fin n)), C ⊆ largeBlocks L ∧
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 := by
  obtain ⟨S,hcritS,_hdeg⟩ :=
    E19CriticalSubgraph.exists_vertex_critical_induced_core
      (finsetBlockIntersectionGraph (largeBlocks L)) 5 hnot5
  let C : Finset (Finset (Fin n)) := S.map (Function.Embedding.subtype _)
  have hsub : C ⊆ largeBlocks L := by
    intro x hx
    obtain ⟨s,hs,hseq⟩ := Finset.mem_map.mp hx
    rw [← hseq]
    exact s.2
  have hcritC : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 := by
    exact E19CriticalTransport.isVertexCritical_of_iso_forward
      (finsetBlockIsoInducedLargeSubset L S) hcritS
  exact ⟨C,hsub,hcritC⟩

/-- Strongest lowclique order-eight endpoint at the OMA finset-family level.  Generic critical-core
extraction is internal; upstream only needs non-5-colorability of the large-block intersection
graph and the order/cost case-analysis fact that every such critical core has order eight. -/
theorem false_of_largeFamily_order8_noncolorable_of_criticalCard8
    {n : Nat} (L : Finset (Finset (Fin n)))
    (hnot5 : ¬ (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5)
    (hcardcrit : ∀ C : Finset (Finset (Fin n)), C ⊆ largeBlocks L →
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 → C.card = 8)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23)
    (hsupport : ((largeBlocks L).biUnion id).card = 12 ∨ ((largeBlocks L).biUnion id).card = 13) :
    False := by
  obtain ⟨C,hsub,hcrit⟩ := exists_vertexCriticalBlockCore_of_largeNoncolorable L hnot5
  exact false_of_largeFamily_order8_vertexCriticalBlockCore
    L C hsub (hcardcrit C hsub hcrit) hcrit hlin hcost hsupport

#print axioms exists_vertexCriticalBlockCore_of_largeNoncolorable
#print axioms false_of_largeFamily_order8_noncolorable_of_criticalCard8


/-- Cost written with `Nat.choose 2` equals the arithmetic cost used by the scan interface. -/
theorem sum_choose_cost_eq_cost {n : Nat} (L : Finset (Finset (Fin n))) :
    (∑ a ∈ largeBlocks L, (a.card.choose 2 - 1)) =
      ∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1) := by
  apply Finset.sum_congr rfl
  intro a ha
  rw [Nat.choose_two_right]

/-- `choose`-cost form of the strongest order-eight lowclique endpoint. -/
theorem false_of_largeFamily_order8_noncolorable_of_criticalCard8_chooseCost
    {n : Nat} (L : Finset (Finset (Fin n)))
    (hnot5 : ¬ (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5)
    (hcardcrit : ∀ C : Finset (Finset (Fin n)), C ⊆ largeBlocks L →
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 → C.card = 8)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ largeBlocks L, (a.card.choose 2 - 1)) ≤ 23)
    (hsupport : ((largeBlocks L).biUnion id).card = 12 ∨ ((largeBlocks L).biUnion id).card = 13) :
    False := by
  have hcost' : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23 := by
    rw [← sum_choose_cost_eq_cost L]
    exact hcost
  exact false_of_largeFamily_order8_noncolorable_of_criticalCard8
    L hnot5 hcardcrit hlin hcost' hsupport

#print axioms false_of_largeFamily_order8_noncolorable_of_criticalCard8_chooseCost

end Order8LowcliqueOMAAdapter
