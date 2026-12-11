import HighPairFournierConcrete

/-!
# Maximal-matchings in the degree-eight pair core

This file constructs a maximal matching inside the pair edges whose endpoints both have
original pair-degree eight.  Deleting such a matching is the feedback step used in the
Fournier overlap argument for leafless pure-triple cores.
-/

namespace HighPairMaximalMatching

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open LowcliqueHighPairLocalCases
open HighPairEdgeColorReduction

/-- Vertices of pair-degree eight. -/
noncomputable def highPairVertices (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter fun v => pairDeg L v = 8

/-- Pair edges induced by the degree-eight vertices. -/
noncomputable def highPairEdges (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  (pairBlocks L).filter fun e => e ⊆ highPairVertices L

/-- A family of pair edges with pairwise disjoint members. -/
def IsPairEdgeMatching (M : Finset (Finset (Fin 13))) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ (e ∩ f).Nonempty

/-- All matchings contained in the degree-eight induced pair graph. -/
noncomputable def highPairMatchingCandidates (L : Finset (Finset (Fin 13))) :
    Finset (Finset (Finset (Fin 13))) :=
  (highPairEdges L).powerset.filter fun M => IsPairEdgeMatching M

/-- Finite maximal-matching existence, in the exact form needed for the feedback deletion:
every unused high pair edge meets some edge of the chosen matching. -/
theorem exists_maximal_highPairMatching (L : Finset (Finset (Fin 13))) :
    ∃ M : Finset (Finset (Fin 13)),
      M ⊆ highPairEdges L ∧
      IsPairEdgeMatching M ∧
      ∀ e ∈ highPairEdges L, e ∉ M →
        ∃ f ∈ M, e ≠ f ∧ (e ∩ f).Nonempty := by
  classical
  let C := highPairMatchingCandidates L
  have hC : C.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [C, highPairMatchingCandidates, IsPairEdgeMatching]
  obtain ⟨M, hMC, hmax⟩ := Finset.exists_max_image C Finset.card hC
  have hMsub : M ⊆ highPairEdges L := by
    have hp : M ∈ (highPairEdges L).powerset :=
      (Finset.mem_filter.mp hMC).1
    exact Finset.mem_powerset.mp hp
  have hMmatch : IsPairEdgeMatching M :=
    (Finset.mem_filter.mp hMC).2
  refine ⟨M, hMsub, hMmatch, ?_⟩
  intro e he heM
  by_contra hnone
  have hdisjoint : ∀ f ∈ M, e ≠ f → ¬ (e ∩ f).Nonempty := by
    intro f hf hne hinter
    exact hnone ⟨f, hf, hne, hinter⟩
  have hinsert_sub : insert e M ⊆ highPairEdges L := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxM
    · exact he
    · exact hMsub hxM
  have hinsert_match : IsPairEdgeMatching (insert e M) := by
    intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with hae | haM
    · subst a
      rcases Finset.mem_insert.mp hb with hbe | hbM
      · subst b
        exact False.elim (hne rfl)
      · exact hdisjoint b hbM hne
    · rcases Finset.mem_insert.mp hb with hbe | hbM
      · subst b
        intro hinter
        have hinter' : (e ∩ a).Nonempty := by
          simpa [Finset.inter_comm] using hinter
        exact hdisjoint a haM hne.symm hinter'
      · exact hMmatch a haM b hbM hne
  have hinsertC : insert e M ∈ C := by
    simp [C, highPairMatchingCandidates, hinsert_sub, hinsert_match]
  have hle := hmax (insert e M) hinsertC
  have hcard : (insert e M).card = M.card + 1 := Finset.card_insert_of_notMem heM
  omega

/-- Low-color assignment using a matching in the degree-eight induced pair graph.  The
availability hypothesis is the abstract form of the fact that two r2 endpoints forbid at most
four of the five low colors. -/
noncomputable def lowOfHighPairMatching
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (M : Finset (Finset (Fin 13)))
    (hMsub : M ⊆ highPairEdges L)
    (havail : ∀ E : pairBlocks L, E.1 ⊆ highPairVertices L →
      ∃ c : Fin 5, ∀ B : largeBlocks L, (E.1 ∩ B.1).Nonempty → c5 B ≠ c) :
    pairBlocks L → Option (Fin 5) :=
  fun E =>
    if hE : E.1 ∈ M then
      have hhigh : E.1 ∈ highPairEdges L := hMsub hE
      have hsub : E.1 ⊆ highPairVertices L := (Finset.mem_filter.mp hhigh).2
      some (Classical.choose (havail E hsub))
    else none

lemma isSome_lowOfHighPairMatching_iff_mem
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (M : Finset (Finset (Fin 13)))
    (hMsub : M ⊆ highPairEdges L)
    (havail : ∀ E : pairBlocks L, E.1 ⊆ highPairVertices L →
      ∃ c : Fin 5, ∀ B : largeBlocks L, (E.1 ∩ B.1).Nonempty → c5 B ≠ c)
    (E : pairBlocks L) :
    (lowOfHighPairMatching L c5 M hMsub havail E).isSome ↔ E.1 ∈ M := by
  classical
  unfold lowOfHighPairMatching
  by_cases hE : E.1 ∈ M <;> simp [hE]

lemma mem_of_lowOfHighPairMatching_some
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (M : Finset (Finset (Fin 13)))
    (hMsub : M ⊆ highPairEdges L)
    (havail : ∀ E : pairBlocks L, E.1 ⊆ highPairVertices L →
      ∃ c : Fin 5, ∀ B : largeBlocks L, (E.1 ∩ B.1).Nonempty → c5 B ≠ c)
    (E : pairBlocks L) (c : Fin 5)
    (hc : lowOfHighPairMatching L c5 M hMsub havail E = some c) :
    E.1 ∈ M := by
  classical
  have hs := (isSome_lowOfHighPairMatching_iff_mem L c5 M hMsub havail E).mp (by
    rw [hc]; rfl)
  exact hs

/-- The matching assignment is a valid low-matching certificate. -/
theorem lowMatchingCertificate_lowOfHighPairMatching
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (M : Finset (Finset (Fin 13)))
    (hMsub : M ⊆ highPairEdges L)
    (hMmatch : IsPairEdgeMatching M)
    (havail : ∀ E : pairBlocks L, E.1 ⊆ highPairVertices L →
      ∃ c : Fin 5, ∀ B : largeBlocks L, (E.1 ∩ B.1).Nonempty → c5 B ≠ c) :
    HighPairFournierReduction.LowMatchingCertificate L c5
      (lowOfHighPairMatching L c5 M hMsub havail) := by
  classical
  constructor
  · intro E c hc B hinter
    have hE : E.1 ∈ M :=
      mem_of_lowOfHighPairMatching_some L c5 M hMsub havail E c hc
    have hhigh : E.1 ∈ highPairEdges L := hMsub hE
    have hsub : E.1 ⊆ highPairVertices L := (Finset.mem_filter.mp hhigh).2
    unfold lowOfHighPairMatching at hc
    rw [dif_pos hE] at hc
    have hc' : c = Classical.choose (havail E hsub) := (Option.some.inj hc).symm
    subst c
    exact (Classical.choose_spec (havail E hsub)) B hinter
  · intro E F hne hinter c hcE hcF
    have hE : E.1 ∈ M :=
      mem_of_lowOfHighPairMatching_some L c5 M hMsub havail E c hcE
    have hF : F.1 ∈ M :=
      mem_of_lowOfHighPairMatching_some L c5 M hMsub havail F c hcF
    have hne' : E.1 ≠ F.1 := by
      intro h
      exact hne (Subtype.ext h)
    exact hMmatch E.1 hE F.1 hF hne' hinter

theorem residualPairEdges_lowOfHighPairMatching
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (M : Finset (Finset (Fin 13)))
    (hMsub : M ⊆ highPairEdges L)
    (havail : ∀ E : pairBlocks L, E.1 ⊆ highPairVertices L →
      ∃ c : Fin 5, ∀ B : largeBlocks L, (E.1 ∩ B.1).Nonempty → c5 B ≠ c) :
    HighPairFournierReduction.residualPairEdges L
      (lowOfHighPairMatching L c5 M hMsub havail) =
      (pairBlocks L).filter fun e => e ∉ M := by
  classical
  ext e
  constructor
  · intro he
    have hp : e ∈ pairBlocks L :=
      (Finset.mem_filter.mp he).1
    have hnone : (lowOfHighPairMatching L c5 M hMsub havail ⟨e,hp⟩).isNone := by
      have := (Finset.mem_filter.mp he).2
      simpa [hp] using this
    have hnot : e ∉ M := by
      intro hm
      have hs := (isSome_lowOfHighPairMatching_iff_mem L c5 M hMsub havail ⟨e,hp⟩).mpr hm
      cases hopt : lowOfHighPairMatching L c5 M hMsub havail ⟨e,hp⟩ with
      | none =>
          rw [hopt] at hs
          contradiction
      | some x =>
          rw [hopt] at hnone
          contradiction
    exact Finset.mem_filter.mpr ⟨hp,hnot⟩
  · intro he
    rcases Finset.mem_filter.mp he with ⟨hp,hnot⟩
    refine Finset.mem_filter.mpr ⟨hp,?_⟩
    have hnlow : (lowOfHighPairMatching L c5 M hMsub havail ⟨e,hp⟩).isNone := by
      have hs := (isSome_lowOfHighPairMatching_iff_mem L c5 M hMsub havail ⟨e,hp⟩)
      by_cases hm : e ∈ M
      · exact False.elim (hnot hm)
      · simp [lowOfHighPairMatching, hm]
    simpa [hp] using hnlow

/-- Incident pair blocks as a finset. -/
def incidentPairBlocks (L : Finset (Finset (Fin 13))) (v : Fin 13) :
    Finset (Finset (Fin 13)) :=
  (pairBlocks L).filter fun e => v ∈ e

lemma card_incidentPairBlocks_eq_pairDeg
    (L : Finset (Finset (Fin 13))) (v : Fin 13) :
    (incidentPairBlocks L v).card = pairDeg L v := by
  classical
  unfold incidentPairBlocks pairDeg pairBlocks
  rw [← Finset.filter_filter]

lemma card_filter_notMem_matching_incident_add_one
    (L : Finset (Finset (Fin 13))) (v : Fin 13)
    (M : Finset (Finset (Fin 13)))
    (hMmatch : IsPairEdgeMatching M)
    {e0 : Finset (Fin 13)}
    (he0M : e0 ∈ M) (he0pair : e0 ∈ pairBlocks L) (hv0 : v ∈ e0) :
    (((pairBlocks L).filter fun e => e ∉ M).filter fun e => v ∈ e).card + 1 =
      (incidentPairBlocks L v).card := by
  classical
  have hunique : ∀ f ∈ M, v ∈ f → f = e0 := by
    intro f hfM hvf
    by_cases hfe : f = e0
    · exact hfe
    · have hinter : (f ∩ e0).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvf,hv0⟩⟩
      exact False.elim (hMmatch f hfM e0 he0M hfe hinter)
  have heq : ((pairBlocks L).filter fun e => e ∉ M).filter (fun e => v ∈ e) =
      (incidentPairBlocks L v).erase e0 := by
    ext x
    constructor
    · intro hx
      have hxpair : x ∈ pairBlocks L := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hxnotM : x ∉ M := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hxv : v ∈ x := (Finset.mem_filter.mp hx).2
      have hxmem : x ∈ incidentPairBlocks L v :=
        Finset.mem_filter.mpr ⟨hxpair,hxv⟩
      have hxne : x ≠ e0 := by
        intro h
        subst x
        exact hxnotM he0M
      exact Finset.mem_erase.mpr ⟨hxne,hxmem⟩
    · intro hx
      have hxmem : x ∈ incidentPairBlocks L v := (Finset.mem_erase.mp hx).2
      have hxne : x ≠ e0 := (Finset.mem_erase.mp hx).1
      have hxpair : x ∈ pairBlocks L := (Finset.mem_filter.mp hxmem).1
      have hxv : v ∈ x := (Finset.mem_filter.mp hxmem).2
      have hxnotM : x ∉ M := by
        intro hxM
        have hxeq : x = e0 := hunique x hxM hxv
        exact hxne hxeq
      refine Finset.mem_filter.mpr ⟨?_,hxv⟩
      exact Finset.mem_filter.mpr ⟨hxpair,hxnotM⟩
  have he0inc : e0 ∈ incidentPairBlocks L v :=
    Finset.mem_filter.mpr ⟨he0pair,hv0⟩
  rw [heq]
  have hc := Finset.card_erase_of_mem he0inc
  have hpos : 0 < (incidentPairBlocks L v).card := Finset.card_pos.mpr ⟨e0, he0inc⟩
  omega

/-- Residual degree after deleting the matching edges. -/
def residualMatchingDeg (L : Finset (Finset (Fin 13)))
    (M : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (((pairBlocks L).filter fun e => e ∉ M).filter fun e => v ∈ e).card

lemma residualMatchingDeg_le_pairDeg
    (L : Finset (Finset (Fin 13)))
    (M : Finset (Finset (Fin 13))) (v : Fin 13) :
    residualMatchingDeg L M v ≤ pairDeg L v := by
  classical
  rw [← card_incidentPairBlocks_eq_pairDeg]
  unfold residualMatchingDeg incidentPairBlocks
  apply Finset.card_le_card
  intro x hx
  have hxv : v ∈ x := (Finset.mem_filter.mp hx).2
  have hxpair : x ∈ pairBlocks L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  exact Finset.mem_filter.mpr ⟨hxpair,hxv⟩

/-- A vertex that still has residual degree eight is an uncovered degree-eight vertex
of the original pair graph. -/
theorem residual_deg8_iff_uncovered_high_vertex
    (L : Finset (Finset (Fin 13)))
    (M : Finset (Finset (Fin 13)))
    (hMsub : M ⊆ highPairEdges L)
    (hMmatch : IsPairEdgeMatching M)
    (hdeg : ∀ v : Fin 13, pairDeg L v ≤ 8)
    (v : Fin 13) :
    residualMatchingDeg L M v = 8 →
      v ∈ highPairVertices L ∧ ∀ e ∈ M, v ∉ e := by
  classical
  intro hv
  have hnotcovered : ∀ e ∈ M, v ∉ e := by
    intro e heM hve
    have hehigh : e ∈ highPairEdges L := hMsub heM
    have hepair : e ∈ pairBlocks L := (Finset.mem_filter.mp hehigh).1
    have hdrop := card_filter_notMem_matching_incident_add_one
      L v M hMmatch heM hepair hve
    have horig : (incidentPairBlocks L v).card = pairDeg L v :=
      card_incidentPairBlocks_eq_pairDeg L v
    have hle := hdeg v
    unfold residualMatchingDeg at hv
    omega
  have hle : residualMatchingDeg L M v ≤ pairDeg L v :=
    residualMatchingDeg_le_pairDeg L M v
  have hpeq : pairDeg L v = 8 := by
    have hle8 := hdeg v
    omega
  have hvh : v ∈ highPairVertices L := by
    simp [highPairVertices, hpeq]
  exact ⟨hvh,hnotcovered⟩

lemma pair_edge_subset_vertices_of_two_mem
    {e : Finset (Fin 13)} (he2 : e.card = 2)
    {x y : Fin 13} (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) :
    e ⊆ {x, y} := by
  classical
  rcases Finset.card_eq_two.mp he2 with ⟨a,b,hab,rfl⟩
  intro z hz
  simp at hz
  have hx' : x = a ∨ x = b := by simpa using hx
  have hy' : y = a ∨ y = b := by simpa using hy
  rcases hx' with hxa | hxb <;> rcases hy' with hya | hyb
  · exact False.elim (hxy (by rw [hxa, hya]))
  · subst x; subst y
    rcases hz with rfl | rfl <;> simp
  · subst x; subst y
    rcases hz with rfl | rfl <;> simp
  · exact False.elim (hxy (by rw [hxb, hyb]))

/-- Two distinct residual-degree-eight vertices are not joined by any residual pair edge. -/
theorem no_pair_edge_between_residual_deg8_vertices
    (L : Finset (Finset (Fin 13)))
    (M : Finset (Finset (Fin 13)))
    (hMsub : M ⊆ highPairEdges L)
    (hMmatch : IsPairEdgeMatching M)
    (hmax : ∀ e ∈ highPairEdges L, e ∉ M →
      ∃ f ∈ M, e ≠ f ∧ (e ∩ f).Nonempty)
    (hdeg : ∀ v : Fin 13, pairDeg L v ≤ 8)
    {x y : Fin 13} (hxy : x ≠ y)
    (hx8 : residualMatchingDeg L M x = 8)
    (hy8 : residualMatchingDeg L M y = 8) :
    ∀ e ∈ (pairBlocks L).filter (fun e => e ∉ M),
      ¬ (x ∈ e ∧ y ∈ e) := by
  classical
  intro e he hmem
  have hxstate := residual_deg8_iff_uncovered_high_vertex L M hMsub hMmatch hdeg x hx8
  have hystate := residual_deg8_iff_uncovered_high_vertex L M hMsub hMmatch hdeg y hy8
  have hxH : x ∈ highPairVertices L := hxstate.1
  have hyH : y ∈ highPairVertices L := hystate.1
  have henotM : e ∉ M := (Finset.mem_filter.mp he).2
  have hepair : e ∈ pairBlocks L := (Finset.mem_filter.mp he).1
  have he2 : e.card = 2 := (Finset.mem_filter.mp hepair).2
  have hesubxy : e ⊆ ({x, y} : Finset (Fin 13)) :=
    pair_edge_subset_vertices_of_two_mem he2 hxy hmem.1 hmem.2
  have hesubH : e ⊆ highPairVertices L := by
    intro z hz
    have hzxy := hesubxy hz
    simp at hzxy
    rcases hzxy with rfl | rfl
    · exact hxH
    · exact hyH
  have hehigh : e ∈ highPairEdges L := Finset.mem_filter.mpr ⟨hepair, hesubH⟩
  obtain ⟨f,hfM,hne,hfinter⟩ := hmax e hehigh henotM
  rcases hfinter with ⟨z,hz⟩
  have hze : z ∈ e := (Finset.mem_inter.mp hz).1
  have hzf : z ∈ f := (Finset.mem_inter.mp hz).2
  have hzxy := hesubxy hze
  simp at hzxy
  rcases hzxy with rfl | rfl
  · exact hxstate.2 f hfM hzf
  · exact hystate.2 f hfM hzf

lemma exists_ne_mem_of_card_two
    {e : Finset (Fin 13)} (he2 : e.card = 2) {x : Fin 13} (hx : x ∈ e) :
    ∃ y ∈ e, y ≠ x := by
  classical
  rcases Finset.card_eq_two.mp he2 with ⟨a,b,hab,rfl⟩
  have hx' : x = a ∨ x = b := by simpa using hx
  rcases hx' with rfl | rfl
  · exact ⟨b, by simp, hab.symm⟩
  · exact ⟨a, by simp, hab⟩

lemma residual_framework_deg_eq_residualMatchingDeg
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (M : Finset (Finset (Fin 13)))
    (hMsub : M ⊆ highPairEdges L)
    (havail : ∀ E : pairBlocks L, E.1 ⊆ highPairVertices L →
      ∃ c : Fin 5, ∀ B : largeBlocks L, (E.1 ∩ B.1).Nonempty → c5 B ≠ c)
    (v : Fin 13) :
    ((HighPairFournierReduction.residualPairEdges L
      (lowOfHighPairMatching L c5 M hMsub havail)).filter fun e => v ∈ e).card =
      residualMatchingDeg L M v := by
  classical
  rw [residualPairEdges_lowOfHighPairMatching L c5 M hMsub havail]
  rfl

/-- The Fournier forest invariant after deleting a maximal matching of the degree-eight
induced pair graph.  In fact the residual degree-eight vertices are independent. -/
theorem residual_forest_of_maximal_highPairMatching
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (M : Finset (Finset (Fin 13)))
    (hMsub : M ⊆ highPairEdges L)
    (hMmatch : IsPairEdgeMatching M)
    (hmax : ∀ e ∈ highPairEdges L, e ∉ M →
      ∃ f ∈ M, e ≠ f ∧ (e ∩ f).Nonempty)
    (hdeg : ∀ v : Fin 13, pairDeg L v ≤ 8)
    (havail : ∀ E : pairBlocks L, E.1 ⊆ highPairVertices L →
      ∃ c : Fin 5, ∀ B : largeBlocks L, (E.1 ∩ B.1).Nonempty → c5 B ≠ c) :
    ∀ B : Finset (Fin 13),
      B ⊆ Finset.univ.filter (fun v =>
        ((HighPairFournierReduction.residualPairEdges L
          (lowOfHighPairMatching L c5 M hMsub havail)).filter fun e => v ∈ e).card = 8) →
      B.Nonempty →
      ∃ x ∈ B, ((HighPairFournierReduction.residualPairEdges L
        (lowOfHighPairMatching L c5 M hMsub havail)).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  classical
  intro B hB hne
  rcases hne with ⟨x,hxB⟩
  refine ⟨x,hxB,?_⟩
  have hempty : (HighPairFournierReduction.residualPairEdges L
      (lowOfHighPairMatching L c5 M hMsub havail)).filter (fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have heres : e ∈ HighPairFournierReduction.residualPairEdges L
        (lowOfHighPairMatching L c5 M hMsub havail) :=
      (Finset.mem_filter.mp he).1
    have hxe : x ∈ e := (Finset.mem_filter.mp he).2.1
    have heB : e ⊆ B := (Finset.mem_filter.mp he).2.2
    have hefilt : e ∈ (pairBlocks L).filter fun e => e ∉ M := by
      rw [← residualPairEdges_lowOfHighPairMatching L c5 M hMsub havail]
      exact heres
    have hepair : e ∈ pairBlocks L := (Finset.mem_filter.mp hefilt).1
    have he2 : e.card = 2 := (Finset.mem_filter.mp hepair).2
    obtain ⟨y,hye,hyx⟩ := exists_ne_mem_of_card_two he2 hxe
    have hyB : y ∈ B := heB hye
    have hxhighmem := hB hxB
    have hyhighmem := hB hyB
    have hx8frame : ((HighPairFournierReduction.residualPairEdges L
        (lowOfHighPairMatching L c5 M hMsub havail)).filter fun e => x ∈ e).card = 8 := by
      simpa using hxhighmem
    have hy8frame : ((HighPairFournierReduction.residualPairEdges L
        (lowOfHighPairMatching L c5 M hMsub havail)).filter fun e => y ∈ e).card = 8 := by
      simpa using hyhighmem
    have hx8 : residualMatchingDeg L M x = 8 := by
      rw [← residual_framework_deg_eq_residualMatchingDeg L c5 M hMsub havail x]
      exact hx8frame
    have hy8 : residualMatchingDeg L M y = 8 := by
      rw [← residual_framework_deg_eq_residualMatchingDeg L c5 M hMsub havail y]
      exact hy8frame
    exact no_pair_edge_between_residual_deg8_vertices L M hMsub hMmatch hmax hdeg
      hyx hy8 hx8 e hefilt ⟨hye,hxe⟩
  rw [hempty]
  norm_num

/-- Complete feedback-matching reduction: if every pair edge inside the degree-eight core has
an available low color, then the maximal-matching deletion satisfies all requirements of the
concrete Fournier overlap theorem. -/
theorem pairListColoring_of_highPairEdge_lowColorAvailable
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (hdeg : ∀ v : Fin 13, pairDeg L v ≤ 8)
    (havail : ∀ E : pairBlocks L, E.1 ⊆ highPairVertices L →
      ∃ c : Fin 5, ∀ B : largeBlocks L, (E.1 ∩ B.1).Nonempty → c5 B ≠ c) :
    ∃ cp : pairBlocks L → Fin 13,
      HighPairListEdgeColorReduction.PairEdgeListColoring L c5 cp := by
  classical
  obtain ⟨M,hMsub,hMmatch,hmax⟩ := exists_maximal_highPairMatching L
  let low := lowOfHighPairMatching L c5 M hMsub havail
  have hlow : HighPairFournierReduction.LowMatchingCertificate L c5 low :=
    lowMatchingCertificate_lowOfHighPairMatching L c5 M hMsub hMmatch havail
  have hresdeg : ∀ v : Fin 13,
      ((HighPairFournierReduction.residualPairEdges L low).filter fun e => v ∈ e).card ≤ 8 := by
    intro v
    have heq : ((HighPairFournierReduction.residualPairEdges L low).filter fun e => v ∈ e).card =
        residualMatchingDeg L M v := by
      dsimp [low]
      exact residual_framework_deg_eq_residualMatchingDeg L c5 M hMsub havail v
    rw [heq]
    exact (residualMatchingDeg_le_pairDeg L M v).trans (hdeg v)
  have hforest := residual_forest_of_maximal_highPairMatching
    L c5 M hMsub hMmatch hmax hdeg havail
  exact HighPairFournierConcrete.pairListColoring_of_lowMatching_concreteFourier
    L c5 low hlow hresdeg hforest

/-- Low colors forbidden at a vertex by incident large blocks. -/
noncomputable def forbiddenLowColorsAt
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5) (v : Fin 13) : Finset (Fin 5) :=
  Finset.univ.filter fun c =>
    ∃ B : largeBlocks L, v ∈ B.1 ∧ c5 B = c

lemma exists_lowColor_not_mem_union_of_card_le_two
    (A B : Finset (Fin 5)) (hA : A.card ≤ 2) (hB : B.card ≤ 2) :
    ∃ c : Fin 5, c ∉ A ∪ B := by
  classical
  by_contra hnone
  have hall : ∀ c : Fin 5, c ∈ A ∪ B := by
    intro c
    by_contra hc
    exact hnone ⟨c, hc⟩
  have hsub : (Finset.univ : Finset (Fin 5)) ⊆ A ∪ B := by
    intro c hc
    exact hall c
  have hcard : (Finset.univ : Finset (Fin 5)).card ≤ (A ∪ B).card :=
    Finset.card_le_card hsub
  have hunion : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
  simp at hcard
  omega

/-- The two-plus-two forbidden-color argument: if every degree-eight vertex forbids at most
two low colors, every pair edge inside the degree-eight core has an available low color. -/
theorem highPairEdge_lowColorAvailable_of_forbiddenCard_le_two
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (hforbid : ∀ v : Fin 13, v ∈ highPairVertices L →
      (forbiddenLowColorsAt L c5 v).card ≤ 2) :
    ∀ E : pairBlocks L, E.1 ⊆ highPairVertices L →
      ∃ c : Fin 5, ∀ B : largeBlocks L, (E.1 ∩ B.1).Nonempty → c5 B ≠ c := by
  classical
  intro E hEhigh
  have hcard2 : E.1.card = 2 := (Finset.mem_filter.mp E.2).2
  rcases Finset.card_eq_two.mp hcard2 with ⟨x,y,hxy,hxyeq⟩
  rw [hxyeq] at hEhigh
  rw [hxyeq]
  have hxH : x ∈ highPairVertices L := by
    apply hEhigh
    simp
  have hyH : y ∈ highPairVertices L := by
    apply hEhigh
    simp
  let Fx := forbiddenLowColorsAt L c5 x
  let Fy := forbiddenLowColorsAt L c5 y
  obtain ⟨c,hc⟩ := exists_lowColor_not_mem_union_of_card_le_two Fx Fy
    (hforbid x hxH) (hforbid y hyH)
  refine ⟨c,?_⟩
  intro B hinter hceq
  rcases hinter with ⟨z,hz⟩
  have hzE : z ∈ ({x,y} : Finset (Fin 13)) := (Finset.mem_inter.mp hz).1
  have hzB : z ∈ B.1 := (Finset.mem_inter.mp hz).2
  have hzxy : z = x ∨ z = y := by simpa using hzE
  have hzF : c ∈ forbiddenLowColorsAt L c5 z := by
    unfold forbiddenLowColorsAt
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ c, ⟨B, hzB, hceq⟩⟩
  rcases hzxy with rfl | rfl
  · have : c ∈ Fx ∪ Fy := Finset.mem_union.mpr (Or.inl hzF)
    exact hc this
  · have : c ∈ Fx ∪ Fy := Finset.mem_union.mpr (Or.inr hzF)
    exact hc this

/-- The number of forbidden low colors at a vertex is bounded by the number of incident
large blocks. -/
theorem forbiddenLowColorsAt_card_le_largeIncident
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5) (v : Fin 13) :
    (forbiddenLowColorsAt L c5 v).card ≤ (largeIncident L v).card := by
  classical
  let imageColors : Finset (Fin 5) :=
    (largeIncident L v).image fun B =>
      if h : B ∈ largeBlocks L then c5 ⟨B,h⟩ else ⟨0, by norm_num⟩
  have hsub : forbiddenLowColorsAt L c5 v ⊆ imageColors := by
    intro c hc
    rw [forbiddenLowColorsAt, Finset.mem_filter] at hc
    rcases hc.2 with ⟨B,hvB,hBc⟩
    have hBlarge : B.1 ∈ largeBlocks L := B.2
    have hBinc : B.1 ∈ largeIncident L v := by
      rw [largeIncident, Finset.mem_filter]
      constructor
      · rw [Finset.mem_filter]
        exact ⟨(Finset.mem_filter.mp B.2).1, (Finset.mem_filter.mp B.2).2⟩
      · exact hvB
    dsimp [imageColors]
    rw [Finset.mem_image]
    refine ⟨B.1,hBinc,?_⟩
    have hceq : c5 B = c := hBc
    have hc5 : c5 ⟨B.1,hBlarge⟩ = c := by
      have hsubtypes : (⟨B.1,hBlarge⟩ : largeBlocks L) = B := Subtype.ext rfl
      rw [hsubtypes]
      exact hceq
    rw [dif_pos hBlarge]
    exact hc5
  calc
    (forbiddenLowColorsAt L c5 v).card ≤ imageColors.card := Finset.card_le_card hsub
    _ ≤ (largeIncident L v).card := Finset.card_image_le

/-- Complete q-five pair-list reduction for degree-eight pair cores whose vertices forbid at
most two low colors.  This is the exact leafless pure-triple situation. -/
theorem pairListColoring_of_highPair_forbiddenCard_le_two
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (hdeg : ∀ v : Fin 13, pairDeg L v ≤ 8)
    (hforbid : ∀ v : Fin 13, v ∈ highPairVertices L →
      (forbiddenLowColorsAt L c5 v).card ≤ 2) :
    ∃ cp : pairBlocks L → Fin 13,
      HighPairListEdgeColorReduction.PairEdgeListColoring L c5 cp := by
  classical
  exact pairListColoring_of_highPairEdge_lowColorAvailable L c5 hdeg
    (highPairEdge_lowColorAvailable_of_forbiddenCard_le_two L c5 hforbid)

/-- Complete q-five pair-list reduction when every degree-eight vertex has at most two
incident large blocks, as in leafless pure-triple cores. -/
theorem pairListColoring_of_highPair_largeIncident_le_two
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (hdeg : ∀ v : Fin 13, pairDeg L v ≤ 8)
    (hrep : ∀ v : Fin 13, v ∈ highPairVertices L →
      (largeIncident L v).card ≤ 2) :
    ∃ cp : pairBlocks L → Fin 13,
      HighPairListEdgeColorReduction.PairEdgeListColoring L c5 cp := by
  classical
  apply pairListColoring_of_highPair_forbiddenCard_le_two L c5 hdeg
  intro v hv
  exact (forbiddenLowColorsAt_card_le_largeIncident L c5 v).trans (hrep v hv)



/-- Direct proper thirteen-coloring closure for five-colorable large-block families whose
degree-eight pair vertices have at most two incident large blocks. -/
theorem exists_coloring_of_large5_highPair_largeIncident_le_two
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (c5 : largeBlocks L → Fin 5)
    (hc5 : HighPairListEdgeColorReduction.ProperLarge5Coloring L c5)
    (hdeg : ∀ v : Fin 13, pairDeg L v ≤ 8)
    (hrep : ∀ v : Fin 13, v ∈ highPairVertices L →
      (largeIncident L v).card ≤ 2) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨cp,hcp⟩ := pairListColoring_of_highPair_largeIncident_le_two L c5 hdeg hrep
  exact HighPairListEdgeColorReduction.exists_coloring_of_large5PairListCertificate
    L hsize hle5 ⟨c5,hc5,cp,hcp⟩

#print axioms exists_maximal_highPairMatching
#print axioms lowMatchingCertificate_lowOfHighPairMatching
#print axioms residual_forest_of_maximal_highPairMatching
#print axioms pairListColoring_of_highPairEdge_lowColorAvailable
#print axioms highPairEdge_lowColorAvailable_of_forbiddenCard_le_two
#print axioms pairListColoring_of_highPair_forbiddenCard_le_two
#print axioms forbiddenLowColorsAt_card_le_largeIncident
#print axioms pairListColoring_of_highPair_largeIncident_le_two
#print axioms exists_coloring_of_large5_highPair_largeIncident_le_two

end HighPairMaximalMatching
