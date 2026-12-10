import E19m.HighcliqueLegality
import E19m.HighcliqueCensusTransport
import E19m.TerminalColoringBridge

/-!
# Abstract feasible-state model for anchored highclique reachability

The reachability induction does not need a compressed saturation certificate.  Its step
closure holds already for the abstract finite-invariant families: legality is defined
precisely so that inserting a legal block preserves the cost/support/linearity invariant.
This file isolates that construction.  Finite data certificates are still needed for terminal
colouring, but not for the one-step reachability relation.
-/

namespace E19HighcliqueAbstractStates

open Finset
open E19HighcliqueLegality
open E19SupportReachability
open E19HighcliqueCensusTransport
open E19TerminalColoringBridge
open E19CliqueExtraction
open E19CliqueCoreRepresentatives

/-- The permutation-invariant invariant enforced by `LegalHighclique`. -/
def FeasibleHighcliqueFamily (T : ℕ) (W : Finset (Finset (Fin 13))) : Prop :=
  (∀ a ∈ W, 3 ≤ a.card ∧ a.card ≤ 5) ∧
  (∀ a ∈ W, ∀ b ∈ W, a ≠ b → (a ∩ b).card ≤ 1) ∧
  familyCost W ≤ 23 ∧
  (familySupport W).card ≤ T

/-- A family is anchored when it contains a vertex-permutation image of one of the 15
representative six-clique cores. -/
def AnchoredHighcliqueFamily (T : ℕ) (W : Finset (Finset (Fin 13))) : Prop :=
  FeasibleHighcliqueFamily T W ∧
  ∃ ci : Fin 15, ∃ f : Fin 13 ≃ Fin 13,
    (coreCanonicalFamily ci).image (Finset.map f.toEmbedding) ⊆ W

theorem excessCost_map_perm (a : Finset (Fin 13)) (e : Fin 13 ≃ Fin 13) :
    excessCost (a.map e.toEmbedding) = excessCost a := by
  simp [excessCost]

theorem familyCost_image_perm
    (W : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13) :
    familyCost (W.image (Finset.map e.toEmbedding)) = familyCost W := by
  unfold familyCost
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a ha
    exact excessCost_map_perm a e
  · intro a ha b hb hab
    exact Finset.map_injective e.toEmbedding hab

theorem familySupport_image_perm
    (W : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13) :
    familySupport (W.image (Finset.map e.toEmbedding)) =
      (familySupport W).map e.toEmbedding := by
  exact support_image_perm_eq_map W e

theorem familySupport_card_image_perm
    (W : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13) :
    (familySupport (W.image (Finset.map e.toEmbedding))).card =
      (familySupport W).card := by
  rw [familySupport_image_perm, Finset.card_map]

/-- Feasibility pulls back along a vertex permutation representation. -/
theorem feasible_of_image_eq_feasible
    (T : ℕ) (W S : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13)
    (hrep : S = W.image (Finset.map e.toEmbedding))
    (hS : FeasibleHighcliqueFamily T S) :
    FeasibleHighcliqueFamily T W := by
  classical
  rw [hrep] at hS
  rcases hS with ⟨hsize,hlin,hcost,hsup⟩
  have hcostW : familyCost W ≤ 23 := by
    rw [← familyCost_image_perm W e]
    exact hcost
  have hsupW : (familySupport W).card ≤ T := by
    rw [← familySupport_card_image_perm W e]
    exact hsup
  refine ⟨?_,?_,hcostW,hsupW⟩
  · intro a ha
    have him : a.map e.toEmbedding ∈ W.image (Finset.map e.toEmbedding) :=
      Finset.mem_image_of_mem _ ha
    have hs := hsize _ him
    rwa [Finset.card_map] at hs
  · intro a ha b hb hne
    have hima : a.map e.toEmbedding ∈ W.image (Finset.map e.toEmbedding) :=
      Finset.mem_image_of_mem _ ha
    have himb : b.map e.toEmbedding ∈ W.image (Finset.map e.toEmbedding) :=
      Finset.mem_image_of_mem _ hb
    have hneim : a.map e.toEmbedding ≠ b.map e.toEmbedding := by
      intro hEq
      exact hne (Finset.map_injective e.toEmbedding hEq)
    have hp := hlin _ hima _ himb hneim
    rw [← Finset.map_inter, Finset.card_map] at hp
    exact hp

/-- Inserting a block legal under the exact-support pruning rule preserves feasibility. -/
theorem feasible_insert_of_legal
    (T : ℕ) (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13))
    (hW : FeasibleHighcliqueFamily T W)
    (hlegal : LegalHighclique T W B) :
    FeasibleHighcliqueFamily T (insert B W) := by
  rcases hW with ⟨hsizeW,hlinW,hcostW,hsupW⟩
  rcases hlegal with ⟨hBlo,hBhi,hlinB,hcost,hsup,_hreach⟩
  refine ⟨?_,?_,hcost,hsup⟩
  · intro a ha
    rw [Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact ⟨hBlo,hBhi⟩
    · exact hsizeW a ha
  · intro a ha b hb hne
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact False.elim (hne rfl)
      · exact hlinB b hb
    · rcases hb with rfl | hb
      · rw [Finset.inter_comm]
        exact hlinB a ha
      · exact hlinW a ha b hb hne

/-- Round-trip of a block through a vertex permutation, used to pull anchors back along a
representation permutation. -/
theorem map_perm_roundtrip
    (A : Finset (Fin 13)) (f e : Fin 13 ≃ Fin 13) :
    (A.map (f.trans e.symm).toEmbedding).map e.toEmbedding =
      A.map f.toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext x
  simp

/-- Anchors pull back along a vertex-permutation representation. -/
theorem anchored_preimage_of_image_eq
    (W S : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13)
    (hrep : S = W.image (Finset.map e.toEmbedding))
    (hanchor : ∃ ci : Fin 15, ∃ f : Fin 13 ≃ Fin 13,
      (coreCanonicalFamily ci).image (Finset.map f.toEmbedding) ⊆ S) :
    ∃ ci : Fin 15, ∃ f : Fin 13 ≃ Fin 13,
      (coreCanonicalFamily ci).image (Finset.map f.toEmbedding) ⊆ W := by
  classical
  obtain ⟨ci,f,hsub⟩ := hanchor
  refine ⟨ci,f.trans e.symm,?_⟩
  intro X hX
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hX
  let Y := A.map (f.trans e.symm).toEmbedding
  have hYimage : Y.map e.toEmbedding ∈
      (coreCanonicalFamily ci).image (Finset.map f.toEmbedding) := by
    apply Finset.mem_image.mpr
    refine ⟨A,hA,?_⟩
    exact (map_perm_roundtrip A f e).symm
  have hYS : Y.map e.toEmbedding ∈ S := hsub hYimage
  rw [hrep] at hYS
  obtain ⟨Z,hZ,hZeq⟩ := Finset.mem_image.mp hYS
  have hZY : Z = Y := by
    apply Finset.map_injective e.toEmbedding
    exact hZeq
  change Y ∈ W
  rw [← hZY]
  exact hZ

/-- The abstract state type: all feasible anchored families.  It is not a small executable
enumeration; it is the mathematical closure system whose one-step reachability is trivially
sound. -/
def AbstractHighcliqueState (T : ℕ) :=
  {W : Finset (Finset (Fin 13)) // AnchoredHighcliqueFamily T W}

def abstractStates (T : ℕ) (s : AbstractHighcliqueState T) :
    Finset (Finset (Fin 13)) := s.1

/-- One-step closure of the abstract feasible anchored families.  No compressed witness or
quotient lookup is needed: the inserted family itself is again a state, represented by the
identity permutation. -/
theorem legalStepProp_abstractStates (T : ℕ) :
    AnchoredInduction.legalStepProp (abstractStates T) (LegalHighclique T) := by
  classical
  intro i W e hrep B hlegal
  have hSfeas : FeasibleHighcliqueFamily T i.1 := i.2.1
  have hWfeas : FeasibleHighcliqueFamily T W :=
    feasible_of_image_eq_feasible T W i.1 e hrep hSfeas
  have hWanchor : ∃ ci : Fin 15, ∃ f : Fin 13 ≃ Fin 13,
      (coreCanonicalFamily ci).image (Finset.map f.toEmbedding) ⊆ W :=
    anchored_preimage_of_image_eq W i.1 e hrep i.2.2
  have hinsertfeas : FeasibleHighcliqueFamily T (insert B W) :=
    feasible_insert_of_legal T W B hWfeas hlegal
  have hinsertanchor : AnchoredHighcliqueFamily T (insert B W) := by
    refine ⟨hinsertfeas,?_⟩
    obtain ⟨ci,f,hsub⟩ := hWanchor
    refine ⟨ci,f,?_⟩
    intro X hX
    exact Finset.mem_insert_of_mem (hsub hX)
  refine ⟨⟨insert B W,hinsertanchor⟩, Equiv.refl _, ?_⟩
  change insert B W = (insert B W).image (Finset.map (Function.Embedding.refl (Fin 13)))
  have himg : W.image (Finset.map (Function.Embedding.refl (Fin 13))) = W := by
    ext X
    simp
  have himgins : (insert B W).image (Finset.map (Function.Embedding.refl (Fin 13))) =
      insert B W := by
    rw [Finset.image_insert, himg]
    simp
  exact himgins.symm

#print axioms E19HighcliqueAbstractStates.feasible_insert_of_legal

#print axioms E19HighcliqueAbstractStates.legalStepProp_abstractStates


/-- Every prefix/subfamily of a feasible large family satisfies the upper invariant.  The
lower reachability inequality is deliberately not part of the state invariant: it is a
per-step pruning fact supplied by `LegalHighclique`, and it is automatic at terminal states
whose support already has cardinality `T`. -/
theorem feasible_subfamily_of_large_family
    (Hlarge : Finset (Finset (Fin 13))) (T : ℕ)
    (hsize : ∀ a ∈ Hlarge, 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : familyCost Hlarge ≤ 23)
    (hsupport : (familySupport Hlarge).card = T)
    (hlinH : ∀ a ∈ Hlarge, ∀ b ∈ Hlarge, a ≠ b → (a ∩ b).card ≤ 1)
    (W : Finset (Finset (Fin 13))) (hW : W ⊆ Hlarge) :
    FeasibleHighcliqueFamily T W := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    exact hsize a (hW ha)
  · intro a ha b hb hne
    exact hlinH a (hW ha) b (hW hb) hne
  · have hle : familyCost W ≤ familyCost Hlarge := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hW
      intro x hxH hxnot
      exact Nat.zero_le _
    exact le_trans hle hcost
  · have hsub := familySupport_subset_of_subset hW
    have hcard := Finset.card_le_card hsub
    omega

/-- Once census transport identifies the representative core, that representative is feasible
because it is a permutation preimage of the concrete six-clique subfamily. -/
theorem feasible_coreCanonical_of_census
    (L C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hlinL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : familyCost (L.filter fun b => 3 ≤ b.card) ≤ 23)
    (hsupport : (familySupport (L.filter fun b => 3 ≤ b.card)).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ ci : Fin 15, ∃ etot : Fin 6 ≃ Fin 6, ∃ σ : Fin 13 ≃ Fin 13,
      (∀ j : Fin 6,
        (coreCanonicalBlocks ci j).map σ.toEmbedding =
          enumSix C hC (etot.symm j)) ∧
      FeasibleHighcliqueFamily T (coreCanonicalFamily ci) := by
  obtain ⟨ci,etot,σ,htrans⟩ := exists_enumSix_highclique_core_transport
    L C T hC hsub hsize hcost hsupport hT12 hlinC hpairC
  refine ⟨ci,etot,σ,htrans,?_⟩
  have hlinH : ∀ a ∈ L.filter (fun b => 3 ≤ b.card),
      ∀ b ∈ L.filter (fun b => 3 ≤ b.card), a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    exact hlinL a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hCfeas : FeasibleHighcliqueFamily T C :=
    feasible_subfamily_of_large_family
      (L.filter fun b => 3 ≤ b.card) T hsize hcost hsupport hlinH C hsub
  have hfam := image_coreCanonicalFamily_eq_clique C hC ci etot σ htrans
  exact feasible_of_image_eq_feasible T (coreCanonicalFamily ci) C σ hfam.symm hCfeas

/-- The representative core itself is an abstract state whenever it is feasible. -/
theorem abstract_anchor_state (T : ℕ) (ci : Fin 15)
    (hfeas : FeasibleHighcliqueFamily T (coreCanonicalFamily ci)) :
    ∃ i0 : AbstractHighcliqueState T,
      abstractStates T i0 = coreCanonicalFamily ci := by
  classical
  refine ⟨⟨coreCanonicalFamily ci, hfeas, ci, Equiv.refl _, ?_⟩, rfl⟩
  intro X hX
  simpa using hX

/-- Abstract anchored reachability for highclique families.  This theorem replaces the
compressed saturation certificate: census transport picks the representative core, and the
abstract feasible-state closure supplies every one-step extension. -/
theorem exists_represented_large_family_of_highclique_abstract
    (T : ℕ)
    (L C : Finset (Finset (Fin 13))) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hlinL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : familyCost (L.filter fun b => 3 ≤ b.card) ≤ 23)
    (hsupport : (familySupport (L.filter fun b => 3 ≤ b.card)).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ i : AbstractHighcliqueState T, ∃ e : Fin 13 ≃ Fin 13,
      abstractStates T i =
        (L.filter fun b => 3 ≤ b.card).image (Finset.map e.toEmbedding) := by
  obtain ⟨ci,etot,σ,htrans,hcorefeas⟩ := feasible_coreCanonical_of_census
    L C T hC hsub hlinL hsize hcost hsupport hT12 hlinC hpairC
  obtain ⟨i0,hstate0⟩ := abstract_anchor_state T ci hcorefeas
  have hfam := image_coreCanonicalFamily_eq_clique C hC ci etot σ htrans
  have hback : C.image (Finset.map σ.symm.toEmbedding) = coreCanonicalFamily ci := by
    have hdouble := image_map_symm_left (coreCanonicalFamily ci) σ
    rw [hfam] at hdouble
    exact hdouble
  have hinit : abstractStates T i0 = C.image (Finset.map σ.symm.toEmbedding) := by
    exact hstate0.trans hback.symm
  have hlinH : ∀ a ∈ L.filter (fun b => 3 ≤ b.card),
      ∀ b ∈ L.filter (fun b => 3 ≤ b.card), a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    exact hlinL a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hlegal : ∀ W : Finset (Finset (Fin 13)),
      W ⊆ L.filter (fun b => 3 ≤ b.card) →
      ∀ B ∈ (L.filter fun b => 3 ≤ b.card) \ C, B ∉ W →
        LegalHighclique T W B := by
    intro W hW B hB hBW
    have hBH : B ∈ L.filter (fun b => 3 ≤ b.card) := (Finset.mem_sdiff.mp hB).1
    exact legalHighclique_of_large_prefix
      (L.filter fun b => 3 ≤ b.card) T hsize hcost hsupport hlinH W hW B hBH hBW
  exact AnchoredInduction.reach_large_family
    (abstractStates T) (LegalHighclique T) (legalStepProp_abstractStates T)
    (L.filter fun b => 3 ≤ b.card) C i0 σ.symm hinit hsub hlegal

/-- Conditional highclique interface after removing the saturation-certificate obligation.
The only remaining mathematical obligation is the universal terminal-colouring theorem on
feasible anchored states. -/
theorem coverProperColoring_of_highclique_terminal_states
    (T : ℕ)
    (hterm : ∀ i : AbstractHighcliqueState T,
      ((abstractStates T i).biUnion id).card = T →
      TerminalCertificateColoring (abstractStates T i))
    (L C : Finset (Finset (Fin 13))) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsizeL : ∀ a ∈ L, 2 ≤ a.card)
    (hlinL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : familyCost (L.filter fun b => 3 ≤ b.card) ≤ 23)
    (hsupport : (familySupport (L.filter fun b => 3 ≤ b.card)).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    CoverProperColoring L := by
  obtain ⟨i,e,hrep⟩ := exists_represented_large_family_of_highclique_abstract
    T L C hC hsub hlinL hsize hcost hsupport hT12 hlinC hpairC
  have hsupstate : ((abstractStates T i).biUnion id).card = T := by
    rw [hrep, E19TerminalColoringBridge.card_support_image_perm]
    exact hsupport
  exact coverProperColoring_of_enumerated_terminal_certificate
    (abstractStates T) L (L.filter fun b => 3 ≤ b.card) i e hrep rfl hsizeL hlinL
    (hterm i hsupstate)

#print axioms E19HighcliqueAbstractStates.exists_represented_large_family_of_highclique_abstract
#print axioms E19HighcliqueAbstractStates.coverProperColoring_of_highclique_terminal_states


/-- Terminal-only enumeration interface.  Unlike the original proofcert interface, this does
not ask the enumeration to be saturated under one-block extensions.  It only has to cover
terminal abstract states up to vertex permutation; reachability is already proved abstractly. -/
def TerminalEnumerationComplete (T : ℕ) {ι : Type*}
    (terminalStates : ι → Finset (Finset (Fin 13))) : Prop :=
  ∀ s : AbstractHighcliqueState T,
    ((abstractStates T s).biUnion id).card = T →
    ∃ j : ι, ∃ e : Fin 13 ≃ Fin 13,
      terminalStates j = (abstractStates T s).image (Finset.map e.toEmbedding)

theorem terminal_coloring_of_terminal_enumeration
    (T : ℕ) {ι : Type*}
    (terminalStates : ι → Finset (Finset (Fin 13)))
    (hcomplete : TerminalEnumerationComplete T terminalStates)
    (hcert : ∀ j : ι, TerminalCertificateColoring (terminalStates j))
    (s : AbstractHighcliqueState T)
    (hs : ((abstractStates T s).biUnion id).card = T) :
    TerminalCertificateColoring (abstractStates T s) := by
  classical
  obtain ⟨j,e,hrep⟩ := hcomplete s hs
  have himage : TerminalCertificateColoring
      ((abstractStates T s).image (Finset.map e.toEmbedding)) := by
    rw [← hrep]
    exact hcert j
  exact terminalCertificateColoring_of_image (abstractStates T s) e himage

/-- Convenience form of the highclique interface in which the sole remaining certificate is a
terminal-only finite enumeration with a colouring certificate for each enumerated state. -/
theorem coverProperColoring_of_highclique_terminal_enumeration
    (T : ℕ) {ι : Type*}
    (terminalStates : ι → Finset (Finset (Fin 13)))
    (hcomplete : TerminalEnumerationComplete T terminalStates)
    (hcert : ∀ j : ι, TerminalCertificateColoring (terminalStates j))
    (L C : Finset (Finset (Fin 13))) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsizeL : ∀ a ∈ L, 2 ≤ a.card)
    (hlinL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : familyCost (L.filter fun b => 3 ≤ b.card) ≤ 23)
    (hsupport : (familySupport (L.filter fun b => 3 ≤ b.card)).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    CoverProperColoring L := by
  apply coverProperColoring_of_highclique_terminal_states T
      ?_ L C hC hsub hsizeL hlinL hsize hcost hsupport hT12 hlinC hpairC
  intro s hs
  exact terminal_coloring_of_terminal_enumeration T terminalStates hcomplete hcert s hs

#print axioms E19HighcliqueAbstractStates.terminal_coloring_of_terminal_enumeration
#print axioms E19HighcliqueAbstractStates.coverProperColoring_of_highclique_terminal_enumeration

end E19HighcliqueAbstractStates
