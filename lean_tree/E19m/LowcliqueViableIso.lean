import E19m.LowcliqueForwardReplay

/-!
# Isomorphism transport for lowclique forward viability

This module collects the coordinate-invariance lemmas needed to transport catalog-row
events back to an arbitrary represented family.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E
open E19LowcliqueForwardReflection E19LowcliqueForwardReplay

namespace E19LowcliqueViableIso

def bmap (e : Fin 13 ≃ Fin 13) (A : Finset (Fin 13)) : Finset (Fin 13) :=
  Finset.map e.toEmbedding A

theorem bmap_injective (e : Fin 13 ≃ Fin 13) :
    Function.Injective (bmap e) := by
  intro A B h
  unfold bmap at h
  exact Finset.map_injective e.toEmbedding h

theorem mem_img_iff (e : Fin 13 ≃ Fin 13) {W : Fam} {A : Finset (Fin 13)} :
    bmap e A ∈ img e W ↔ A ∈ W := by
  constructor
  · intro h
    rw [Finset.mem_image] at h
    rcases h with ⟨X, hX, hAX⟩
    have : X = A := bmap_injective e (by simpa [bmap] using hAX)
    subst X
    exact hX
  · intro h
    rw [Finset.mem_image]
    exact ⟨A, h, rfl⟩

theorem bmap_inter (e : Fin 13 ≃ Fin 13) (A B : Finset (Fin 13)) :
    bmap e (A ∩ B) = bmap e A ∩ bmap e B :=
  Finset.map_inter A B

theorem bmap_inter_nonempty_iff (e : Fin 13 ≃ Fin 13) {A B : Finset (Fin 13)} :
    (bmap e A ∩ bmap e B).Nonempty ↔ (A ∩ B).Nonempty := by
  rw [← bmap_inter]
  constructor
  · intro h
    rcases h with ⟨x, hx⟩
    rcases Finset.mem_map.mp hx with ⟨y, hy, hyx⟩
    exact ⟨y, hy⟩
  · intro h
    rcases h with ⟨x, hx⟩
    exact ⟨e x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩

theorem img_singleton (e : Fin 13 ≃ Fin 13) (B : Finset (Fin 13)) :
    img e {B} = {bmap e B} := by
  ext A
  simp [img, bmap]

theorem insertionConnected_img_of_insertionConnected (e : Fin 13 ≃ Fin 13) {W : Fam}
    (h : InsertionConnected W) : InsertionConnected (img e W) := by
  classical
  induction h with
  | singleton B hv =>
      rw [img_singleton]
      exact ViableConnectedGrowth.singleton (bmap e B) trivial
  | insert hg hnot hlink hv ih =>
      rename_i W B
      have hnot' : bmap e B ∉ img e W := by
        rw [mem_img_iff]
        exact hnot
      have hlink' : ∃ A ∈ img e W, (A ∩ bmap e B).Nonempty := by
        rcases hlink with ⟨A, hA, hinter⟩
        refine ⟨bmap e A, ?_, ?_⟩
        · rw [mem_img_iff]
          exact hA
        · exact (bmap_inter_nonempty_iff e).mpr hinter
      have hstep := ViableConnectedGrowth.insert ih hnot' hlink' trivial
      rw [← img_insert]
      exact hstep


theorem img_symm_img (e : Fin 13 ≃ Fin 13) (W : Fam) :
    img e.symm (img e W) = W := by
  ext A
  simp [img, Finset.image_image, Finset.map_map]

theorem insertionConnected_img_iff (e : Fin 13 ≃ Fin 13) (W : Fam) :
    InsertionConnected (img e W) ↔ InsertionConnected W := by
  constructor
  · intro h
    have hback := insertionConnected_img_of_insertionConnected e.symm h
    rw [img_symm_img] at hback
    exact hback
  · exact insertionConnected_img_of_insertionConnected e

theorem img_mono (e : Fin 13 ≃ Fin 13) {S W : Fam} (h : S ⊆ W) :
    img e S ⊆ img e W := by
  intro A hA
  rw [Finset.mem_image] at hA ⊢
  rcases hA with ⟨X, hX, rfl⟩
  exact ⟨X, h hX, rfl⟩

theorem card_img (e : Fin 13 ≃ Fin 13) (S : Fam) :
    (img e S).card = S.card := by
  exact Finset.card_image_of_injective S (bmap_injective e)

theorem pairwiseIntersecting_img_of (e : Fin 13 ≃ Fin 13) {S : Fam}
    (h : PairwiseIntersecting S) : PairwiseIntersecting (img e S) := by
  intro A hA B hB hne
  rw [Finset.mem_image] at hA hB
  rcases hA with ⟨A0, hA0, rfl⟩
  rcases hB with ⟨B0, hB0, rfl⟩
  have hne0 : A0 ≠ B0 := by
    intro heq
    subst B0
    exact hne rfl
  exact (bmap_inter_nonempty_iff e).mpr (h A0 hA0 B0 hB0 hne0)

#print axioms insertionConnected_img_iff


theorem noPairwiseSix_img_of (e : Fin 13 ≃ Fin 13) {W : Fam}
    (h : NoPairwiseSix W) : NoPairwiseSix (img e W) := by
  intro hex
  apply h
  rcases hex with ⟨S, hsub, hcard, hpw⟩
  refine ⟨img e.symm S, ?_, ?_, ?_⟩
  · have hs := img_mono e.symm hsub
    rw [img_symm_img] at hs
    exact hs
  · rw [card_img, hcard]
  · exact pairwiseIntersecting_img_of e.symm hpw

theorem noPairwiseSix_img_iff (e : Fin 13 ≃ Fin 13) (W : Fam) :
    NoPairwiseSix (img e W) ↔ NoPairwiseSix W := by
  constructor
  · intro h
    have hback := noPairwiseSix_img_of e.symm h
    rw [img_symm_img] at hback
    exact hback
  · exact noPairwiseSix_img_of e

#print axioms noPairwiseSix_img_iff


theorem filter_vertex_img (e : Fin 13 ≃ Fin 13) (W : Fam) (v : Fin 13) :
    (img e W).filter (fun B => v ∈ B) =
      img e (W.filter fun B => e.symm v ∈ B) := by
  ext A
  simp [img]
  constructor
  · rintro ⟨⟨X, hX, rfl⟩, hv⟩
    refine ⟨X, ⟨hX, ?_⟩, rfl⟩
    have hv' : e (e.symm v) ∈ Finset.map e.toEmbedding X := by simpa using hv
    rw [Finset.mem_map] at hv'
    rcases hv' with ⟨x, hx, hxx⟩
    have : x = e.symm v := e.injective hxx
    subst x
    exact hx
  · rintro ⟨X, ⟨hX, hv⟩, rfl⟩
    constructor
    · exact ⟨X, hX, rfl⟩
    · rw [Finset.mem_map]
      exact ⟨e.symm v, hv, by simp⟩

theorem replicationCap5_img_of (e : Fin 13 ≃ Fin 13) {W : Fam}
    (h : ReplicationCap5 W) : ReplicationCap5 (img e W) := by
  intro v
  rw [filter_vertex_img, card_img]
  exact h (e.symm v)

theorem replicationCap5_img_iff (e : Fin 13 ≃ Fin 13) (W : Fam) :
    ReplicationCap5 (img e W) ↔ ReplicationCap5 W := by
  constructor
  · intro h
    have hback := replicationCap5_img_of e.symm h
    rw [img_symm_img] at hback
    exact hback
  · exact replicationCap5_img_of e

#print axioms replicationCap5_img_iff


theorem bmap_symm_bmap (e : Fin 13 ≃ Fin 13) (A : Finset (Fin 13)) :
    bmap e.symm (bmap e A) = A := by
  ext x
  simp [bmap]

theorem bmap_bmap_symm (e : Fin 13 ≃ Fin 13) (A : Finset (Fin 13)) :
    bmap e (bmap e.symm A) = A := by
  ext x
  simp [bmap]

theorem mem_preimage_of_mem_img (e : Fin 13 ≃ Fin 13) {W : Fam} {A : Finset (Fin 13)}
    (h : A ∈ img e W) : bmap e.symm A ∈ W := by
  rw [Finset.mem_image] at h
  rcases h with ⟨X, hX, rfl⟩
  change bmap e.symm (bmap e X) ∈ W
  rw [bmap_symm_bmap]
  exact hX

theorem colorableK_img_of (e : Fin 13 ≃ Fin 13) {W : Fam} {k : Nat}
    (h : ColorableK W k) : ColorableK (img e W) k := by
  classical
  rcases h with ⟨c, hc⟩
  refine ⟨fun A => c ⟨bmap e.symm A.1, mem_preimage_of_mem_img e A.2⟩, ?_⟩
  intro A B hne hinter heq
  let A0 : W := ⟨bmap e.symm A.1, mem_preimage_of_mem_img e A.2⟩
  let B0 : W := ⟨bmap e.symm B.1, mem_preimage_of_mem_img e B.2⟩
  have hpre_ne : A0 ≠ B0 := by
    intro hsame
    apply hne
    apply Subtype.ext
    have hs : bmap e.symm A.1 = bmap e.symm B.1 := congrArg Subtype.val hsame
    have h1 : bmap e (bmap e.symm A.1) = bmap e (bmap e.symm B.1) := congrArg (bmap e) hs
    rw [bmap_bmap_symm, bmap_bmap_symm] at h1
    exact h1
  have hinterpre : (A0.1 ∩ B0.1).Nonempty := by
    apply (bmap_inter_nonempty_iff e).mp
    rw [show bmap e A0.1 = A.1 from bmap_bmap_symm e A.1,
        show bmap e B0.1 = B.1 from bmap_bmap_symm e B.1]
    exact hinter
  exact hc A0 B0 hpre_ne hinterpre heq

theorem colorableK_img_iff (e : Fin 13 ≃ Fin 13) (W : Fam) (k : Nat) :
    ColorableK (img e W) k ↔ ColorableK W k := by
  constructor
  · intro h
    have hback := colorableK_img_of e.symm h
    rw [img_symm_img] at hback
    exact hback
  · exact colorableK_img_of e

#print axioms colorableK_img_iff


theorem neighborBlocks_img (e : Fin 13 ≃ Fin 13) (W : Fam) (A : Finset (Fin 13)) :
    neighborBlocks (img e W) (bmap e A) = img e (neighborBlocks W A) := by
  ext X
  simp [neighborBlocks, img]
  constructor
  · rintro ⟨⟨hne, ⟨Y, hY, rfl⟩⟩, hinter⟩
    refine ⟨Y, ⟨⟨?_, hY⟩, ?_⟩, rfl⟩
    · intro hYA
      subst Y
      exact hne rfl
    · exact (bmap_inter_nonempty_iff e).mp hinter
  · rintro ⟨Y, ⟨⟨hne, hY⟩, hinter⟩, rfl⟩
    refine ⟨⟨?_, ⟨Y, hY, rfl⟩⟩, ?_⟩
    · intro hbad
      exact hne (bmap_injective e hbad)
    · exact (bmap_inter_nonempty_iff e).mpr hinter

theorem intersectionDegree_img (e : Fin 13 ≃ Fin 13) (W : Fam) (A : Finset (Fin 13)) :
    intersectionDegree (img e W) (bmap e A) = intersectionDegree W A := by
  rw [intersectionDegree, intersectionDegree, neighborBlocks_img, card_img]

theorem remainingCapacity_img (e : Fin 13 ≃ Fin 13) (W : Fam) :
    remainingCapacity (img e W) = remainingCapacity W := by
  rw [remainingCapacity, remainingCapacity, card_img, costF_img]

theorem degreePotentialOK_img_of (e : Fin 13 ≃ Fin 13) {W : Fam}
    (h : degreePotentialOK W) : degreePotentialOK (img e W) := by
  intro A hA
  rw [Finset.mem_image] at hA
  rcases hA with ⟨A0, hA0, rfl⟩
  change 5 ≤ intersectionDegree (img e W) (bmap e A0) + remainingCapacity (img e W)
  rw [intersectionDegree_img, remainingCapacity_img]
  exact h A0 hA0

theorem degreePotentialOK_img_iff (e : Fin 13 ≃ Fin 13) (W : Fam) :
    degreePotentialOK (img e W) ↔ degreePotentialOK W := by
  constructor
  · intro h
    have hback := degreePotentialOK_img_of e.symm h
    rw [img_symm_img] at hback
    exact hback
  · exact degreePotentialOK_img_of e

#print axioms degreePotentialOK_img_iff


theorem chromaticHorizonOK_img_of (e : Fin 13 ≃ Fin 13) {W : Fam}
    (h : chromaticHorizonOK W) : chromaticHorizonOK (img e W) := by
  rcases h with hn5 | hcap | hnlow
  · left
    intro hc
    exact hn5 ((colorableK_img_iff e W 5).mp hc)
  · right; left
    rwa [remainingCapacity_img]
  · right; right
    rw [remainingCapacity_img]
    intro hc
    exact hnlow ((colorableK_img_iff e W (5 - remainingCapacity W)).mp hc)

theorem chromaticHorizonOK_img_iff (e : Fin 13 ≃ Fin 13) (W : Fam) :
    chromaticHorizonOK (img e W) ↔ chromaticHorizonOK W := by
  constructor
  · intro h
    have hback := chromaticHorizonOK_img_of e.symm h
    rw [img_symm_img] at hback
    exact hback
  · exact chromaticHorizonOK_img_of e

theorem smartViableSemantic_img_of (e : Fin 13 ≃ Fin 13) {W : Fam}
    (h : smartViableSemantic W) : smartViableSemantic (img e W) := by
  rcases h with ⟨hcard, hcost, hdeg, hhor⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [card_img]
  · rwa [costF_img]
  · exact (degreePotentialOK_img_iff e W).mpr hdeg
  · exact (chromaticHorizonOK_img_iff e W).mpr hhor

theorem smartViableSemantic_img_iff (e : Fin 13 ≃ Fin 13) (W : Fam) :
    smartViableSemantic (img e W) ↔ smartViableSemantic W := by
  constructor
  · intro h
    have hback := smartViableSemantic_img_of e.symm h
    rw [img_symm_img] at hback
    exact hback
  · exact smartViableSemantic_img_of e

theorem forwardGeneratorViable_img_iff (e : Fin 13 ≃ Fin 13) (W : Fam) :
    ForwardGeneratorViable (img e W) ↔ ForwardGeneratorViable W := by
  constructor
  · intro h
    have hsmart := (smartViableSemantic_img_iff e W).mp h.1.1
    have hrep := (replicationCap5_img_iff e W).mp h.1.2.1
    have hk6 := (noPairwiseSix_img_iff e W).mp h.1.2.2
    have hconn := (insertionConnected_img_iff e W).mp h.2
    exact ⟨⟨hsmart, hrep, hk6⟩, hconn⟩
  · intro h
    have hsmart := (smartViableSemantic_img_iff e W).mpr h.1.1
    have hrep := (replicationCap5_img_iff e W).mpr h.1.2.1
    have hk6 := (noPairwiseSix_img_iff e W).mpr h.1.2.2
    have hconn := (insertionConnected_img_iff e W).mpr h.2
    exact ⟨⟨hsmart, hrep, hk6⟩, hconn⟩

#print axioms forwardGeneratorViable_img_iff


theorem childDisposition_transport_img {ι : Type*} (states : ι → Fam)
    (e : Fin 13 ≃ Fin 13) {W : Fam} {B : Finset (Fin 13)}
    (h : ChildDisposition ι states (insert (Finset.map e.toEmbedding B) (img e W))) :
    ChildDisposition ι states (insert B W) := by
  exact childDisposition_transport_of_viable_invariant states e
    (forwardGeneratorViable_img_iff e (insert B W)) h

#print axioms childDisposition_transport_img

#print axioms insertionConnected_img_of_insertionConnected
#print axioms insertionConnected_img_iff

end E19LowcliqueViableIso
