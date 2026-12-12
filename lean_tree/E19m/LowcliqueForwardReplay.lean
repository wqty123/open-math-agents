import E19m.LowcliqueForwardEvidence

/-!
# Abstract replay/catalog skeleton for lowclique forward no-omission

A catalog implementation only has to expose, for each stored index, the list row whose
semantic state it represents.  The lookup may be a finite kernel data structure; the
soundness theorem here is independent of that implementation.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E
open E19LowcliqueForwardReflection E19LowcliqueListEvidence E19LowcliqueForwardEvidence

namespace E19LowcliqueForwardReplay

structure RowCatalog where
  ι : Type
  states : ι → Fam
  targetRow : ι → Option (List Nat)
  targetRow_sound : ∀ i row, targetRow i = some row → states i = stateOfMasks row

structure ChildEvent (ι : Type) where
  parent : List Nat
  cand : Nat
  target : Option ι
  evidence : ChildEvidence

theorem img_refl (X : Fam) : img (Equiv.refl (Fin 13)) X = X := by
  ext A
  simp [img]

theorem representedState_of_stateEq {ι : Type*} (states : ι → Fam) (i : ι) {X : Fam}
    (h : states i = X) : RepresentedState ι states X := by
  refine ⟨i, Equiv.refl _, ?_⟩
  rw [h]
  exact (img_refl X).symm

def eventTargetRow (cat : RowCatalog) (target : Option cat.ι) : Option (List Nat) :=
  target.bind cat.targetRow

def childEventOK (cat : RowCatalog) (e : ChildEvent cat.ι) : Bool :=
  wfBlocks (e.cand :: e.parent) &&
    childEvidenceOK e.parent e.cand (eventTargetRow cat e.target) e.evidence

theorem childEventOK_sound (cat : RowCatalog) (e : ChildEvent cat.ι)
    (h : childEventOK cat e = true) :
    ChildDisposition cat.ι cat.states
      (insert (decode 13 e.cand) (stateOfMasks e.parent)) := by
  classical
  simp only [childEventOK, Bool.and_eq_true] at h
  obtain ⟨hwf, hev⟩ := h
  apply childDisposition_of_evidenceOK cat.states hwf _ hev
  intro child htarget
  unfold eventTargetRow at htarget
  cases ht : e.target with
  | none =>
      rw [ht] at htarget
      contradiction
  | some ti =>
      rw [ht] at htarget
      have hlookup : cat.targetRow ti = some child := htarget
      exact representedState_of_stateEq cat.states ti (cat.targetRow_sound ti child hlookup)


theorem img_insert (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13)) :
    insert (Finset.map e.toEmbedding B) (img e W) = img e (insert B W) := by
  ext A
  simp [img]

theorem representedState_of_image_child {ι : Type*} (states : ι → Fam)
    (e : Fin 13 ≃ Fin 13) {W : Fam} {B : Finset (Fin 13)}
    (h : RepresentedState ι states (insert (Finset.map e.toEmbedding B) (img e W))) :
    RepresentedState ι states (insert B W) := by
  rw [img_insert] at h
  rcases h with ⟨i, e0, hi⟩
  refine ⟨i, e.trans e0, ?_⟩
  rw [hi, img_trans]

theorem childDisposition_transport_of_viable_invariant {ι : Type*} (states : ι → Fam)
    (e : Fin 13 ≃ Fin 13) {W : Fam} {B : Finset (Fin 13)}
    (hvinv : ForwardGeneratorViable (img e (insert B W)) ↔
      ForwardGeneratorViable (insert B W))
    (h : ChildDisposition ι states (insert (Finset.map e.toEmbedding B) (img e W))) :
    ChildDisposition ι states (insert B W) := by
  rw [img_insert] at h
  rcases h with hrep | hnot
  · left
    rcases hrep with ⟨i, e0, hi⟩
    refine ⟨i, e.trans e0, ?_⟩
    rw [hi, img_trans]
  · right
    intro hv
    exact hnot (hvinv.mpr hv)

#print axioms childDisposition_transport_of_viable_invariant

#print axioms childEventOK_sound

end E19LowcliqueForwardReplay
