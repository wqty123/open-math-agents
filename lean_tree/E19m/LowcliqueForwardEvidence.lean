import E19m.LowcliqueListEvidence
import E19m.LowcliqueChildEvidence

/-!
# Semantic child evidence for lowclique forward no-omission

This module unifies the proved list-level evidence validators into the exact
completion-relative disposition interface.  Positive iso evidence is target-relative;
the replay checker supplies the target row and separately proves that the target state is
represented.  Negative color checker completeness is never used.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E
open E19LowcliqueForwardReflection E19LowcliqueListEvidence

namespace E19LowcliqueForwardEvidence

/-- Validate one child-disposition evidence object.  `target` is the replay/catalog row
for positive iso evidence.  The child itself is the insertion row `cand :: parent`. -/
def childEvidenceOK (parent : List Nat) (cand : Nat) (target : Option (List Nat)) :
    ChildEvidence → Bool
  | .rep v => repBreachOK (cand :: parent) v
  | .k6 bs => k6BreachOK (cand :: parent) bs
  | .conn inside => connBreachOK (cand :: parent) inside
  | .degree i => degBreachOK (cand :: parent) (costL (cand :: parent)) i
  | .lowColor groups => lowColorBreachOK (cand :: parent) (costL (cand :: parent)) groups
  | .iso w =>
    match target with
    | some child => isoRowOK w cand parent child
    | none => false

theorem stateOfMasks_cons (cand : Nat) (parent : List Nat) :
    stateOfMasks (cand :: parent) = insert (decode 13 cand) (stateOfMasks parent) := by
  simp [stateOfMasks]

theorem img_trans (e e0 : Fin 13 ≃ Fin 13) (X : Fam) :
    img e0 (img e X) = img (e.trans e0) X := by
  ext A
  simp [img, Finset.image_image, Finset.map_map]

theorem childDisposition_of_evidenceOK {ι : Type*} (states : ι → Fam)
    {parent : List Nat} {cand : Nat} {target : Option (List Nat)}
    {ev : ChildEvidence}
    (hqwf : wfBlocks (cand :: parent) = true)
    (htarget : ∀ child, target = some child →
      RepresentedState ι states (stateOfMasks child))
    (h : childEvidenceOK parent cand target ev = true) :
    ChildDisposition ι states (insert (decode 13 cand) (stateOfMasks parent)) := by
  classical
  cases ev with
  | rep v =>
      rw [← stateOfMasks_cons]
      right
      exact repBreachOK_not_forwardViable_wf hqwf h
  | k6 bs =>
      rw [← stateOfMasks_cons]
      right
      exact k6BreachOK_not_forwardViable_wf hqwf h
  | conn inside =>
      rw [← stateOfMasks_cons]
      right
      exact connBreachOK_not_forwardViable_wf hqwf h
  | degree i =>
      rw [← stateOfMasks_cons]
      right
      exact degBreachOK_not_forwardViable_wf hqwf h
  | lowColor groups =>
      rw [← stateOfMasks_cons]
      right
      exact lowColorBreachOK_not_forwardViable_wf hqwf h
  | iso w =>
      cases target with
      | none => contradiction
      | some child =>
          have hrep := htarget child rfl
          have hiso := isoRowOK_sound (w := w) (added := cand) (parent := parent) (child := child) h
          rcases hiso with ⟨e, heq⟩
          rcases hrep with ⟨i, e0, hstate⟩
          left
          refine ⟨i, e.trans e0, ?_⟩
          rw [hstate, heq, img_trans]

#print axioms childDisposition_of_evidenceOK

end E19LowcliqueForwardEvidence
