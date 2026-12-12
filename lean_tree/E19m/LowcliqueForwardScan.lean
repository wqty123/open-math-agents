import E19m.LowcliqueViableIso

/-!
# Scan-coverage interface for lowclique forward no-omission

This isolates the implementation-specific part of forward completeness: for every represented
parent state and every legal insertion, the finite scan must produce one accepted child event.
Once that finite scan property is supplied, generic transport gives the semantic step-closure.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E
open E19LowcliqueForwardReflection E19LowcliqueListEvidence E19LowcliqueForwardEvidence
open E19LowcliqueForwardReplay E19LowcliqueViableIso

namespace E19LowcliqueForwardScan

/-- A finite scan event covers insertion `B` of `W` in representative coordinates. -/
def ScanEventCovers (cat : RowCatalog) (i : cat.ι) (e : Fin 13 ≃ Fin 13)
    (_W : Fam) (B : Finset (Fin 13)) : Prop :=
  ∃ row ev, cat.targetRow i = some row ∧
    ev.parent = row ∧
    ev.cand = encode (Finset.map e.toEmbedding B) ∧
    childEventOK cat ev = true

/-- Scan-coverage at represented states implies arbitrary-coordinate child dispositions. -/
theorem childDisposition_of_scanEventCovers (cat : RowCatalog)
    {i : cat.ι} {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : cat.states i = img e W)
    (hscan : ScanEventCovers cat i e W B) :
    ChildDisposition cat.ι cat.states (insert B W) := by
  classical
  rcases hscan with ⟨row, ev, hrow, hparent, hcand, hok⟩
  have hsound := childEventOK_sound cat ev hok
  have hparentState : stateOfMasks ev.parent = img e W := by
    have hcat : cat.states i = stateOfMasks row := cat.targetRow_sound i row hrow
    rw [hparent, ← hcat]
    exact hstate
  rw [hcand, decode_encode, hparentState] at hsound
  exact childDisposition_transport_img cat.states e hsound


theorem stateOfMasks_eq_image_decode (row : List Nat) :
    stateOfMasks row = row.toFinset.image (decode 13) := by
  ext A
  simp [stateOfMasks]

/-- Semantic legality always lands in the finite candidate scan list in representative coordinates. -/
theorem encode_map_mem_candList_of_legal {row : List Nat} (hwf : wfBlocks row = true)
    {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : stateOfMasks row = img e W)
    (hlegal : Legal W B) :
    encode (Finset.map e.toEmbedding B) ∈ candList row := by
  have hlegalimg : Legal (img e W) (B.map e.toEmbedding) := legal_img hlegal
  have hlegalrow : Legal (row.toFinset.image (decode 13)) (B.map e.toEmbedding) := by
    rwa [← stateOfMasks_eq_image_decode row, hstate]
  exact mem_candList (legalBits_of_legal hwf hlegalrow)

#print axioms encode_map_mem_candList_of_legal

/-- The implementation obligation needed from the generated finite scan/catalog data. -/
def ForwardScanComplete (cat : RowCatalog)
    (L : Fam → Finset (Fin 13) → Prop) : Prop :=
  ∀ i (e : Fin 13 ≃ Fin 13) W B,
    cat.states i = img e W → L W B → B ∉ W →
    ScanEventCovers cat i e W B

/-- Any accepted complete scan yields completion-relative forward step closure. -/
theorem forwardCompletionStepClosed_of_forwardScanComplete (cat : RowCatalog)
    {L : Fam → Finset (Fin 13) → Prop}
    (hscan : ForwardScanComplete cat L) :
    ForwardCompletionStepClosed cat.ι cat.states L := by
  apply forwardCompletionStepClosed_of_childDispositions cat.states
  intro i e W B hstate hlegal hnot
  exact childDisposition_of_scanEventCovers cat hstate (hscan i e W B hstate hlegal hnot)

#print axioms childDisposition_of_scanEventCovers
#print axioms forwardCompletionStepClosed_of_forwardScanComplete

end E19LowcliqueForwardScan
