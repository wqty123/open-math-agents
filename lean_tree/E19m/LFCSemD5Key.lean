import E19m.LowcliqueForwardScanExecKeyTreeBridge
import E19m.LFCS13TKD5C0
import E19m.LFCS13TKD5C1
import E19m.LFCS13TKD5C2
import E19m.LFCS13TKD5C3
import E19m.LFCS13TKD5C4
import E19m.LFCS13TKD5C5
import E19m.LFCS13TKD5C6
import E19m.LFCS13TKD5C7
import E19m.LFCS13TKD5C8
import E19m.LFCS13TKD5C9
import E19m.LFCS13TKD5C10
import E19m.LFCS13TKD5C11
import E19m.LFCS13TKD5C12
import E19m.LFCS13TKD5C13
import E19m.LFCS13TKD5C14
import E19m.LFCS13TKD5C15

open Finset E19Atomic E19AtomicMask E19Sat E19E2E
open E19LowcliqueForwardFast2 E19LowcliqueForwardReflection E19LowcliqueForwardReplay
open E19LowcliqueForwardSemanticScanKeyTree E19LowcliqueKeyTree
open E19LowcliqueForwardScanExecKeyTreeBridge

namespace LFCSemD5Key

def scanState (dk : Nat × Nat) : Fam := stateOfMasks (unpackP dk.2 dk.1)

theorem repr_key (idx key : Nat) {targets : KeyTree}
    (_h : lookup targets idx = some key) :
    RepresentedState (Nat × Nat) scanState (stateOfMasks (unpackP key (5 + 1))) := by
  refine ⟨(5+1,key), Equiv.refl _, ?_⟩
  have himg : img (Equiv.refl (Fin 13)) (stateOfMasks (unpackP key (5 + 1))) =
      stateOfMasks (unpackP key (5 + 1)) := by
    rw [E19Sat.img]
    have hemb : (Equiv.refl (Fin 13)).toEmbedding = Function.Embedding.refl (Fin 13) := rfl
    rw [hemb]
    trans (stateOfMasks (unpackP key (5 + 1))).image id
    · apply Finset.image_congr
      intro x hx
      simp [Finset.map_refl]
    · exact Finset.image_id
  rw [himg]
  rfl

theorem wf_c0 : ∀ rowP ∈ LFCS13TKD5C0.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c0_dispositions :
    ∀ rowP ∈ LFCS13TKD5C0.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C0.rowPs LFCS13TKD5C0.streamRows LFCS13TKD5C0.s13_d5_rows_streamOK wf_c0

theorem wf_c1 : ∀ rowP ∈ LFCS13TKD5C1.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c1_dispositions :
    ∀ rowP ∈ LFCS13TKD5C1.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C1.rowPs LFCS13TKD5C1.streamRows LFCS13TKD5C1.s13_d5_rows_streamOK wf_c1

theorem wf_c2 : ∀ rowP ∈ LFCS13TKD5C2.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c2_dispositions :
    ∀ rowP ∈ LFCS13TKD5C2.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C2.rowPs LFCS13TKD5C2.streamRows LFCS13TKD5C2.s13_d5_rows_streamOK wf_c2

theorem wf_c3 : ∀ rowP ∈ LFCS13TKD5C3.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c3_dispositions :
    ∀ rowP ∈ LFCS13TKD5C3.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C3.rowPs LFCS13TKD5C3.streamRows LFCS13TKD5C3.s13_d5_rows_streamOK wf_c3

theorem wf_c4 : ∀ rowP ∈ LFCS13TKD5C4.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c4_dispositions :
    ∀ rowP ∈ LFCS13TKD5C4.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C4.rowPs LFCS13TKD5C4.streamRows LFCS13TKD5C4.s13_d5_rows_streamOK wf_c4

theorem wf_c5 : ∀ rowP ∈ LFCS13TKD5C5.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c5_dispositions :
    ∀ rowP ∈ LFCS13TKD5C5.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C5.rowPs LFCS13TKD5C5.streamRows LFCS13TKD5C5.s13_d5_rows_streamOK wf_c5

theorem wf_c6 : ∀ rowP ∈ LFCS13TKD5C6.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c6_dispositions :
    ∀ rowP ∈ LFCS13TKD5C6.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C6.rowPs LFCS13TKD5C6.streamRows LFCS13TKD5C6.s13_d5_rows_streamOK wf_c6

theorem wf_c7 : ∀ rowP ∈ LFCS13TKD5C7.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c7_dispositions :
    ∀ rowP ∈ LFCS13TKD5C7.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C7.rowPs LFCS13TKD5C7.streamRows LFCS13TKD5C7.s13_d5_rows_streamOK wf_c7

theorem wf_c8 : ∀ rowP ∈ LFCS13TKD5C8.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c8_dispositions :
    ∀ rowP ∈ LFCS13TKD5C8.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C8.rowPs LFCS13TKD5C8.streamRows LFCS13TKD5C8.s13_d5_rows_streamOK wf_c8

theorem wf_c9 : ∀ rowP ∈ LFCS13TKD5C9.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c9_dispositions :
    ∀ rowP ∈ LFCS13TKD5C9.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C9.rowPs LFCS13TKD5C9.streamRows LFCS13TKD5C9.s13_d5_rows_streamOK wf_c9

theorem wf_c10 : ∀ rowP ∈ LFCS13TKD5C10.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c10_dispositions :
    ∀ rowP ∈ LFCS13TKD5C10.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C10.rowPs LFCS13TKD5C10.streamRows LFCS13TKD5C10.s13_d5_rows_streamOK wf_c10

theorem wf_c11 : ∀ rowP ∈ LFCS13TKD5C11.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c11_dispositions :
    ∀ rowP ∈ LFCS13TKD5C11.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C11.rowPs LFCS13TKD5C11.streamRows LFCS13TKD5C11.s13_d5_rows_streamOK wf_c11

theorem wf_c12 : ∀ rowP ∈ LFCS13TKD5C12.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c12_dispositions :
    ∀ rowP ∈ LFCS13TKD5C12.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C12.rowPs LFCS13TKD5C12.streamRows LFCS13TKD5C12.s13_d5_rows_streamOK wf_c12

theorem wf_c13 : ∀ rowP ∈ LFCS13TKD5C13.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c13_dispositions :
    ∀ rowP ∈ LFCS13TKD5C13.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C13.rowPs LFCS13TKD5C13.streamRows LFCS13TKD5C13.s13_d5_rows_streamOK wf_c13

theorem wf_c14 : ∀ rowP ∈ LFCS13TKD5C14.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c14_dispositions :
    ∀ rowP ∈ LFCS13TKD5C14.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C14.rowPs LFCS13TKD5C14.streamRows LFCS13TKD5C14.s13_d5_rows_streamOK wf_c14

theorem wf_c15 : ∀ rowP ∈ LFCS13TKD5C15.rowPs, wfBlocks (unpackP rowP 5) = true := by
  decide +kernel

theorem d5c15_dispositions :
    ∀ rowP ∈ LFCS13TKD5C15.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 5) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 5 LFCS13KCatD5.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD5C15.rowPs LFCS13TKD5C15.streamRows LFCS13TKD5C15.s13_d5_rows_streamOK wf_c15

#print axioms d5c0_dispositions

end LFCSemD5Key
