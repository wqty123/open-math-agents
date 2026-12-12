import E19m.LowcliqueForwardScanExecKeyTreeBridge
import E19m.LFCS13TKD10C0
import E19m.LFCS13TKD10C1
import E19m.LFCS13TKD10C2
import E19m.LFCS13TKD10C3
import E19m.LFCS13TKD10C4
import E19m.LFCS13TKD10C5
import E19m.LFCS13TKD10C6
import E19m.LFCS13TKD10C7
import E19m.LFCS13TKD10C8
import E19m.LFCS13TKD10C9
import E19m.LFCS13TKD10C10
import E19m.LFCS13TKD10C11
import E19m.LFCS13TKD10C12
import E19m.LFCS13TKD10C13
import E19m.LFCS13TKD10C14
import E19m.LFCS13TKD10C15
import E19m.LFCS13TKD10C16
import E19m.LFCS13TKD10C17
import E19m.LFCS13TKD10C18
import E19m.LFCS13TKD10C19
import E19m.LFCS13TKD10C20
import E19m.LFCS13TKD10C21
import E19m.LFCS13TKD10C22
import E19m.LFCS13TKD10C23
import E19m.LFCS13TKD10C24
import E19m.LFCS13TKD10C25
import E19m.LFCS13TKD10C26
import E19m.LFCS13TKD10C27
import E19m.LFCS13TKD10C28
import E19m.LFCS13TKD10C29
import E19m.LFCS13TKD10C30
import E19m.LFCS13TKD10C31
import E19m.LFCS13TKD10C32
import E19m.LFCS13TKD10C33
import E19m.LFCS13TKD10C34
import E19m.LFCS13TKD10C35
import E19m.LFCS13TKD10C36
import E19m.LFCS13TKD10C37

open Finset E19Atomic E19AtomicMask E19Sat E19E2E
open E19LowcliqueForwardFast2 E19LowcliqueForwardReflection E19LowcliqueForwardReplay
open E19LowcliqueForwardSemanticScanKeyTree E19LowcliqueKeyTree
open E19LowcliqueForwardScanExecKeyTreeBridge

namespace LFCSemD10Key

def scanState (dk : Nat × Nat) : Fam := stateOfMasks (unpackP dk.2 dk.1)

theorem repr_key (idx key : Nat) {targets : KeyTree}
    (_h : lookup targets idx = some key) :
    RepresentedState (Nat × Nat) scanState (stateOfMasks (unpackP key (10 + 1))) := by
  refine ⟨(10+1,key), Equiv.refl _, ?_⟩
  have himg : img (Equiv.refl (Fin 13)) (stateOfMasks (unpackP key (10 + 1))) =
      stateOfMasks (unpackP key (10 + 1)) := by
    rw [E19Sat.img]
    have hemb : (Equiv.refl (Fin 13)).toEmbedding = Function.Embedding.refl (Fin 13) := rfl
    rw [hemb]
    trans (stateOfMasks (unpackP key (10 + 1))).image id
    · apply Finset.image_congr
      intro x hx
      simp [Finset.map_refl]
    · exact Finset.image_id
  rw [himg]
  rfl

theorem wf_c0 : ∀ rowP ∈ LFCS13TKD10C0.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c0_dispositions :
    ∀ rowP ∈ LFCS13TKD10C0.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C0.rowPs LFCS13TKD10C0.streamRows LFCS13TKD10C0.s13_d10_rows_streamOK wf_c0

theorem wf_c1 : ∀ rowP ∈ LFCS13TKD10C1.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c1_dispositions :
    ∀ rowP ∈ LFCS13TKD10C1.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C1.rowPs LFCS13TKD10C1.streamRows LFCS13TKD10C1.s13_d10_rows_streamOK wf_c1

theorem wf_c2 : ∀ rowP ∈ LFCS13TKD10C2.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c2_dispositions :
    ∀ rowP ∈ LFCS13TKD10C2.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C2.rowPs LFCS13TKD10C2.streamRows LFCS13TKD10C2.s13_d10_rows_streamOK wf_c2

theorem wf_c3 : ∀ rowP ∈ LFCS13TKD10C3.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c3_dispositions :
    ∀ rowP ∈ LFCS13TKD10C3.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C3.rowPs LFCS13TKD10C3.streamRows LFCS13TKD10C3.s13_d10_rows_streamOK wf_c3

theorem wf_c4 : ∀ rowP ∈ LFCS13TKD10C4.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c4_dispositions :
    ∀ rowP ∈ LFCS13TKD10C4.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C4.rowPs LFCS13TKD10C4.streamRows LFCS13TKD10C4.s13_d10_rows_streamOK wf_c4

theorem wf_c5 : ∀ rowP ∈ LFCS13TKD10C5.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c5_dispositions :
    ∀ rowP ∈ LFCS13TKD10C5.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C5.rowPs LFCS13TKD10C5.streamRows LFCS13TKD10C5.s13_d10_rows_streamOK wf_c5

theorem wf_c6 : ∀ rowP ∈ LFCS13TKD10C6.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c6_dispositions :
    ∀ rowP ∈ LFCS13TKD10C6.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C6.rowPs LFCS13TKD10C6.streamRows LFCS13TKD10C6.s13_d10_rows_streamOK wf_c6

theorem wf_c7 : ∀ rowP ∈ LFCS13TKD10C7.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c7_dispositions :
    ∀ rowP ∈ LFCS13TKD10C7.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C7.rowPs LFCS13TKD10C7.streamRows LFCS13TKD10C7.s13_d10_rows_streamOK wf_c7

theorem wf_c8 : ∀ rowP ∈ LFCS13TKD10C8.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c8_dispositions :
    ∀ rowP ∈ LFCS13TKD10C8.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C8.rowPs LFCS13TKD10C8.streamRows LFCS13TKD10C8.s13_d10_rows_streamOK wf_c8

theorem wf_c9 : ∀ rowP ∈ LFCS13TKD10C9.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c9_dispositions :
    ∀ rowP ∈ LFCS13TKD10C9.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C9.rowPs LFCS13TKD10C9.streamRows LFCS13TKD10C9.s13_d10_rows_streamOK wf_c9

theorem wf_c10 : ∀ rowP ∈ LFCS13TKD10C10.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c10_dispositions :
    ∀ rowP ∈ LFCS13TKD10C10.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C10.rowPs LFCS13TKD10C10.streamRows LFCS13TKD10C10.s13_d10_rows_streamOK wf_c10

theorem wf_c11 : ∀ rowP ∈ LFCS13TKD10C11.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c11_dispositions :
    ∀ rowP ∈ LFCS13TKD10C11.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C11.rowPs LFCS13TKD10C11.streamRows LFCS13TKD10C11.s13_d10_rows_streamOK wf_c11

theorem wf_c12 : ∀ rowP ∈ LFCS13TKD10C12.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c12_dispositions :
    ∀ rowP ∈ LFCS13TKD10C12.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C12.rowPs LFCS13TKD10C12.streamRows LFCS13TKD10C12.s13_d10_rows_streamOK wf_c12

theorem wf_c13 : ∀ rowP ∈ LFCS13TKD10C13.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c13_dispositions :
    ∀ rowP ∈ LFCS13TKD10C13.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C13.rowPs LFCS13TKD10C13.streamRows LFCS13TKD10C13.s13_d10_rows_streamOK wf_c13

theorem wf_c14 : ∀ rowP ∈ LFCS13TKD10C14.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c14_dispositions :
    ∀ rowP ∈ LFCS13TKD10C14.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C14.rowPs LFCS13TKD10C14.streamRows LFCS13TKD10C14.s13_d10_rows_streamOK wf_c14

theorem wf_c15 : ∀ rowP ∈ LFCS13TKD10C15.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c15_dispositions :
    ∀ rowP ∈ LFCS13TKD10C15.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C15.rowPs LFCS13TKD10C15.streamRows LFCS13TKD10C15.s13_d10_rows_streamOK wf_c15

theorem wf_c16 : ∀ rowP ∈ LFCS13TKD10C16.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c16_dispositions :
    ∀ rowP ∈ LFCS13TKD10C16.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C16.rowPs LFCS13TKD10C16.streamRows LFCS13TKD10C16.s13_d10_rows_streamOK wf_c16

theorem wf_c17 : ∀ rowP ∈ LFCS13TKD10C17.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c17_dispositions :
    ∀ rowP ∈ LFCS13TKD10C17.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C17.rowPs LFCS13TKD10C17.streamRows LFCS13TKD10C17.s13_d10_rows_streamOK wf_c17

theorem wf_c18 : ∀ rowP ∈ LFCS13TKD10C18.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c18_dispositions :
    ∀ rowP ∈ LFCS13TKD10C18.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C18.rowPs LFCS13TKD10C18.streamRows LFCS13TKD10C18.s13_d10_rows_streamOK wf_c18

theorem wf_c19 : ∀ rowP ∈ LFCS13TKD10C19.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c19_dispositions :
    ∀ rowP ∈ LFCS13TKD10C19.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C19.rowPs LFCS13TKD10C19.streamRows LFCS13TKD10C19.s13_d10_rows_streamOK wf_c19

theorem wf_c20 : ∀ rowP ∈ LFCS13TKD10C20.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c20_dispositions :
    ∀ rowP ∈ LFCS13TKD10C20.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C20.rowPs LFCS13TKD10C20.streamRows LFCS13TKD10C20.s13_d10_rows_streamOK wf_c20

theorem wf_c21 : ∀ rowP ∈ LFCS13TKD10C21.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c21_dispositions :
    ∀ rowP ∈ LFCS13TKD10C21.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C21.rowPs LFCS13TKD10C21.streamRows LFCS13TKD10C21.s13_d10_rows_streamOK wf_c21

theorem wf_c22 : ∀ rowP ∈ LFCS13TKD10C22.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c22_dispositions :
    ∀ rowP ∈ LFCS13TKD10C22.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C22.rowPs LFCS13TKD10C22.streamRows LFCS13TKD10C22.s13_d10_rows_streamOK wf_c22

theorem wf_c23 : ∀ rowP ∈ LFCS13TKD10C23.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c23_dispositions :
    ∀ rowP ∈ LFCS13TKD10C23.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C23.rowPs LFCS13TKD10C23.streamRows LFCS13TKD10C23.s13_d10_rows_streamOK wf_c23

theorem wf_c24 : ∀ rowP ∈ LFCS13TKD10C24.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c24_dispositions :
    ∀ rowP ∈ LFCS13TKD10C24.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C24.rowPs LFCS13TKD10C24.streamRows LFCS13TKD10C24.s13_d10_rows_streamOK wf_c24

theorem wf_c25 : ∀ rowP ∈ LFCS13TKD10C25.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c25_dispositions :
    ∀ rowP ∈ LFCS13TKD10C25.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C25.rowPs LFCS13TKD10C25.streamRows LFCS13TKD10C25.s13_d10_rows_streamOK wf_c25

theorem wf_c26 : ∀ rowP ∈ LFCS13TKD10C26.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c26_dispositions :
    ∀ rowP ∈ LFCS13TKD10C26.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C26.rowPs LFCS13TKD10C26.streamRows LFCS13TKD10C26.s13_d10_rows_streamOK wf_c26

theorem wf_c27 : ∀ rowP ∈ LFCS13TKD10C27.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c27_dispositions :
    ∀ rowP ∈ LFCS13TKD10C27.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C27.rowPs LFCS13TKD10C27.streamRows LFCS13TKD10C27.s13_d10_rows_streamOK wf_c27

theorem wf_c28 : ∀ rowP ∈ LFCS13TKD10C28.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c28_dispositions :
    ∀ rowP ∈ LFCS13TKD10C28.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C28.rowPs LFCS13TKD10C28.streamRows LFCS13TKD10C28.s13_d10_rows_streamOK wf_c28

theorem wf_c29 : ∀ rowP ∈ LFCS13TKD10C29.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c29_dispositions :
    ∀ rowP ∈ LFCS13TKD10C29.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C29.rowPs LFCS13TKD10C29.streamRows LFCS13TKD10C29.s13_d10_rows_streamOK wf_c29

theorem wf_c30 : ∀ rowP ∈ LFCS13TKD10C30.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c30_dispositions :
    ∀ rowP ∈ LFCS13TKD10C30.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C30.rowPs LFCS13TKD10C30.streamRows LFCS13TKD10C30.s13_d10_rows_streamOK wf_c30

theorem wf_c31 : ∀ rowP ∈ LFCS13TKD10C31.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c31_dispositions :
    ∀ rowP ∈ LFCS13TKD10C31.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C31.rowPs LFCS13TKD10C31.streamRows LFCS13TKD10C31.s13_d10_rows_streamOK wf_c31

theorem wf_c32 : ∀ rowP ∈ LFCS13TKD10C32.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c32_dispositions :
    ∀ rowP ∈ LFCS13TKD10C32.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C32.rowPs LFCS13TKD10C32.streamRows LFCS13TKD10C32.s13_d10_rows_streamOK wf_c32

theorem wf_c33 : ∀ rowP ∈ LFCS13TKD10C33.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c33_dispositions :
    ∀ rowP ∈ LFCS13TKD10C33.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C33.rowPs LFCS13TKD10C33.streamRows LFCS13TKD10C33.s13_d10_rows_streamOK wf_c33

theorem wf_c34 : ∀ rowP ∈ LFCS13TKD10C34.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c34_dispositions :
    ∀ rowP ∈ LFCS13TKD10C34.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C34.rowPs LFCS13TKD10C34.streamRows LFCS13TKD10C34.s13_d10_rows_streamOK wf_c34

theorem wf_c35 : ∀ rowP ∈ LFCS13TKD10C35.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c35_dispositions :
    ∀ rowP ∈ LFCS13TKD10C35.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C35.rowPs LFCS13TKD10C35.streamRows LFCS13TKD10C35.s13_d10_rows_streamOK wf_c35

theorem wf_c36 : ∀ rowP ∈ LFCS13TKD10C36.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c36_dispositions :
    ∀ rowP ∈ LFCS13TKD10C36.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C36.rowPs LFCS13TKD10C36.streamRows LFCS13TKD10C36.s13_d10_rows_streamOK wf_c36

theorem wf_c37 : ∀ rowP ∈ LFCS13TKD10C37.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c37_dispositions :
    ∀ rowP ∈ LFCS13TKD10C37.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD10C37.rowPs LFCS13TKD10C37.streamRows LFCS13TKD10C37.s13_d10_rows_streamOK wf_c37

#print axioms d10c0_dispositions

end LFCSemD10Key
