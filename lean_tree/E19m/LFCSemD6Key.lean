import E19m.LowcliqueForwardScanExecKeyTreeBridge
import E19m.LFCS13TKD6C0
import E19m.LFCS13TKD6C1
import E19m.LFCS13TKD6C2
import E19m.LFCS13TKD6C3
import E19m.LFCS13TKD6C4
import E19m.LFCS13TKD6C5
import E19m.LFCS13TKD6C6
import E19m.LFCS13TKD6C7
import E19m.LFCS13TKD6C8
import E19m.LFCS13TKD6C9
import E19m.LFCS13TKD6C10
import E19m.LFCS13TKD6C11
import E19m.LFCS13TKD6C12
import E19m.LFCS13TKD6C13
import E19m.LFCS13TKD6C14
import E19m.LFCS13TKD6C15
import E19m.LFCS13TKD6C16
import E19m.LFCS13TKD6C17
import E19m.LFCS13TKD6C18
import E19m.LFCS13TKD6C19
import E19m.LFCS13TKD6C20
import E19m.LFCS13TKD6C21
import E19m.LFCS13TKD6C22
import E19m.LFCS13TKD6C23
import E19m.LFCS13TKD6C24
import E19m.LFCS13TKD6C25
import E19m.LFCS13TKD6C26
import E19m.LFCS13TKD6C27
import E19m.LFCS13TKD6C28
import E19m.LFCS13TKD6C29
import E19m.LFCS13TKD6C30
import E19m.LFCS13TKD6C31
import E19m.LFCS13TKD6C32
import E19m.LFCS13TKD6C33
import E19m.LFCS13TKD6C34
import E19m.LFCS13TKD6C35
import E19m.LFCS13TKD6C36
import E19m.LFCS13TKD6C37
import E19m.LFCS13TKD6C38
import E19m.LFCS13TKD6C39
import E19m.LFCS13TKD6C40
import E19m.LFCS13TKD6C41
import E19m.LFCS13TKD6C42
import E19m.LFCS13TKD6C43
import E19m.LFCS13TKD6C44
import E19m.LFCS13TKD6C45
import E19m.LFCS13TKD6C46
import E19m.LFCS13TKD6C47
import E19m.LFCS13TKD6C48
import E19m.LFCS13TKD6C49
import E19m.LFCS13TKD6C50
import E19m.LFCS13TKD6C51
import E19m.LFCS13TKD6C52
import E19m.LFCS13TKD6C53
import E19m.LFCS13TKD6C54
import E19m.LFCS13TKD6C55
import E19m.LFCS13TKD6C56
import E19m.LFCS13TKD6C57
import E19m.LFCS13TKD6C58
import E19m.LFCS13TKD6C59
import E19m.LFCS13TKD6C60
import E19m.LFCS13TKD6C61

open Finset E19Atomic E19AtomicMask E19Sat E19E2E
open E19LowcliqueForwardFast2 E19LowcliqueForwardReflection E19LowcliqueForwardReplay
open E19LowcliqueForwardSemanticScanKeyTree E19LowcliqueKeyTree
open E19LowcliqueForwardScanExecKeyTreeBridge

namespace LFCSemD6Key

def scanState (dk : Nat × Nat) : Fam := stateOfMasks (unpackP dk.2 dk.1)

theorem repr_key (idx key : Nat) {targets : KeyTree}
    (_h : lookup targets idx = some key) :
    RepresentedState (Nat × Nat) scanState (stateOfMasks (unpackP key (6 + 1))) := by
  refine ⟨(6+1,key), Equiv.refl _, ?_⟩
  have himg : img (Equiv.refl (Fin 13)) (stateOfMasks (unpackP key (6 + 1))) =
      stateOfMasks (unpackP key (6 + 1)) := by
    rw [E19Sat.img]
    have hemb : (Equiv.refl (Fin 13)).toEmbedding = Function.Embedding.refl (Fin 13) := rfl
    rw [hemb]
    trans (stateOfMasks (unpackP key (6 + 1))).image id
    · apply Finset.image_congr
      intro x hx
      simp [Finset.map_refl]
    · exact Finset.image_id
  rw [himg]
  rfl

theorem wf_c0 : ∀ rowP ∈ LFCS13TKD6C0.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c0_dispositions :
    ∀ rowP ∈ LFCS13TKD6C0.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C0.rowPs LFCS13TKD6C0.streamRows LFCS13TKD6C0.s13_d6_rows_streamOK wf_c0

theorem wf_c1 : ∀ rowP ∈ LFCS13TKD6C1.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c1_dispositions :
    ∀ rowP ∈ LFCS13TKD6C1.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C1.rowPs LFCS13TKD6C1.streamRows LFCS13TKD6C1.s13_d6_rows_streamOK wf_c1

theorem wf_c2 : ∀ rowP ∈ LFCS13TKD6C2.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c2_dispositions :
    ∀ rowP ∈ LFCS13TKD6C2.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C2.rowPs LFCS13TKD6C2.streamRows LFCS13TKD6C2.s13_d6_rows_streamOK wf_c2

theorem wf_c3 : ∀ rowP ∈ LFCS13TKD6C3.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c3_dispositions :
    ∀ rowP ∈ LFCS13TKD6C3.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C3.rowPs LFCS13TKD6C3.streamRows LFCS13TKD6C3.s13_d6_rows_streamOK wf_c3

theorem wf_c4 : ∀ rowP ∈ LFCS13TKD6C4.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c4_dispositions :
    ∀ rowP ∈ LFCS13TKD6C4.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C4.rowPs LFCS13TKD6C4.streamRows LFCS13TKD6C4.s13_d6_rows_streamOK wf_c4

theorem wf_c5 : ∀ rowP ∈ LFCS13TKD6C5.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c5_dispositions :
    ∀ rowP ∈ LFCS13TKD6C5.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C5.rowPs LFCS13TKD6C5.streamRows LFCS13TKD6C5.s13_d6_rows_streamOK wf_c5

theorem wf_c6 : ∀ rowP ∈ LFCS13TKD6C6.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c6_dispositions :
    ∀ rowP ∈ LFCS13TKD6C6.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C6.rowPs LFCS13TKD6C6.streamRows LFCS13TKD6C6.s13_d6_rows_streamOK wf_c6

theorem wf_c7 : ∀ rowP ∈ LFCS13TKD6C7.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c7_dispositions :
    ∀ rowP ∈ LFCS13TKD6C7.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C7.rowPs LFCS13TKD6C7.streamRows LFCS13TKD6C7.s13_d6_rows_streamOK wf_c7

theorem wf_c8 : ∀ rowP ∈ LFCS13TKD6C8.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c8_dispositions :
    ∀ rowP ∈ LFCS13TKD6C8.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C8.rowPs LFCS13TKD6C8.streamRows LFCS13TKD6C8.s13_d6_rows_streamOK wf_c8

theorem wf_c9 : ∀ rowP ∈ LFCS13TKD6C9.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c9_dispositions :
    ∀ rowP ∈ LFCS13TKD6C9.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C9.rowPs LFCS13TKD6C9.streamRows LFCS13TKD6C9.s13_d6_rows_streamOK wf_c9

theorem wf_c10 : ∀ rowP ∈ LFCS13TKD6C10.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c10_dispositions :
    ∀ rowP ∈ LFCS13TKD6C10.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C10.rowPs LFCS13TKD6C10.streamRows LFCS13TKD6C10.s13_d6_rows_streamOK wf_c10

theorem wf_c11 : ∀ rowP ∈ LFCS13TKD6C11.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c11_dispositions :
    ∀ rowP ∈ LFCS13TKD6C11.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C11.rowPs LFCS13TKD6C11.streamRows LFCS13TKD6C11.s13_d6_rows_streamOK wf_c11

theorem wf_c12 : ∀ rowP ∈ LFCS13TKD6C12.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c12_dispositions :
    ∀ rowP ∈ LFCS13TKD6C12.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C12.rowPs LFCS13TKD6C12.streamRows LFCS13TKD6C12.s13_d6_rows_streamOK wf_c12

theorem wf_c13 : ∀ rowP ∈ LFCS13TKD6C13.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c13_dispositions :
    ∀ rowP ∈ LFCS13TKD6C13.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C13.rowPs LFCS13TKD6C13.streamRows LFCS13TKD6C13.s13_d6_rows_streamOK wf_c13

theorem wf_c14 : ∀ rowP ∈ LFCS13TKD6C14.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c14_dispositions :
    ∀ rowP ∈ LFCS13TKD6C14.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C14.rowPs LFCS13TKD6C14.streamRows LFCS13TKD6C14.s13_d6_rows_streamOK wf_c14

theorem wf_c15 : ∀ rowP ∈ LFCS13TKD6C15.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c15_dispositions :
    ∀ rowP ∈ LFCS13TKD6C15.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C15.rowPs LFCS13TKD6C15.streamRows LFCS13TKD6C15.s13_d6_rows_streamOK wf_c15

theorem wf_c16 : ∀ rowP ∈ LFCS13TKD6C16.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c16_dispositions :
    ∀ rowP ∈ LFCS13TKD6C16.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C16.rowPs LFCS13TKD6C16.streamRows LFCS13TKD6C16.s13_d6_rows_streamOK wf_c16

theorem wf_c17 : ∀ rowP ∈ LFCS13TKD6C17.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c17_dispositions :
    ∀ rowP ∈ LFCS13TKD6C17.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C17.rowPs LFCS13TKD6C17.streamRows LFCS13TKD6C17.s13_d6_rows_streamOK wf_c17

theorem wf_c18 : ∀ rowP ∈ LFCS13TKD6C18.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c18_dispositions :
    ∀ rowP ∈ LFCS13TKD6C18.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C18.rowPs LFCS13TKD6C18.streamRows LFCS13TKD6C18.s13_d6_rows_streamOK wf_c18

theorem wf_c19 : ∀ rowP ∈ LFCS13TKD6C19.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c19_dispositions :
    ∀ rowP ∈ LFCS13TKD6C19.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C19.rowPs LFCS13TKD6C19.streamRows LFCS13TKD6C19.s13_d6_rows_streamOK wf_c19

theorem wf_c20 : ∀ rowP ∈ LFCS13TKD6C20.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c20_dispositions :
    ∀ rowP ∈ LFCS13TKD6C20.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C20.rowPs LFCS13TKD6C20.streamRows LFCS13TKD6C20.s13_d6_rows_streamOK wf_c20

theorem wf_c21 : ∀ rowP ∈ LFCS13TKD6C21.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c21_dispositions :
    ∀ rowP ∈ LFCS13TKD6C21.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C21.rowPs LFCS13TKD6C21.streamRows LFCS13TKD6C21.s13_d6_rows_streamOK wf_c21

theorem wf_c22 : ∀ rowP ∈ LFCS13TKD6C22.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c22_dispositions :
    ∀ rowP ∈ LFCS13TKD6C22.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C22.rowPs LFCS13TKD6C22.streamRows LFCS13TKD6C22.s13_d6_rows_streamOK wf_c22

theorem wf_c23 : ∀ rowP ∈ LFCS13TKD6C23.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c23_dispositions :
    ∀ rowP ∈ LFCS13TKD6C23.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C23.rowPs LFCS13TKD6C23.streamRows LFCS13TKD6C23.s13_d6_rows_streamOK wf_c23

theorem wf_c24 : ∀ rowP ∈ LFCS13TKD6C24.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c24_dispositions :
    ∀ rowP ∈ LFCS13TKD6C24.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C24.rowPs LFCS13TKD6C24.streamRows LFCS13TKD6C24.s13_d6_rows_streamOK wf_c24

theorem wf_c25 : ∀ rowP ∈ LFCS13TKD6C25.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c25_dispositions :
    ∀ rowP ∈ LFCS13TKD6C25.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C25.rowPs LFCS13TKD6C25.streamRows LFCS13TKD6C25.s13_d6_rows_streamOK wf_c25

theorem wf_c26 : ∀ rowP ∈ LFCS13TKD6C26.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c26_dispositions :
    ∀ rowP ∈ LFCS13TKD6C26.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C26.rowPs LFCS13TKD6C26.streamRows LFCS13TKD6C26.s13_d6_rows_streamOK wf_c26

theorem wf_c27 : ∀ rowP ∈ LFCS13TKD6C27.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c27_dispositions :
    ∀ rowP ∈ LFCS13TKD6C27.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C27.rowPs LFCS13TKD6C27.streamRows LFCS13TKD6C27.s13_d6_rows_streamOK wf_c27

theorem wf_c28 : ∀ rowP ∈ LFCS13TKD6C28.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c28_dispositions :
    ∀ rowP ∈ LFCS13TKD6C28.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C28.rowPs LFCS13TKD6C28.streamRows LFCS13TKD6C28.s13_d6_rows_streamOK wf_c28

theorem wf_c29 : ∀ rowP ∈ LFCS13TKD6C29.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c29_dispositions :
    ∀ rowP ∈ LFCS13TKD6C29.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C29.rowPs LFCS13TKD6C29.streamRows LFCS13TKD6C29.s13_d6_rows_streamOK wf_c29

theorem wf_c30 : ∀ rowP ∈ LFCS13TKD6C30.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c30_dispositions :
    ∀ rowP ∈ LFCS13TKD6C30.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C30.rowPs LFCS13TKD6C30.streamRows LFCS13TKD6C30.s13_d6_rows_streamOK wf_c30

theorem wf_c31 : ∀ rowP ∈ LFCS13TKD6C31.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c31_dispositions :
    ∀ rowP ∈ LFCS13TKD6C31.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C31.rowPs LFCS13TKD6C31.streamRows LFCS13TKD6C31.s13_d6_rows_streamOK wf_c31

theorem wf_c32 : ∀ rowP ∈ LFCS13TKD6C32.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c32_dispositions :
    ∀ rowP ∈ LFCS13TKD6C32.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C32.rowPs LFCS13TKD6C32.streamRows LFCS13TKD6C32.s13_d6_rows_streamOK wf_c32

theorem wf_c33 : ∀ rowP ∈ LFCS13TKD6C33.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c33_dispositions :
    ∀ rowP ∈ LFCS13TKD6C33.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C33.rowPs LFCS13TKD6C33.streamRows LFCS13TKD6C33.s13_d6_rows_streamOK wf_c33

theorem wf_c34 : ∀ rowP ∈ LFCS13TKD6C34.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c34_dispositions :
    ∀ rowP ∈ LFCS13TKD6C34.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C34.rowPs LFCS13TKD6C34.streamRows LFCS13TKD6C34.s13_d6_rows_streamOK wf_c34

theorem wf_c35 : ∀ rowP ∈ LFCS13TKD6C35.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c35_dispositions :
    ∀ rowP ∈ LFCS13TKD6C35.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C35.rowPs LFCS13TKD6C35.streamRows LFCS13TKD6C35.s13_d6_rows_streamOK wf_c35

theorem wf_c36 : ∀ rowP ∈ LFCS13TKD6C36.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c36_dispositions :
    ∀ rowP ∈ LFCS13TKD6C36.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C36.rowPs LFCS13TKD6C36.streamRows LFCS13TKD6C36.s13_d6_rows_streamOK wf_c36

theorem wf_c37 : ∀ rowP ∈ LFCS13TKD6C37.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c37_dispositions :
    ∀ rowP ∈ LFCS13TKD6C37.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C37.rowPs LFCS13TKD6C37.streamRows LFCS13TKD6C37.s13_d6_rows_streamOK wf_c37

theorem wf_c38 : ∀ rowP ∈ LFCS13TKD6C38.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c38_dispositions :
    ∀ rowP ∈ LFCS13TKD6C38.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C38.rowPs LFCS13TKD6C38.streamRows LFCS13TKD6C38.s13_d6_rows_streamOK wf_c38

theorem wf_c39 : ∀ rowP ∈ LFCS13TKD6C39.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c39_dispositions :
    ∀ rowP ∈ LFCS13TKD6C39.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C39.rowPs LFCS13TKD6C39.streamRows LFCS13TKD6C39.s13_d6_rows_streamOK wf_c39

theorem wf_c40 : ∀ rowP ∈ LFCS13TKD6C40.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c40_dispositions :
    ∀ rowP ∈ LFCS13TKD6C40.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C40.rowPs LFCS13TKD6C40.streamRows LFCS13TKD6C40.s13_d6_rows_streamOK wf_c40

theorem wf_c41 : ∀ rowP ∈ LFCS13TKD6C41.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c41_dispositions :
    ∀ rowP ∈ LFCS13TKD6C41.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C41.rowPs LFCS13TKD6C41.streamRows LFCS13TKD6C41.s13_d6_rows_streamOK wf_c41

theorem wf_c42 : ∀ rowP ∈ LFCS13TKD6C42.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c42_dispositions :
    ∀ rowP ∈ LFCS13TKD6C42.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C42.rowPs LFCS13TKD6C42.streamRows LFCS13TKD6C42.s13_d6_rows_streamOK wf_c42

theorem wf_c43 : ∀ rowP ∈ LFCS13TKD6C43.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c43_dispositions :
    ∀ rowP ∈ LFCS13TKD6C43.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C43.rowPs LFCS13TKD6C43.streamRows LFCS13TKD6C43.s13_d6_rows_streamOK wf_c43

theorem wf_c44 : ∀ rowP ∈ LFCS13TKD6C44.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c44_dispositions :
    ∀ rowP ∈ LFCS13TKD6C44.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C44.rowPs LFCS13TKD6C44.streamRows LFCS13TKD6C44.s13_d6_rows_streamOK wf_c44

theorem wf_c45 : ∀ rowP ∈ LFCS13TKD6C45.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c45_dispositions :
    ∀ rowP ∈ LFCS13TKD6C45.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C45.rowPs LFCS13TKD6C45.streamRows LFCS13TKD6C45.s13_d6_rows_streamOK wf_c45

theorem wf_c46 : ∀ rowP ∈ LFCS13TKD6C46.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c46_dispositions :
    ∀ rowP ∈ LFCS13TKD6C46.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C46.rowPs LFCS13TKD6C46.streamRows LFCS13TKD6C46.s13_d6_rows_streamOK wf_c46

theorem wf_c47 : ∀ rowP ∈ LFCS13TKD6C47.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c47_dispositions :
    ∀ rowP ∈ LFCS13TKD6C47.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C47.rowPs LFCS13TKD6C47.streamRows LFCS13TKD6C47.s13_d6_rows_streamOK wf_c47

theorem wf_c48 : ∀ rowP ∈ LFCS13TKD6C48.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c48_dispositions :
    ∀ rowP ∈ LFCS13TKD6C48.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C48.rowPs LFCS13TKD6C48.streamRows LFCS13TKD6C48.s13_d6_rows_streamOK wf_c48

theorem wf_c49 : ∀ rowP ∈ LFCS13TKD6C49.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c49_dispositions :
    ∀ rowP ∈ LFCS13TKD6C49.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C49.rowPs LFCS13TKD6C49.streamRows LFCS13TKD6C49.s13_d6_rows_streamOK wf_c49

theorem wf_c50 : ∀ rowP ∈ LFCS13TKD6C50.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c50_dispositions :
    ∀ rowP ∈ LFCS13TKD6C50.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C50.rowPs LFCS13TKD6C50.streamRows LFCS13TKD6C50.s13_d6_rows_streamOK wf_c50

theorem wf_c51 : ∀ rowP ∈ LFCS13TKD6C51.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c51_dispositions :
    ∀ rowP ∈ LFCS13TKD6C51.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C51.rowPs LFCS13TKD6C51.streamRows LFCS13TKD6C51.s13_d6_rows_streamOK wf_c51

theorem wf_c52 : ∀ rowP ∈ LFCS13TKD6C52.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c52_dispositions :
    ∀ rowP ∈ LFCS13TKD6C52.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C52.rowPs LFCS13TKD6C52.streamRows LFCS13TKD6C52.s13_d6_rows_streamOK wf_c52

theorem wf_c53 : ∀ rowP ∈ LFCS13TKD6C53.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c53_dispositions :
    ∀ rowP ∈ LFCS13TKD6C53.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C53.rowPs LFCS13TKD6C53.streamRows LFCS13TKD6C53.s13_d6_rows_streamOK wf_c53

theorem wf_c54 : ∀ rowP ∈ LFCS13TKD6C54.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c54_dispositions :
    ∀ rowP ∈ LFCS13TKD6C54.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C54.rowPs LFCS13TKD6C54.streamRows LFCS13TKD6C54.s13_d6_rows_streamOK wf_c54

theorem wf_c55 : ∀ rowP ∈ LFCS13TKD6C55.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c55_dispositions :
    ∀ rowP ∈ LFCS13TKD6C55.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C55.rowPs LFCS13TKD6C55.streamRows LFCS13TKD6C55.s13_d6_rows_streamOK wf_c55

theorem wf_c56 : ∀ rowP ∈ LFCS13TKD6C56.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c56_dispositions :
    ∀ rowP ∈ LFCS13TKD6C56.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C56.rowPs LFCS13TKD6C56.streamRows LFCS13TKD6C56.s13_d6_rows_streamOK wf_c56

theorem wf_c57 : ∀ rowP ∈ LFCS13TKD6C57.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c57_dispositions :
    ∀ rowP ∈ LFCS13TKD6C57.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C57.rowPs LFCS13TKD6C57.streamRows LFCS13TKD6C57.s13_d6_rows_streamOK wf_c57

theorem wf_c58 : ∀ rowP ∈ LFCS13TKD6C58.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c58_dispositions :
    ∀ rowP ∈ LFCS13TKD6C58.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C58.rowPs LFCS13TKD6C58.streamRows LFCS13TKD6C58.s13_d6_rows_streamOK wf_c58

theorem wf_c59 : ∀ rowP ∈ LFCS13TKD6C59.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c59_dispositions :
    ∀ rowP ∈ LFCS13TKD6C59.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C59.rowPs LFCS13TKD6C59.streamRows LFCS13TKD6C59.s13_d6_rows_streamOK wf_c59

theorem wf_c60 : ∀ rowP ∈ LFCS13TKD6C60.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c60_dispositions :
    ∀ rowP ∈ LFCS13TKD6C60.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C60.rowPs LFCS13TKD6C60.streamRows LFCS13TKD6C60.s13_d6_rows_streamOK wf_c60

theorem wf_c61 : ∀ rowP ∈ LFCS13TKD6C61.rowPs, wfBlocks (unpackP rowP 6) = true := by
  decide +kernel

theorem d6c61_dispositions :
    ∀ rowP ∈ LFCS13TKD6C61.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 6) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 6 LFCS13KCatD6.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD6C61.rowPs LFCS13TKD6C61.streamRows LFCS13TKD6C61.s13_d6_rows_streamOK wf_c61

#print axioms d6c0_dispositions

end LFCSemD6Key
