import E19m.LowcliqueForwardScanExecKeyTreeBridge
import E19m.LFCS13TKD2C0

open Finset E19Atomic E19AtomicMask E19Sat E19E2E
open E19LowcliqueForwardFast2 E19LowcliqueForwardReflection E19LowcliqueForwardReplay
open E19LowcliqueForwardSemanticScanKeyTree E19LowcliqueKeyTree
open E19LowcliqueForwardScanExecKeyTreeBridge

namespace LFCSemD2Key

def scanState (dk : Nat × Nat) : Fam := stateOfMasks (unpackP dk.2 dk.1)

theorem repr_key (idx key : Nat) {targets : KeyTree}
    (_h : lookup targets idx = some key) :
    RepresentedState (Nat × Nat) scanState (stateOfMasks (unpackP key (2 + 1))) := by
  refine ⟨(2+1,key), Equiv.refl _, ?_⟩
  have himg : img (Equiv.refl (Fin 13)) (stateOfMasks (unpackP key (2 + 1))) =
      stateOfMasks (unpackP key (2 + 1)) := by
    rw [E19Sat.img]
    have hemb : (Equiv.refl (Fin 13)).toEmbedding = Function.Embedding.refl (Fin 13) := rfl
    rw [hemb]
    trans (stateOfMasks (unpackP key (2 + 1))).image id
    · apply Finset.image_congr
      intro x hx
      simp [Finset.map_refl]
    · exact Finset.image_id
  rw [himg]
  rfl

theorem wf_c0 : ∀ rowP ∈ LFCS13TKD2C0.rowPs, wfBlocks (unpackP rowP 2) = true := by
  decide +kernel

theorem d2c0_dispositions :
    ∀ rowP ∈ LFCS13TKD2C0.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 2) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 2 LFCS13KCatD2.targetBits
    (fun idx key h => repr_key idx key h)
    (fun idx key h => repr_key idx key h)
    LFCS13TKD2C0.rowPs LFCS13TKD2C0.streamRows LFCS13TKD2C0.s13_d2_rows_streamOK wf_c0

#print axioms d2c0_dispositions

end LFCSemD2Key
