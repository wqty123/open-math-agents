import E19m.LowcliqueForwardScanExecKeyTreeBridge
import E19m.LFCS13TKD10C0

open Finset E19Atomic E19AtomicMask E19Sat E19E2E
open E19LowcliqueForwardFast2 E19LowcliqueForwardReflection E19LowcliqueForwardReplay
open E19LowcliqueForwardSemanticScanKeyTree E19LowcliqueKeyTree
open E19LowcliqueForwardScanExecKeyTreeBridge

namespace LFCSemD10C0Key

def scanState (dk : Nat × Nat) : Fam := stateOfMasks (unpackP dk.2 dk.1)

theorem repr_key (depth idx key : Nat) {targets : KeyTree}
    (h : lookup targets idx = some key) :
    RepresentedState (Nat × Nat) scanState (stateOfMasks (unpackP key (depth + 1))) := by
  refine ⟨(depth+1,key), Equiv.refl _, ?_⟩
  have himg : img (Equiv.refl (Fin 13)) (stateOfMasks (unpackP key (depth + 1))) =
      stateOfMasks (unpackP key (depth + 1)) := by
    rw [E19Sat.img]
    have hemb : (Equiv.refl (Fin 13)).toEmbedding = Function.Embedding.refl (Fin 13) := rfl
    rw [hemb]
    trans (stateOfMasks (unpackP key (depth + 1))).image id
    · apply Finset.image_congr
      intro x hx
      simp [Finset.map_refl]
    · exact Finset.image_id
  rw [himg]
  rfl

theorem wf_rows : ∀ rowP ∈ LFCS13TKD10C0.rowPs, wfBlocks (unpackP rowP 10) = true := by
  decide +kernel

theorem d10c0_dispositions :
    ∀ rowP ∈ LFCS13TKD10C0.rowPs, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP 10) = img e W → Legal W B →
      ChildDisposition (Nat × Nat) scanState (insert B W) := by
  exact childDispositions_of_checkRowsCertExecKeyTreeR scanState 10 LFCS13KCatD10.targetBits
    (fun idx key h => repr_key 10 idx key h)
    (fun idx key h => repr_key 10 idx key h)
    LFCS13TKD10C0.rowPs LFCS13TKD10C0.streamRows LFCS13TKD10C0.s13_d10_rows_streamOK wf_rows

#print axioms d10c0_dispositions

end LFCSemD10C0Key
