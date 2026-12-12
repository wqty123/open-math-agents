import E19m.LFCExecD2R0Test
import E19m.LowcliqueForwardScanExecBridge

open E19BS E19Sat E19E2E E19LowcliqueForwardFast2 E19LowcliqueForwardSemanticScan E19LowcliqueForwardReflection E19LowcliqueForwardReplay
open E19LowcliqueForwardScanExec E19LowcliqueForwardScanExecBridge

namespace LFCExecD2Endpoint

def cat2r0 : RowCatalog := catalogOfRows LFCSemD2R0Exec.parentTargetsD2

theorem cat2r0_represents : ∀ row ∈ LFCSemD2R0Exec.parentTargetsD2,
    RepresentedState Nat cat2r0.states (stateOfMasks row) := by
  intro row h
  exact representedState_of_mem_catalogOfRows LFCSemD2R0Exec.parentTargetsD2 h

theorem no_terminal2r0_represented : ∀ row ∈ LFCSemD2R0Exec.terminalTargetsD2,
    RepresentedState Nat cat2r0.states (stateOfMasks row) := by
  intro row h
  simp [LFCSemD2R0Exec.terminalTargetsD2] at h

theorem depth2_row7_transition_no_omission_exec
    {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : stateOfMasks [7] = img e W) (hlegal : Legal W B) :
    ChildDisposition Nat cat2r0.states (insert B W) := by
  have hwf : wfBlocks (unpackP 7 1) = true := by decide +kernel
  exact childDisposition_of_checkRowCertExecR cat2r0.states cat2r0_represents no_terminal2r0_represented
    7 1 3 LFCSemD2R0Exec.exec_d2_row0_streamOK hwf hstate hlegal

#print axioms depth2_row7_transition_no_omission_exec

end LFCExecD2Endpoint
