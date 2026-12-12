import E19m.LFCSemD2R0
import E19m.LFCSemD2R1

open E19BS E19Sat E19E2E E19LowcliqueForwardFast2 E19LowcliqueForwardSemanticScan E19LowcliqueForwardReflection E19LowcliqueForwardReplay

namespace LFCSemD2Endpoint

def cat2r0 : RowCatalog := catalogOfRows LFCSemD2R0.parentTargetsD2
def cat2r1 : RowCatalog := catalogOfRows LFCSemD2R1.parentTargetsD2

theorem cat2r0_represents : ∀ row ∈ LFCSemD2R0.parentTargetsD2,
    RepresentedState Nat cat2r0.states (stateOfMasks row) := by
  intro row h
  exact representedState_of_mem_catalogOfRows LFCSemD2R0.parentTargetsD2 h

theorem cat2r1_represents : ∀ row ∈ LFCSemD2R1.parentTargetsD2,
    RepresentedState Nat cat2r1.states (stateOfMasks row) := by
  intro row h
  exact representedState_of_mem_catalogOfRows LFCSemD2R1.parentTargetsD2 h

theorem no_terminal2r0_represented : ∀ row ∈ LFCSemD2R0.terminalTargetsD2,
    RepresentedState Nat cat2r0.states (stateOfMasks row) := by
  intro row h
  simp [LFCSemD2R0.terminalTargetsD2] at h

theorem no_terminal2r1_represented : ∀ row ∈ LFCSemD2R1.terminalTargetsD2,
    RepresentedState Nat cat2r1.states (stateOfMasks row) := by
  intro row h
  simp [LFCSemD2R1.terminalTargetsD2] at h

theorem depth2_row7_transition_no_omission
    {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : stateOfMasks [7] = img e W) (hlegal : Legal W B) :
    ChildDisposition Nat cat2r0.states (insert B W) := by
  have hwf : wfBlocks (unpackP 7 1) = true := by decide +kernel
  exact childDisposition_of_checkRowCertMasks cat2r0.states cat2r0_represents no_terminal2r0_represented
    7 1 3 LFCSemD2R0.sem_d2_row0_streamOK hwf hstate hlegal

theorem depth2_row15_transition_no_omission
    {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : stateOfMasks [15] = img e W) (hlegal : Legal W B) :
    ChildDisposition Nat cat2r1.states (insert B W) := by
  have hwf : wfBlocks (unpackP 15 1) = true := by decide +kernel
  exact childDisposition_of_checkRowCertMasks cat2r1.states cat2r1_represents no_terminal2r1_represented
    15 1 3 LFCSemD2R1.sem_d2_row1_streamOK hwf hstate hlegal

#print axioms depth2_row7_transition_no_omission
#print axioms depth2_row15_transition_no_omission

end LFCSemD2Endpoint
