import E19m.LFCSem1PilotV5

open E19BS E19Sat E19E2E E19LowcliqueForwardFast2 E19LowcliqueForwardSemanticScan E19LowcliqueForwardReflection E19LowcliqueForwardReplay
open LFCSem1V5

namespace LFCSem1Endpoint

def cat1 : RowCatalog := catalogOfRows parentTargetsD1

theorem cat1_represents : ∀ row ∈ parentTargetsD1,
    RepresentedState Nat cat1.states (stateOfMasks row) := by
  intro row h
  exact representedState_of_mem_catalogOfRows parentTargetsD1 h

theorem no_terminal_represented : ∀ row ∈ terminalTargetsD1,
    RepresentedState Nat cat1.states (stateOfMasks row) := by
  intro row h
  simp [terminalTargetsD1] at h

theorem row0_stream_accepted :
    (checkRowCertMasks parentTargetsD1 terminalTargetsD1 0 0 2 streamSemD1).1 = true := by
  have h := sem_depth1_streamOK
  change (checkRowsCertMasks parentTargetsD1 terminalTargetsD1 0 2 [0] streamSemD1).1 = true at h
  unfold checkRowsCertMasks at h
  rcases hcr : checkRowCertMasks parentTargetsD1 terminalTargetsD1 0 0 2 streamSemD1 with ⟨ok, s1⟩
  rw [hcr] at h
  cases ok with
  | false => simp at h
  | true => rfl

/-- Kernel-checked depth-one transition no-omission: every geometrically legal addition
to the empty root has a catalogued positive isomorphism target, or explicit semantic
evidence that the child cannot lie on a critical forward-completion path. -/
theorem depth1_root_transition_no_omission
    {B : Finset (Fin 13)} (hlegal : Legal (∅ : Fam) B) :
    ChildDisposition Nat cat1.states (insert B (∅ : Fam)) := by
  have hstate : stateOfMasks (unpackP 0 0) = img (Equiv.refl (Fin 13)) (∅ : Fam) := by
    rfl
  exact childDisposition_of_checkRowCertMasks cat1.states cat1_represents no_terminal_represented
    0 0 2 row0_stream_accepted rfl hstate hlegal

#print axioms depth1_root_transition_no_omission

end LFCSem1Endpoint
