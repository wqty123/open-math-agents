import PlaneSlotColoringGlue
import E19m.Mod
import CycRawPlane6144CompressedStoredIface

open CompletionMaskReconstructionMin

set_option maxRecDepth 10000000 in
theorem test_allLanes_semanticCompletion_properColoring :
    ∀ lane < CycRawPlaneW.width,
      ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ semanticPairCompletion (PlaneSlotColoringGlue.slotLineActiveFamily CycRawPlaneW.rawBigPlanes lane),
          ∀ b ∈ semanticPairCompletion (PlaneSlotColoringGlue.slotLineActiveFamily CycRawPlaneW.rawBigPlanes lane),
            a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  intro lane hl
  have hp : BitplaneCyclicColoringCompute.permDigitsBadPlane CycRawPlaneW.full CycRawPlaneW.permDigitPlanesCompressed = 0 := by
    have h := CycRawPlaneW.planesOK
    unfold BitplaneCyclicColoringCompute.cyclicBigPlaneOKOfRaw BitplaneCyclicColoringCompute.cyclicBigPlaneOK at h
    rw [Bool.and_eq_true] at h
    exact beq_iff_eq.mp h.1
  have hb : BitplaneCyclicColoringCompute.cyclicBigBadPlane CycRawPlaneW.full
      (BitplaneCyclicColoringCompute.applyPermMaskPlanes CycRawPlaneW.rawBigPlanes (BitplaneCyclicColoringCompute.permSelectPlanes CycRawPlaneW.full CycRawPlaneW.permDigitPlanesCompressed)) CycRawPlaneW.colorPlanes = 0 := by
    have h := CycRawPlaneW.planesOK
    unfold BitplaneCyclicColoringCompute.cyclicBigPlaneOKOfRaw BitplaneCyclicColoringCompute.cyclicBigPlaneOK at h
    rw [Bool.and_eq_true] at h
    exact beq_iff_eq.mp h.2
  exact PlaneSlotColoringGlue.exists_coloring_rawSlotLineActiveFamily_of_planes (width:=CycRawPlaneW.width) (lane:=lane)
    hl CycRawPlaneW.rawBigPlanes CycRawPlaneW.permDigitPlanesCompressed CycRawPlaneW.colorPlanes rfl rfl hp hb

#print axioms test_allLanes_semanticCompletion_properColoring
