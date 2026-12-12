import PlaneSlotColoringGlue
import E19m.Mod
import CycRawPlane6144Compressed


namespace CycRawPlaneWGreedy
open BitplaneCyclicColoringCompute PlaneSlotColoringGlue CompletionMaskReconstructionMin

theorem cyclicBigPlaneOKOfRawGreedy_true_iff (ones : Nat) (rawSlots : List (List Nat))
    (pd : List (List Nat)) :
    cyclicBigPlaneOKOfRawGreedy ones rawSlots pd = true ↔
      permDigitsBadPlane ones pd = 0 ∧
      cyclicBigBadPlane ones
        (applyPermMaskPlanes rawSlots (permSelectPlanes ones pd))
        (greedyColorPlanes ones (applyPermMaskPlanes rawSlots (permSelectPlanes ones pd))) = 0 := by
  unfold cyclicBigPlaneOKOfRawGreedy cyclicBigPlaneOK
  rw [Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨beq_iff_eq.mp h.1, beq_iff_eq.mp h.2⟩
  · intro h
    exact ⟨beq_iff_eq.mpr h.1, beq_iff_eq.mpr h.2⟩

theorem greedyPlanesOK : cyclicBigPlaneOKOfRawGreedy CycRawPlaneW.full CycRawPlaneW.rawBigPlanes CycRawPlaneW.permDigitPlanesCompressed = true := CycRawPlaneW.planesOKGreedy

theorem planesOK_split :
    permDigitsBadPlane CycRawPlaneW.full CycRawPlaneW.permDigitPlanesCompressed = 0 ∧
      cyclicBigBadPlane CycRawPlaneW.full
        (applyPermMaskPlanes CycRawPlaneW.rawBigPlanes (permSelectPlanes CycRawPlaneW.full CycRawPlaneW.permDigitPlanesCompressed))
        (greedyColorPlanes CycRawPlaneW.full (applyPermMaskPlanes CycRawPlaneW.rawBigPlanes (permSelectPlanes CycRawPlaneW.full CycRawPlaneW.permDigitPlanesCompressed))) = 0 := by
  exact (cyclicBigPlaneOKOfRawGreedy_true_iff CycRawPlaneW.full CycRawPlaneW.rawBigPlanes CycRawPlaneW.permDigitPlanesCompressed).mp greedyPlanesOK

set_option maxRecDepth 10000000 in
theorem allLanes_semanticCompletion_properColoring :
    ∀ lane < CycRawPlaneW.width,
      ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ semanticPairCompletion (slotLineActiveFamily CycRawPlaneW.rawBigPlanes lane),
          ∀ b ∈ semanticPairCompletion (slotLineActiveFamily CycRawPlaneW.rawBigPlanes lane),
            a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  intro lane hl
  rcases planesOK_split with ⟨hp, hb⟩
  let transSlots := applyPermMaskPlanes CycRawPlaneW.rawBigPlanes (permSelectPlanes CycRawPlaneW.full CycRawPlaneW.permDigitPlanesCompressed)
  have hb' : cyclicBigBadPlane CycRawPlaneW.full transSlots (greedyColorPlanes CycRawPlaneW.full transSlots) = 0 := hb
  have hlen : (greedyColorPlanes CycRawPlaneW.full transSlots).length = CycRawPlaneW.rawBigPlanes.length := by
    rw [length_greedyColorPlanes]
    exact (length_applyPermMaskPlanes CycRawPlaneW.rawBigPlanes (permSelectPlanes CycRawPlaneW.full CycRawPlaneW.permDigitPlanesCompressed)).symm
  exact exists_coloring_rawSlotLineActiveFamily_of_planes (width:=CycRawPlaneW.width) (lane:=lane)
    hl CycRawPlaneW.rawBigPlanes CycRawPlaneW.permDigitPlanesCompressed
    (greedyColorPlanes CycRawPlaneW.full transSlots) rfl hlen hp hb'

#print axioms allLanes_semanticCompletion_properColoring

end CycRawPlaneWGreedy
