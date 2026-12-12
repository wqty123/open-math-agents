import PlaneSlotColoringGlue
import CycRawPlane32

namespace CycRawPlaneW
open BitplaneCyclicColoringCompute PlaneSlotColoringGlue CompletionMaskReconstructionMin


theorem cyclicBigPlaneOKOfRaw_true_iff (ones : Nat) (rawSlots : List (List Nat))
    (pd : List (List Nat)) (colors : List (List Nat)) :
    cyclicBigPlaneOKOfRaw ones rawSlots pd colors = true ↔
      permDigitsBadPlane ones pd = 0 ∧
      cyclicBigBadPlane ones
        (applyPermMaskPlanes rawSlots (permSelectPlanes ones pd)) colors = 0 := by
  unfold cyclicBigPlaneOKOfRaw cyclicBigPlaneOK
  rw [Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨beq_iff_eq.mp h.1, beq_iff_eq.mp h.2⟩
  · intro h
    exact ⟨beq_iff_eq.mpr h.1, beq_iff_eq.mpr h.2⟩

theorem planesOK_split :
    permDigitsBadPlane full permDigitPlanes = 0 ∧
      cyclicBigBadPlane full
        (applyPermMaskPlanes rawBigPlanes (permSelectPlanes full permDigitPlanes)) colorPlanes = 0 := by
  exact (cyclicBigPlaneOKOfRaw_true_iff full rawBigPlanes permDigitPlanes colorPlanes).mp planesOK

theorem lane0_semanticCompletion_properColoring :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ semanticPairCompletion (slotLineActiveFamily rawBigPlanes 0),
        ∀ b ∈ semanticPairCompletion (slotLineActiveFamily rawBigPlanes 0),
          a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  rcases planesOK_split with ⟨hp, hb⟩
  exact exists_coloring_rawSlotLineActiveFamily_of_planes (width:=32) (lane:=0)
    (by omega) rawBigPlanes permDigitPlanes colorPlanes rfl rfl hp hb

#print axioms lane0_semanticCompletion_properColoring

theorem allLanes_semanticCompletion_properColoring :
    ∀ lane < width,
      ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ semanticPairCompletion (slotLineActiveFamily rawBigPlanes lane),
          ∀ b ∈ semanticPairCompletion (slotLineActiveFamily rawBigPlanes lane),
            a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  intro lane hl
  rcases planesOK_split with ⟨hp, hb⟩
  exact exists_coloring_rawSlotLineActiveFamily_of_planes (width:=width) (lane:=lane)
    hl rawBigPlanes permDigitPlanes colorPlanes rfl rfl hp hb

#print axioms allLanes_semanticCompletion_properColoring

end CycRawPlaneW
