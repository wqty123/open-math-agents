import PlaneSlotColoringGlue
import CycRawPlane512

namespace CycRawPlaneW
open BitplaneFixedColoringReflection PlaneSlotColoringGlue CompletionMaskReconstructionMin E19AtomicMask

theorem row0_extract_eq :
    (rawBigPlanes.map fun lv => extractMask13 lv 0) = [7,56,73,448,1537,6145,0,0,0,0,0] := by
  decide +kernel

theorem row0_activeFamily_eq_extracted_row :
    slotLineActiveFamily rawBigPlanes 0 =
      (((rawBigPlanes.map fun lv => extractMask13 lv 0).filter fun m => m ≠ 0).toFinset.image (decode 13)) := by
  rw [slotLineActiveFamily_eq_nonzeroLaneMasks_image_decode]
  rw [laneMasksOfPlanes_eq_extract]

theorem row0_activeFamily_eq_row0_pure :
    slotLineActiveFamily rawBigPlanes 0 =
      ([7,56,73,448,1537,6145].toFinset.image (decode 13)) := by
  rw [row0_activeFamily_eq_extracted_row]
  rw [row0_extract_eq]
  rfl

#print axioms row0_activeFamily_eq_row0_pure
end CycRawPlaneW
