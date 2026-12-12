import BitplaneFixedColoringReflection

namespace BitplaneFixedColoringReflection

open E19Split E19AtomicMask

theorem encode_laneLineC_getD_of_laneMasks_eq
    {objs : List (List Nat)} {blocks : List Nat} {lane : Nat}
    (h : (objs.map fun pl => encode (laneLineC pl lane)) = blocks) :
    ∀ i, i < blocks.length →
      encode (laneLineC (objs.getD i []) lane) = blocks.getD i 0 := by
  intro i hi
  have hlen : objs.length = blocks.length := by
    rw [← h, List.length_map]
  have hi0 : i < objs.length := by omega
  rw [List.getD_eq_getElem objs [] hi0, List.getD_eq_getElem blocks 0 hi]
  rw [← h]
  simp

theorem maskLaneAlignmentOK_fixedObjectPlanes_of_bigSlots
    {width lane : Nat} {bigSlots : List (List Nat)} {large : List Nat}
    (hlane : lane < width)
    (hbig : laneMasksOfPlanes bigSlots lane = padLargeSlots large) :
    maskLaneAlignmentOK (fixedObjectPlanes (fullMask width) bigSlots)
      (fixedCompletionSlots large) lane = true := by
  rw [maskLaneAlignmentOK, List.all_eq_true]
  intro i hi
  exact decide_eq_true (encode_laneLineC_getD_of_laneMasks_eq
    (laneMasks_fixedObjectPlanes_eq_fixedCompletionSlots hlane hbig) i (List.mem_range.mp hi))

#print axioms maskLaneAlignmentOK_fixedObjectPlanes_of_bigSlots
#print axioms encode_laneLineC_getD_of_laneMasks_eq

end BitplaneFixedColoringReflection
