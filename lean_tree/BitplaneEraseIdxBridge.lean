import BitplaneLaneGeometry
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup

namespace BitplaneEraseIdxBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 SizeInterListModel SizeInterMaximality

/-- Index-excluding pairwise intersection planes reflect exactly the semantic
`interCountList` of the selected line.  This is the kernel-friendly form: no lane-wise
subtraction or borrow chain is needed. -/
theorem countVal_interPlanesExcludingIdx_eq_interCountList
    (lineVertexPlanes : List (List Nat)) (i : Fin lineVertexPlanes.length) (lane : Nat)
    (hnd : (lineVertexPlanes.map fun lv => laneLine lv lane).Nodup) :
    countVal (interPlanesExcludingIdx lineVertexPlanes i) lane =
      interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
        ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) := by
  let lines := lineVertexPlanes.map fun lv => laneLine lv lane
  have hi : i.val < lines.length := by
    simpa [lines] using i.isLt
  have hcount := countVal_interPlanesFor_eq_intersectsCount
    (lineVertexPlanes.eraseIdx i.val) (lineVertexPlanes[i]) lane
  have hmaperase : (lines.eraseIdx i.val) = (lineVertexPlanes.eraseIdx i.val).map (fun lv => laneLine lv lane) := by
    rw [List.eraseIdx_map]
  have hmem : lines[i] ∈ lines := by
    exact List.getElem_mem hi
  have herasecnt := intersectsCount_erase_eq_interCountList lines lines[i] hmem hnd
  have heraseidx : lines.erase lines[i] = lines.eraseIdx i.val :=
    List.Nodup.erase_getElem hnd i.val hi
  have hselected : lines[i] = laneLine (lineVertexPlanes[i]) lane := by
    exact List.getElem_map _
  change countVal (interPlanesExcludingIdx lineVertexPlanes i) lane =
    interCountList lines lines[i]
  rw [← herasecnt]
  rw [heraseidx, hmaperase]
  rw [hselected]
  exact hcount

/-- 4-bit packed base vector for index-excluding intersection planes is exactly the
semantic line intersection count at each lane. -/
theorem baseVec_interPlanesExcludingIdx_eq_interCountList
    (lineVertexPlanes : List (List Nat)) (i : Fin lineVertexPlanes.length) (lane : Nat)
    (hlen : lineVertexPlanes.length ≤ 15)
    (hnd : (lineVertexPlanes.map fun lv => laneLine lv lane).Nodup) :
    val4 (baseVecOfInters (interPlanesExcludingIdx lineVertexPlanes i)) lane =
      interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
        ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) := by
  have hlenp : (interPlanesExcludingIdx lineVertexPlanes i).length ≤ 15 := by
    unfold interPlanesExcludingIdx
    rw [List.length_map, List.length_eraseIdx]
    have hi := i.isLt
    simp [hi]
    omega
  rw [baseVecOfInters_correct _ lane hlenp]
  exact countVal_interPlanesExcludingIdx_eq_interCountList lineVertexPlanes i lane hnd

#print axioms baseVec_interPlanesExcludingIdx_eq_interCountList

#print axioms countVal_interPlanesExcludingIdx_eq_interCountList

end BitplaneEraseIdxBridge
