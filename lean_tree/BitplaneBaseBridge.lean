import BitplaneLaneGeometry

namespace BitplaneBaseBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 SizeInterListModel SizeInterMaximality

/-- Inclusive pairwise-intersection bitplanes count the selected line itself.  For a
self-intersecting line in a nodup list, semantic `interCountList` is therefore exactly
the reflected inclusive count minus one. -/
theorem interCountList_eq_baseVec_sub_one_of_inclusive
    (lineVertexPlanes : List (List Nat)) (lv : List Nat) (lane : Nat)
    (hlen : lineVertexPlanes.length ≤ 15)
    (hmem : laneLine lv lane ∈ lineVertexPlanes.map fun lv2 => laneLine lv2 lane)
    (hnd : (lineVertexPlanes.map fun lv2 => laneLine lv2 lane).Nodup)
    (hself : Intersects (laneLine lv lane) (laneLine lv lane)) :
    interCountList (lineVertexPlanes.map fun lv2 => laneLine lv2 lane) (laneLine lv lane) =
      val4 (baseVecOfInters (interPlanesFor lineVertexPlanes lv)) lane - 1 := by
  let lines := lineVertexPlanes.map fun lv2 => laneLine lv2 lane
  let L := laneLine lv lane
  have hlenp : (interPlanesFor lineVertexPlanes lv).length ≤ 15 := by
    simpa [interPlanesFor] using hlen
  have hbase := baseVecOfInters_correct (interPlanesFor lineVertexPlanes lv) lane hlenp
  have hcount := countVal_interPlanesFor_eq_intersectsCount lineVertexPlanes lv lane
  have hselfadd := intersectsCountList_eq_interCountList_add_self lines L hmem hnd
  have hselfL : Intersects L L := hself
  have hselfif : (if Intersects L L then 1 else 0) = 1 := by simp [hselfL]
  have hincl : val4 (baseVecOfInters (interPlanesFor lineVertexPlanes lv)) lane =
      intersectsCountList lines L := by
    rw [hbase]
    exact hcount
  change interCountList lines L =
    val4 (baseVecOfInters (interPlanesFor lineVertexPlanes lv)) lane - 1
  omega

#print axioms interCountList_eq_baseVec_sub_one_of_inclusive

end BitplaneBaseBridge
