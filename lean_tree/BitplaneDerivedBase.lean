import BitplaneDerivedMax

namespace BitplaneDerivedBase

open BitplaneCount4 BitplaneScanLogic BitplaneLaneGeometry SizeInterListModel

/-- Kernel-computable per-row intersection planes in the exact order used by the
semantic `interPlanesExcludingIdx` bridge. -/
def rowInterPlanes (rows : List (List Nat)) (i : Nat) : List Nat :=
  (rows.eraseIdx i).map fun lv2 =>
    lineInterPlane (rows.getD i []) lv2 (List.range 13)

def rowBaseVec (rows : List (List Nat)) (i : Nat) : Vec4 :=
  count4 (rowInterPlanes rows i)

def baseVecs (rows : List (List Nat)) : List Vec4 :=
  (List.range rows.length).map fun i => rowBaseVec rows i

def baseVecOfRow (rows : List (List Nat)) (lv : List Nat) : Vec4 :=
  (baseVecs rows).getD (rows.idxOf lv) zero4

theorem rowInterPlanes_eq_interPlanesExcludingIdx
    (rows : List (List Nat)) (i : Fin rows.length) :
    rowInterPlanes rows i.val = interPlanesExcludingIdx rows i := by
  unfold rowInterPlanes interPlanesExcludingIdx
  rw [List.getD_eq_getElem rows [] i.isLt]
  rfl

/-- The internally derived base-count function has exactly the semantic line
intersection count required by the uniform scan bridge. -/
theorem basecorrect_derived (rows : List (List Nat)) (lane : Nat)
    (hlen : rows.length ≤ 15)
    (hnd : (rows.map fun lv => laneLine lv lane).Nodup) :
    ∀ lv ∈ rows,
      val4 (baseVecOfRow rows lv) lane =
        interCountList (rows.map fun lv2 => laneLine lv2 lane) (laneLine lv lane) := by
  intro lv hlv
  let i := rows.idxOf lv
  have hi : i < rows.length := (List.idxOf_lt_length_iff).mpr hlv
  have hgetrow : rows[i] = lv := List.getElem_idxOf hi
  have hlenbs : i < (baseVecs rows).length := by
    simp [baseVecs, i, hi]
  have hgetbase : (baseVecs rows).getD i zero4 = rowBaseVec rows i := by
    rw [List.getD_eq_getElem _ _ hlenbs]
    simp [baseVecs, i, hi]
  change val4 ((baseVecs rows).getD i zero4) lane = _
  rw [hgetbase]
  rw [rowBaseVec, rowInterPlanes_eq_interPlanesExcludingIdx rows ⟨i, hi⟩]
  let fi : Fin rows.length := ⟨i, hi⟩
  let lines := rows.map fun lv2 => laneLine lv2 lane
  have hgetrowfin : rows[fi] = lv := hgetrow
  have hfiLines : fi.val < lines.length := by
    simpa [lines, fi] using hi
  have hselected : (lines[fi]'hfiLines) = laneLine (rows[fi]) lane := List.getElem_map _
  rw [hgetrowfin] at hselected
  have hmain := BitplaneEraseIdxBridge.baseVec_interPlanesExcludingIdx_eq_interCountList
    rows fi lane hlen hnd
  change val4 (baseVecOfInters (interPlanesExcludingIdx rows fi)) lane =
    interCountList lines (lines[fi]'hfiLines) at hmain
  rw [hselected] at hmain
  exact hmain

#print axioms rowInterPlanes_eq_interPlanesExcludingIdx
#print axioms basecorrect_derived

end BitplaneDerivedBase
