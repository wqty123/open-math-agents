import BitplaneDerivedBase
import BitplaneUniformScanBridge

namespace BitplaneDerivedUniformScan

open BitplaneDerivedBase BitplaneDerivedMax BitplaneCount4 BitplaneCompare4
open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanLogic SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

/-- Derived maximum vector for one batch of plane rows. -/
def mbDerived (full : Nat) (rows : List (List Nat)) : Vec4 :=
  max4List full (baseVecs rows)

/-- Derived argmax plane for one row of the batch. -/
def amDerived (full : Nat) (rows : List (List Nat)) (lv : List Nat) : Nat :=
  eq4 full (baseVecOfRow rows lv) (mbDerived full rows)

theorem baseVecOfRow_mem_baseVecs (rows : List (List Nat)) {lv : List Nat}
    (hlv : lv ∈ rows) : baseVecOfRow rows lv ∈ baseVecs rows := by
  let i := rows.idxOf lv
  have hi : i < rows.length := (List.idxOf_lt_length_iff).mpr hlv
  have hlenbs : i < (baseVecs rows).length := by
    simp [baseVecs, i, hi]
  have hgetbase : baseVecOfRow rows lv = (baseVecs rows)[i]'hlenbs := by
    unfold baseVecOfRow
    rw [List.getD_eq_getElem _ _ hlenbs]
  rw [hgetbase]
  exact List.getElem_mem hlenbs

/-- Maximum consistency is completely derived from the batch rows; it is not a
trusted input witness. -/
theorem maxLineConsistent_amDerived {width lane : Nat} (hl : lane < width)
    (rows : List (List Nat)) {lv : List Nat} (hlv : lv ∈ rows) :
    maxLineConsistent (baseVecOfRow rows lv)
      (mbDerived (fullMask width) rows)
      (amDerived (fullMask width) rows lv) lane := by
  unfold mbDerived amDerived
  exact maxLineConsistent_derived hl (baseVecs rows)
    (baseVecOfRow_mem_baseVecs rows hlv)

/-- Uniform-size scan integration with internally derived base counts, maximum,
and argmax planes.  The only remaining batch-level validation inputs are the
full-coverage equality and the actual scan-pass bit. -/
theorem LaneInput.scanInsertionOK_of_derivedUniformScan_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13))
    (hxnotFinset : x ∉ I.Fset)
    (hxnot : x ∉ I.lines)
    (hlen : I.lineVertexPlanes.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hsizeMax : SizeDominates I.Fset x)
    (huniform : ∀ lv ∈ I.lineVertexPlanes, (laneLine lv I.lane).card = x.card)
    (hfull : foldOr (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes)) =
      fullMask width)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes))
        (mbDerived (fullMask width) I.lineVertexPlanes)) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlen
  have hndrows : (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).Nodup := by
    change I.lines.Nodup
    exact I.lines_nodup
  exact BitplaneUniformScanBridge.LaneInput.scanInsertionOK_of_uniform_scanPassPlane_lane I hl
    (amDerived (fullMask width) I.lineVertexPlanes)
    (baseVecOfRow I.lineVertexPlanes)
    (mbDerived (fullMask width) I.lineVertexPlanes)
    x hxnotFinset hxnot hlenlines hsizeOk hpairLegal hcostOk hsizeMax huniform
    (basecorrect_derived I.lineVertexPlanes I.lane hlen hndrows)
    (fun lv hlv => maxLineConsistent_amDerived hl I.lineVertexPlanes hlv)
    hfull hpass

#print axioms baseVecOfRow_mem_baseVecs
#print axioms maxLineConsistent_amDerived
#print axioms LaneInput.scanInsertionOK_of_derivedUniformScan_lane

end BitplaneDerivedUniformScan
