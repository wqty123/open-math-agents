import BitplaneDerivedUniformTake

namespace BitplaneDerivedUniformTakeReverse

open BitplaneDerivedUniformScan BitplaneDerivedBase BitplaneDerivedMax
open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open BitplaneTiedScanBridge BitplaneTakeScanBridge BitplaneLegalityBridge
open SizeInterListModel SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

/-- Reverse/no-omission direction for the derived uniform pure-triple scan.

If a candidate semantically satisfies `ScanInsertionOK`, the computed derived-max
take-plane bit is forced to be true.  Thus production does not need trusted expected
output planes or rejected-candidate certificates: failure of this implication is a
proof failure, not a soundness gap. -/
theorem LaneInput.takePlane_true_of_scanInsertionOK_derivedUniformTriple
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13)) (pairs : List (Nat × Nat))
    (hK : I.lineVertexPlanes.length ≤ 10)
    (hxcard : x.card = 3)
    (huniform : ∀ lv ∈ I.lineVertexPlanes, (laneLine lv I.lane).card = x.card)
    (hfull : foldOr (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes)) =
      fullMask width)
    (hpairsSound : PairListSound pairs x)
    (hscan : ScanInsertionOK I.Fset x) :
    laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes))
        (mbDerived (fullMask width) I.lineVertexPlanes)) I.lane = true := by
  have hlen : I.lines.length ≤ 15 := by
    have hv : I.lineVertexPlanes.length ≤ 15 := by omega
    simpa [LaneInput.lines] using hv
  have htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseVecOfRow I.lineVertexPlanes lv)
        (mbDerived (fullMask width) I.lineVertexPlanes)
        (amDerived (fullMask width) I.lineVertexPlanes lv) I.lane
        (laneLine lv I.lane) x.card := by
    intro lv hlv
    have hm := maxLineConsistent_amDerived hl I.lineVertexPlanes hlv
    have hc := huniform lv hlv
    constructor
    · exact hm.1
    · constructor
      · intro hb
        exact ⟨(hm.2).mp hb, hc⟩
      · intro hboth
        exact (hm.2).mpr hboth.1
  have hndrows : (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).Nodup := by
    change I.lines.Nodup
    exact I.lines_nodup
  exact LaneInput.takePlane_true_of_scanInsertionOK I hl
    (amDerived (fullMask width) I.lineVertexPlanes)
    (baseVecOfRow I.lineVertexPlanes)
    (mbDerived (fullMask width) I.lineVertexPlanes)
    x pairs hlen
    (basecorrect_derived I.lineVertexPlanes I.lane (by omega) hndrows)
    htiedcons hfull hpairsSound hscan

#print axioms LaneInput.takePlane_true_of_scanInsertionOK_derivedUniformTriple

end BitplaneDerivedUniformTakeReverse
