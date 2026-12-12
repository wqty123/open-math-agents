import BitplaneTiedScanBridge
import BitplaneLegalityBridge

namespace BitplaneTakeScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open BitplaneTiedScanBridge BitplaneLegalityBridge
open E19Atomic E19AtomicMask E19Sat

theorem scanPass_of_takePlane_true {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat))
    (ics ams : List Nat) (mb : Vec4) (hlen : ics.length ≤ 15)
    (htake : laneBit (takePlane (fullMask width) lineVertexPlanes pairs ics ams mb) lane = true) :
    laneBit (scanPassPlane (fullMask width) ics ams mb) lane = true := by
  have ht := takePlane_correct hl lineVertexPlanes pairs ics ams mb hlen
  rw [htake] at ht
  have hs := scanPassPlane_correct hl ics ams mb hlen
  have ht' := ht.symm
  rw [Bool.and_eq_true] at ht'
  rw [hs]
  exact ht'.2

theorem illegalVal_false_of_takePlane_true {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat))
    (ics ams : List Nat) (mb : Vec4) (hlen : ics.length ≤ 15)
    (htake : laneBit (takePlane (fullMask width) lineVertexPlanes pairs ics ams mb) lane = true) :
    illegalVal lineVertexPlanes pairs lane = false := by
  have ht := takePlane_correct hl lineVertexPlanes pairs ics ams mb hlen
  rw [htake] at ht
  have ht' := ht.symm
  rw [Bool.and_eq_true] at ht'
  cases hv : illegalVal lineVertexPlanes pairs lane
  · rfl
  · simp [hv] at ht'

/-- Full mixed-size scan integration using the combined take plane.  Pair legality is
not assumed: it is derived from the illegality half of the take plane and completeness
of the candidate-pair list. -/
theorem LaneInput.scanInsertionOK_of_tiedTakePlane_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (baseOf : List Nat → Vec4) (mb : Vec4) (x : Finset (Fin 13))
    (pairs : List (Nat × Nat))
    (hxnotFinset : x ∉ I.Fset)
    (hxnot : x ∉ I.lines)
    (hlen : I.lines.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hsizeMax : SizeDominates I.Fset x)
    (hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseOf lv) I.lane =
        interCountList I.lines (laneLine lv I.lane))
    (htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseOf lv) mb (amOf lv) I.lane (laneLine lv I.lane) x.card)
    (hfull : foldOr (I.lineVertexPlanes.map amOf) = fullMask width)
    (hpairs : PairListComplete pairs x)
    (htake : laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map amOf) mb) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hpass := scanPass_of_takePlane_true hl I.lineVertexPlanes pairs
    (icPlanes' I.lineVertexPlanes (vertValList x)) (I.lineVertexPlanes.map amOf) mb
    (by simpa [LaneInput.lines, icPlanes'] using hlen) htake
  have hillegal := illegalVal_false_of_takePlane_true hl I.lineVertexPlanes pairs
    (icPlanes' I.lineVertexPlanes (vertValList x)) (I.lineVertexPlanes.map amOf) mb
    (by simpa [LaneInput.lines, icPlanes'] using hlen) htake
  have hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1 :=
    pairLegal_of_illegalVal_false I.lineVertexPlanes pairs I.lane I.lines I.Fset x
      rfl I.lines_toFinset hpairs hillegal
  exact LaneInput.scanInsertionOK_of_tied_scanPassPlane_lane I hl amOf baseOf mb x
    hxnotFinset hxnot hlen hsizeOk hpairLegal hcostOk hsizeMax
    hbasecorrect htiedcons hfull hpass

#print axioms scanPass_of_takePlane_true
#print axioms illegalVal_false_of_takePlane_true
#print axioms LaneInput.scanInsertionOK_of_tiedTakePlane_lane

end BitplaneTakeScanBridge
