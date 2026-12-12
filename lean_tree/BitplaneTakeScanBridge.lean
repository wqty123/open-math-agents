import BitplaneTiedScanBridge
import BitplaneLegalityBridge

namespace BitplaneTakeScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open BitplaneTiedScanBridge BitplaneLegalityBridge BitplaneScanSemanticBridge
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

/-- No-omission/completeness direction for equal-size arithmetic scans: if a candidate
semantically satisfies `ScanInsertionOK`, then the reflected take-plane bit must be true.
This is the direction needed to prove that the executable scan did not omit the insertion. -/
theorem LaneInput.takePlane_true_of_scanInsertionOK
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (baseOf : List Nat → Vec4) (mb : Vec4) (x : Finset (Fin 13))
    (pairs : List (Nat × Nat))
    (hlen : I.lines.length ≤ 15)
    (hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseOf lv) I.lane =
        interCountList I.lines (laneLine lv I.lane))
    (htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseOf lv) mb (amOf lv) I.lane (laneLine lv I.lane) x.card)
    (hfull : foldOr (I.lineVertexPlanes.map amOf) = fullMask width)
    (hpairsSound : PairListSound pairs x)
    (hscan : ScanInsertionOK I.Fset x) :
    laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map amOf) mb) I.lane = true := by
  have hmax : ∀ i : Fin I.lines.length,
      (I.lines[i]).card = x.card → interCountList I.lines I.lines[i] ≤ val4 mb I.lane := by
    intro i _htie
    have himap : i.val < (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).length := by
      simpa [LaneInput.lines] using i.isLt
    have hm := List.getElem_map (fun lv => laneLine lv I.lane)
      (l := I.lineVertexPlanes) (i := i.val) (h := himap)
    have hi0 : i.val < I.lineVertexPlanes.length := by
      simpa using himap
    have hlv : I.lineVertexPlanes[i.val] ∈ I.lineVertexPlanes := List.getElem_mem hi0
    have hcons := htiedcons _ hlv
    have hbase := hbasecorrect _ hlv
    change interCountList (I.lineVertexPlanes.map fun lv => laneLine lv I.lane)
        ((I.lineVertexPlanes.map fun lv => laneLine lv I.lane)[i.val]'himap) ≤ val4 mb I.lane
    rw [hm]
    change interCountList I.lines (laneLine (I.lineVertexPlanes[i.val]) I.lane) ≤ val4 mb I.lane
    rw [← hbase]
    exact hcons.1 (by
      have hmtie : (laneLine (I.lineVertexPlanes[i.val]) I.lane).card = x.card := by
        rw [← hm]
        exact _htie
      exact hmtie)
  have hexists : ∃ i : Fin I.lines.length,
      (I.lines[i]).card = x.card ∧ interCountList I.lines I.lines[i] = val4 mb I.lane := by
    have ha := exists_laneBit_true_of_foldOr_eq_full hl (I.lineVertexPlanes.map amOf) hfull
    rcases ha with ⟨a, ha_mem, ha_bit⟩
    rw [List.mem_map] at ha_mem
    rcases ha_mem with ⟨lv, hlv, rfl⟩
    have hcons := htiedcons lv hlv
    have hbaseeq : val4 (baseOf lv) I.lane = val4 mb I.lane ∧ (laneLine lv I.lane).card = x.card :=
      (hcons.2).mp ha_bit
    have hbasecorr := hbasecorrect lv hlv
    have hmemP : ∃ lv2 ∈ I.lineVertexPlanes,
        ((laneLine lv2 I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv2 I.lane) = val4 mb I.lane) := by
      exact ⟨lv, hlv, hbaseeq.2, by rw [← hbasecorr, hbaseeq.1]⟩
    exact (exists_laneLine_mem_iff_fin I.lineVertexPlanes I.lane
      (fun line => line.card = x.card ∧ interCountList I.lines line = val4 mb I.lane)).mp hmemP
  have ham : ∀ lv ∈ I.lineVertexPlanes,
      (laneBit (amOf lv) I.lane = true) ↔
        (laneLine lv I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv I.lane) = val4 mb I.lane := by
    intro lv hlv
    have hcons := htiedcons lv hlv
    have hbasecorr := hbasecorrect lv hlv
    constructor
    · intro hb
      have hboth := (hcons.2).mp hb
      exact ⟨hboth.2, by rw [← hbasecorr]; exact hboth.1⟩
    · intro hboth
      apply (hcons.2).mpr
      constructor
      · rw [hbasecorr]
        exact hboth.2
      · exact hboth.1
  have hxnotList : x ∉ I.lines := by
    intro hx
    exact hscan.notMem (by
      rw [← I.lines_toFinset]
      exact List.mem_toFinset.mpr hx)
  have htiedIndex : IndexedTiedPass I.lines x :=
    (indexedTiedPass_iff_tiedPass I.lines I.Fset x I.lines_nodup I.lines_toFinset).mpr hscan.tiedPass
  have hpass : laneBit (scanPassPlane (fullMask width)
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map amOf) mb) I.lane = true := by
    change laneBit (scanPassPlane (fullMask width)
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map amOf) mb) I.lane = true
    exact scanPassPlane_true_of_indexedTiedPass_aligned hl I.lineVertexPlanes amOf mb x
      hxnotList hlen hmax hexists ham htiedIndex
  have hillegal : illegalVal I.lineVertexPlanes pairs I.lane = false :=
    illegalVal_false_of_pairLegal I.lineVertexPlanes pairs I.lane I.lines I.Fset x
      rfl I.lines_toFinset hpairsSound hscan.pairLegal
  have hlics : (icPlanes' I.lineVertexPlanes (vertValList x)).length ≤ 15 := by
    simpa [LaneInput.lines, icPlanes'] using hlen
  have htake := takePlane_correct hl I.lineVertexPlanes pairs
    (icPlanes' I.lineVertexPlanes (vertValList x)) (I.lineVertexPlanes.map amOf) mb hlics
  have hscanform := scanPassPlane_correct hl
    (icPlanes' I.lineVertexPlanes (vertValList x)) (I.lineVertexPlanes.map amOf) mb hlics
  rw [htake]
  rw [hscanform] at hpass
  simp [hillegal, hpass]

#print axioms LaneInput.takePlane_true_of_scanInsertionOK

#print axioms scanPass_of_takePlane_true
#print axioms illegalVal_false_of_takePlane_true
#print axioms LaneInput.scanInsertionOK_of_tiedTakePlane_lane

end BitplaneTakeScanBridge
