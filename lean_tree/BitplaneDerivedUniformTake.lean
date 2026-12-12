import BitplaneDerivedUniformScan
import BitplaneTakeScanBridge

namespace BitplaneDerivedUniformTake

open BitplaneDerivedUniformScan BitplaneDerivedBase BitplaneDerivedMax
open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open BitplaneTiedScanBridge BitplaneTakeScanBridge BitplaneLegalityBridge
open SizeInterListModel SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

/-- Uniform-size scan integration using the full take plane.  Besides the reflected
arithmetic inputs, this derives pair legality, nonmembership, and size dominance;
the only catalog-level arithmetic fact left as an explicit hypothesis is the cost cap. -/
theorem LaneInput.scanInsertionOK_of_derivedUniformTake_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13)) (pairs : List (Nat × Nat))
    (hlen : I.lineVertexPlanes.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (huniform : ∀ lv ∈ I.lineVertexPlanes, (laneLine lv I.lane).card = x.card)
    (hfull : foldOr (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes)) =
      fullMask width)
    (hpairs : PairListComplete pairs x)
    (htake : laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes))
        (mbDerived (fullMask width) I.lineVertexPlanes)) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlen
  have hpass := scanPass_of_takePlane_true hl I.lineVertexPlanes pairs
    (icPlanes' I.lineVertexPlanes (vertValList x))
    (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes))
    (mbDerived (fullMask width) I.lineVertexPlanes)
    (by simpa [LaneInput.lines, icPlanes'] using hlenlines) htake
  have hillegal := illegalVal_false_of_takePlane_true hl I.lineVertexPlanes pairs
    (icPlanes' I.lineVertexPlanes (vertValList x))
    (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes))
    (mbDerived (fullMask width) I.lineVertexPlanes)
    (by simpa [LaneInput.lines, icPlanes'] using hlenlines) htake
  have hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1 :=
    pairLegal_of_illegalVal_false I.lineVertexPlanes pairs I.lane I.lines I.Fset x
      rfl I.lines_toFinset hpairs hillegal
  have hxnotFinset : x ∉ I.Fset := by
    intro hxmem
    have hcap := hpairLegal x hxmem
    have hself : x ∩ x = x := Finset.inter_self x
    rw [hself] at hcap
    omega
  have hxnot : x ∉ I.lines := by
    intro hxmem
    exact hxnotFinset (by
      rw [← I.lines_toFinset]
      exact List.mem_toFinset.mpr hxmem)
  have hsizeMax : SizeDominates I.Fset x := by
    intro m hm
    rw [← I.lines_toFinset] at hm
    have hmLines : m ∈ I.lines := List.mem_toFinset.mp hm
    rw [LaneInput.lines, List.mem_map] at hmLines
    rcases hmLines with ⟨lv, hlv, rfl⟩
    rw [huniform lv hlv]
  have htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseVecOfRow I.lineVertexPlanes lv)
        (mbDerived (fullMask width) I.lineVertexPlanes)
        (amDerived (fullMask width) I.lineVertexPlanes lv) I.lane
        (laneLine lv I.lane) x.card := by
    intro lv hlv
    have hm := maxLineConsistent_amDerived hl I.lineVertexPlanes hlv
    have hc := huniform lv hlv
    constructor
    · intro _
      exact hm.1
    · constructor
      · intro hb
        exact ⟨(hm.2).mp hb, hc⟩
      · intro hboth
        exact (hm.2).mpr hboth.1
  have hndrows : (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).Nodup := by
    change I.lines.Nodup
    exact I.lines_nodup
  exact LaneInput.scanInsertionOK_of_tied_scanPassPlane_lane I hl
    (amDerived (fullMask width) I.lineVertexPlanes)
    (baseVecOfRow I.lineVertexPlanes)
    (mbDerived (fullMask width) I.lineVertexPlanes)
    x hxnotFinset hxnot hlenlines hsizeOk hpairLegal hcostOk hsizeMax
    (basecorrect_derived I.lineVertexPlanes I.lane hlen hndrows)
    htiedcons hfull hpass


/-- Cost cap for a uniform pure-triple family is determined entirely by row count.
This covers every scan-relevant pure-triple DVFEC class (K≤10) without a trusted
cost witness. -/
theorem costOk_of_uniform_triple (I : LaneInput)
    (hK : I.lineVertexPlanes.length ≤ 10)
    {x : Finset (Fin 13)} (hxcard : x.card = 3)
    (huniform : ∀ lv ∈ I.lineVertexPlanes, (laneLine lv I.lane).card = x.card) :
    lineCost x + familyCost I.Fset ≤ 23 := by
  have hcostrow : ∀ m ∈ I.Fset, lineCost m = 2 := by
    intro m hm
    rw [← I.lines_toFinset] at hm
    have hmLines : m ∈ I.lines := List.mem_toFinset.mp hm
    rw [LaneInput.lines, List.mem_map] at hmLines
    rcases hmLines with ⟨lv, hlv, rfl⟩
    have hc := huniform lv hlv
    rw [hxcard] at hc
    unfold lineCost
    rw [hc]
  have hsum : familyCost I.Fset = I.Fset.card * 2 := by
    unfold familyCost
    rw [Finset.sum_congr rfl hcostrow]
    simp [Finset.sum_const]
  have hcardset : I.Fset.card = I.lines.length := by
    rw [← I.lines_toFinset]
    exact List.toFinset_card_of_nodup I.lines_nodup
  have hlenlines : I.lines.length = I.lineVertexPlanes.length := by
    simp [LaneInput.lines]
  have hxlc : lineCost x = 2 := by
    unfold lineCost
    rw [hxcard]
  rw [hsum, hcardset, hlenlines, hxlc]
  omega

/-- Complete uniform pure-triple scan integration.  For scan-relevant pure-triple
states (at most ten rows), no structural catalog hypotheses remain: pair legality,
nonmembership, size dominance, size range, and cost are all derived from the plane
cardinality validation and the take-plane bit. -/
theorem LaneInput.scanInsertionOK_of_derivedUniformTripleTake_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13)) (pairs : List (Nat × Nat))
    (hK : I.lineVertexPlanes.length ≤ 10)
    (hxcard : x.card = 3)
    (huniform : ∀ lv ∈ I.lineVertexPlanes, (laneLine lv I.lane).card = x.card)
    (hfull : foldOr (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes)) =
      fullMask width)
    (hpairs : PairListComplete pairs x)
    (htake : laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes))
        (mbDerived (fullMask width) I.lineVertexPlanes)) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5 := by omega
  have hcostOk := costOk_of_uniform_triple I hK hxcard huniform
  exact LaneInput.scanInsertionOK_of_derivedUniformTake_lane I hl x pairs
    (by omega) hsizeOk hcostOk huniform hfull hpairs htake

#print axioms costOk_of_uniform_triple
#print axioms LaneInput.scanInsertionOK_of_derivedUniformTripleTake_lane

#print axioms LaneInput.scanInsertionOK_of_derivedUniformTake_lane

end BitplaneDerivedUniformTake
