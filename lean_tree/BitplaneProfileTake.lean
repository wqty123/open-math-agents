import BitplaneTakeScanBridge
import BitplaneMixedCostValidation

namespace BitplaneProfileTake

open BitplaneMaskLaneInput BitplaneTakeScanBridge BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open BitplaneMixedCostValidation BiglineFamilyBasic SizeInterMaximality
open BitplaneLaneGeometry BitplaneScanInsertionBridge SizeInterListModel SizeInterScanSemantics
open BitplaneTiedScanBridge BitplaneLegalityBridge BitplaneScanSemanticBridge
open E19Atomic E19AtomicMask E19Sat

/-- Mixed-size take-plane integration with a validated per-row size profile.

Unlike the generic tied-take bridge, this theorem has no trusted cost, nonmembership,
or size-dominance hypotheses.  The generated shard supplies only the concrete size
table and its tiny arithmetic bounds; the plane itself proves that the represented
lines really have those sizes, after which cost, nonmembership, and size dominance
are derived mathematically. -/
theorem LaneInput.scanInsertionOK_of_profileTiedTake_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (baseOf : List Nat → Vec4) (mb : Vec4) (x : Finset (Fin 13))
    (pairs : List (Nat × Nat)) (sizes : List Nat)
    (hlen : I.lines.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hallSizes : ∀ size ∈ sizes, size < 16)
    (hprofileLe : ∀ size ∈ sizes, size ≤ x.card)
    (hsizeValid : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0)
    (hprofileCostBound : lineCost x + (sizes.map costOfSize).sum ≤ 23)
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
  have hxnotFinset : x ∉ I.Fset :=
    not_mem_of_pairLegal_of_card_ge3 I.Fset hpairLegal hsizeOk.1
  have hxnot : x ∉ I.lines := by
    intro hx
    apply hxnotFinset
    rw [← I.lines_toFinset]
    exact List.mem_toFinset.mpr hx
  have hcostOk : lineCost x + familyCost I.Fset ≤ 23 :=
    costOk_of_aligned_profile I hl sizes hallSizes hsizeValid hprofileCostBound
  have hsizeMax : SizeDominates I.Fset x :=
    sizeDominates_of_aligned_zero I hl sizes hallSizes hprofileLe hsizeValid
  exact LaneInput.scanInsertionOK_of_tied_scanPassPlane_lane I hl amOf baseOf mb x
    hxnotFinset hxnot hlen hsizeOk hpairLegal hcostOk hsizeMax
    hbasecorrect htiedcons hfull hpass


/-- Strictly-larger candidates need no tied-size arithmetic at all.  The take plane is
still used for pair legality, but size dominance and the validated strict size profile
make the intersection-count pass vacuous. -/
theorem LaneInput.scanInsertionOK_of_profileLargerTake_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (mb : Vec4) (x : Finset (Fin 13))
    (pairs : List (Nat × Nat)) (sizes : List Nat)
    (hlen : I.lines.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hallSizes : ∀ size ∈ sizes, size < 16)
    (hprofileLt : ∀ size ∈ sizes, size < x.card)
    (hsizeValid : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0)
    (hprofileCostBound : lineCost x + (sizes.map costOfSize).sum ≤ 23)
    (hpairs : PairListComplete pairs x)
    (htake : laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map amOf) mb) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hillegal := illegalVal_false_of_takePlane_true hl I.lineVertexPlanes pairs
    (icPlanes' I.lineVertexPlanes (vertValList x)) (I.lineVertexPlanes.map amOf) mb
    (by simpa [LaneInput.lines, icPlanes'] using hlen) htake
  have hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1 :=
    pairLegal_of_illegalVal_false I.lineVertexPlanes pairs I.lane I.lines I.Fset x
      rfl I.lines_toFinset hpairs hillegal
  have hxnotFinset : x ∉ I.Fset :=
    not_mem_of_pairLegal_of_card_ge3 I.Fset hpairLegal hsizeOk.1
  have hcostOk : lineCost x + familyCost I.Fset ≤ 23 :=
    costOk_of_aligned_profile I hl sizes hallSizes hsizeValid hprofileCostBound
  have hprofileLe : ∀ size ∈ sizes, size ≤ x.card := by
    intro size hs
    exact Nat.le_of_lt (hprofileLt size hs)
  have hsizeMax : SizeDominates I.Fset x :=
    sizeDominates_of_aligned_zero I hl sizes hallSizes hprofileLe hsizeValid
  have hnoTied : ∀ m ∈ I.Fset, m.card ≠ x.card :=
    no_tied_of_aligned_zero I hl sizes hallSizes hprofileLt hsizeValid
  exact scanInsertionOK_of_no_tied hxnotFinset hsizeOk hpairLegal hcostOk hsizeMax hnoTied

#print axioms LaneInput.scanInsertionOK_of_profileTiedTake_lane
#print axioms LaneInput.scanInsertionOK_of_profileLargerTake_lane

end BitplaneProfileTake
