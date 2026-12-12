import BitplaneScanVarLegality
import BitplaneDerivedBase
import BitplaneDerivedMax
import BitplaneDerivedMixedTake
import SizeInterScanSemantics
import SizeInterMaximality

namespace BitplaneScanVarStrict

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality BitplaneCardinalityValidation
open BitplaneScanLogic BitplaneLaneGeometry BiglineFamilyBasic BitplaneMaskLaneInput
open BitplaneMixedCostValidation BitplaneFamilyValidity BitplaneScanVarLegality
open BitplaneDerivedBase BitplaneDerivedMax BitplaneDerivedMixedTake SizeInterScanSemantics SizeInterMaximality

/-- Mask every lane of a 4-bit vector. -/
def maskVec4 (mask : Nat) (x : Vec4) : Vec4 :=
  ⟨x.b0 &&& mask, x.b1 &&& mask, x.b2 &&& mask, x.b3 &&& mask⟩

def rowSizePlane (width full : Nat) (lv : List Nat) (sz : Nat) : Nat :=
  eq4 full (cardVecOfPlanes lv) (constVec4 width sz)

def baseVecsForSize (width full : Nat) (rows : List (List Nat)) (sz : Nat) : List Vec4 :=
  (baseVecs rows).zipIdx.map fun bp =>
    maskVec4 (rowSizePlane width full (rows.getD bp.2 []) sz) bp.1

def argmaxPlanesForSize (width full : Nat) (rows : List (List Nat)) (sz : Nat)
    (bcs : List Vec4) (mb : Vec4) : List Nat :=
  bcs.zipIdx.map fun bp =>
    eq4 full bp.1 mb &&& rowSizePlane width full (rows.getD bp.2 []) sz

def icPlaneVar (lv cv : List Nat) : Nat :=
  foldOr ((List.range 13).map fun v => (lv.getD v 0) &&& (cv.getD v 0))

def icPlanesVar (rows : List (List Nat)) (cv : List Nat) : List Nat :=
  rows.map fun lv => icPlaneVar lv cv

/-- Exact executable edge-variable scan predicate used by the generated shards.
The tied maximum/argmax objects are the same lane-wise derived objects used by the
semantic mixed-size scan bridge. -/
def scanVarPass (width full : Nat) (rows : List (List Nat)) (sizes : List Nat)
    (cv : List Nat) (mx : Nat) : Nat :=
  let mb := mbTiedDerived full rows sizes mx
  let ams := rows.map fun lv => amTiedDerived width rows lv mx sizes
  let ics := icPlanesVar rows cv
  let legal := bn full (illegalVarPlane rows cv)
  let csz := cardVecOfPlanes cv
  let cmx := constVec4 width mx
  let larger := gt4 full csz cmx
  let tied := eq4 full csz cmx
  legal &&& (larger ||| (tied &&& pass4 full (count4 ics) mb (hitMaxPlane ics ams)))

/-- Semantic scan conclusion for candidates strictly larger than every parent row.
Only the legality bit of the scan plane is needed mathematically; strict size dominance
makes the arithmetic pass vacuous.  The concrete size table is validated lane-wise by
the aligned cardinality plane, so neither cost nor size range is trusted. -/
theorem scanInsertionOK_of_scanVarPass_larger_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (cv : List Nat) (sizes : List Nat) (mx csize : Nat)
    (hcsizeOk : 3 ≤ csize ∧ csize ≤ 5)
    (hprofileLt : ∀ size ∈ sizes, size < csize)
    (hsizeValid : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0)
    (hcostTable : costOfSize csize + (sizes.map costOfSize).sum ≤ 23)
    (hcandSizeValid : rowSizeDiff width cv csize = 0)
    (hscan : laneBit (scanVarPass width (fullMask width) I.lineVertexPlanes sizes cv mx) I.lane = true) :
    ScanInsertionOK I.Fset (laneLine cv I.lane) := by
  let x : Finset (Fin 13) := laneLine cv I.lane
  have hscan0 := hscan
  unfold scanVarPass at hscan0
  rw [laneBit_land] at hscan0
  rw [Bool.and_eq_true] at hscan0
  have hlegalnot := hscan0.1
  have hf : laneBit (fullMask width) I.lane = true := laneBit_fullMask hl
  rw [laneBit_bn hf] at hlegalnot
  have hillegal : laneBit (illegalVarPlane I.lineVertexPlanes cv) I.lane = false := by
    cases hb : laneBit (illegalVarPlane I.lineVertexPlanes cv) I.lane
    · rfl
    · rw [hb] at hlegalnot
      cases hlegalnot
  have hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1 := by
    exact pairLegal_of_illegalVarPlane_lane_false I.lineVertexPlanes cv I.lane
      I.lines I.Fset rfl I.lines_toFinset hillegal
  have hcandfalse := laneBit_false_of_eq_zero _ I.lane hcandSizeValid
  have hcsize16 : csize < 16 := by omega
  have hxcard : x.card = csize := by
    exact card_eq_of_rowSizeDiff_lane_false hl hcsize16 cv hcandfalse
  have hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5 := by
    rw [hxcard]
    exact hcsizeOk
  have hxnotFinset : x ∉ I.Fset :=
    not_mem_of_pairLegal_of_card_ge3 I.Fset hpairLegal hsizeOk.1
  have hall16 : ∀ size ∈ sizes, size < 16 := by
    intro size hs
    have hlt := hprofileLt size hs
    omega
  have hprofileLe : ∀ size ∈ sizes, size ≤ x.card := by
    intro size hs
    rw [hxcard]
    exact Nat.le_of_lt (hprofileLt size hs)
  have hcostOk : lineCost x + familyCost I.Fset ≤ 23 := by
    have hc := familyCost_eq_sizeCostSum_of_aligned_zero I hl sizes hall16 hsizeValid
    rw [hc, lineCost_eq_costOfSize_of_card hxcard]
    exact hcostTable
  have hsizeMax : SizeDominates I.Fset x :=
    sizeDominates_of_aligned_zero I hl sizes hall16 hprofileLe hsizeValid
  have hltcard : ∀ size ∈ sizes, size < x.card := by
    intro size hs
    rw [hxcard]
    exact hprofileLt size hs
  have hnoTied0 : ∀ m ∈ I.Fset, m.card ≠ x.card :=
    no_tied_of_aligned_zero I hl sizes hall16 hltcard hsizeValid
  have hnoTied : ∀ m ∈ I.Fset, m.card ≠ x.card := hnoTied0
  exact scanInsertionOK_of_no_tied hxnotFinset hsizeOk hpairLegal hcostOk hsizeMax hnoTied


/-- Completeness direction for strict-larger scan lanes: a mathematical scan insertion
makes the deterministic edge-variable scan plane hot.  No arithmetic pass is needed in
this mode because the candidate cardinality exceeds the fixed maximum parent-row size. -/
theorem scanVarPass_true_of_scanInsertionOK_larger_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (cv : List Nat) (sizes : List Nat) (mx csize : Nat)
    (hmxlt : mx < csize) (hcsize16 : csize < 16)
    (hcandSizeValid : rowSizeDiff width cv csize = 0)
    (hscanok : ScanInsertionOK I.Fset (laneLine cv I.lane)) :
    laneBit (scanVarPass width (fullMask width) I.lineVertexPlanes sizes cv mx) I.lane = true := by
  let x : Finset (Fin 13) := laneLine cv I.lane
  have hcandfalse := laneBit_false_of_eq_zero _ I.lane hcandSizeValid
  have hxcard : x.card = csize :=
    card_eq_of_rowSizeDiff_lane_false hl hcsize16 cv hcandfalse
  have hillegal : laneBit (illegalVarPlane I.lineVertexPlanes cv) I.lane = false :=
    illegalVarPlane_false_of_pairLegal I.lineVertexPlanes cv I.lane
      I.lines I.Fset rfl I.lines_toFinset hscanok.pairLegal
  have hf : laneBit (fullMask width) I.lane = true := laneBit_fullMask hl
  have hlegal : laneBit (bn (fullMask width) (illegalVarPlane I.lineVertexPlanes cv)) I.lane = true := by
    rw [laneBit_bn hf, hillegal]
    rfl
  have hlarger : laneBit (gt4 (fullMask width) (cardVecOfPlanes cv) (constVec4 width mx)) I.lane = true := by
    rw [gt4_correct hl, cardVecOfPlanes_correct, val4_constVec4 hl (by omega : mx < 16)]
    have hgt : x.card > mx := by
      rw [hxcard]
      exact hmxlt
    simp [x, hgt]
  unfold scanVarPass
  rw [laneBit_land, laneBit_lor]
  rw [hlegal, hlarger]
  rfl

#print axioms BitplaneScanVarStrict.scanVarPass_true_of_scanInsertionOK_larger_lane

#print axioms BitplaneScanVarStrict.scanInsertionOK_of_scanVarPass_larger_lane

end BitplaneScanVarStrict
