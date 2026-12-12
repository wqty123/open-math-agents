import BitplaneProfileTake
import BitplaneDerivedBase

namespace BitplaneDerivedMixedTake

open BitplaneDerivedBase BitplaneDerivedMax BitplaneCount4 BitplaneCompare4
open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanLogic SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open BitplaneTiedScanBridge BitplaneProfileTake BitplaneMixedCostValidation BitplaneLegalityBridge
open E19Atomic E19AtomicMask E19Sat

/-- Base vectors restricted to rows whose validated size-table entry equals the
candidate size.  This is the correct mixed-size analogue of the uniform maximum:
larger or smaller lines must not affect the tied intersection-count maximum. -/
def tiedBaseVecs (rows : List (List Nat)) (sizes : List Nat) (size : Nat) : List Vec4 :=
  ((rows.zip sizes).filter fun p => p.2 = size).map fun p => baseVecOfRow rows p.1

def mbTiedDerived (full : Nat) (rows : List (List Nat)) (sizes : List Nat) (size : Nat) : Vec4 :=
  max4List full (tiedBaseVecs rows sizes size)

def amTiedDerived (width : Nat) (rows : List (List Nat)) (lv : List Nat) (size : Nat)
    (sizes : List Nat) : Nat :=
  tiedArgmaxPlane width lv size (baseVecOfRow rows lv)
    (mbTiedDerived (fullMask width) rows sizes size)

theorem baseVecOfRow_mem_tiedBaseVecs_of_zip
    (rows : List (List Nat)) (sizes : List Nat) {lv : List Nat} {sz size : Nat}
    (hp : (lv, sz) ∈ rows.zip sizes) (hsz : sz = size) :
    baseVecOfRow rows lv ∈ tiedBaseVecs rows sizes size := by
  unfold tiedBaseVecs
  apply List.mem_map.mpr
  refine ⟨(lv, sz), ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨hp, by simp [hsz]⟩

/-- The internally computed tied max/argmax planes are semantically consistent for
every row, provided the row size table is validated by the cardinality plane. -/
theorem tiedMaxLineConsistent_amTiedDerived
    {width lane size : Nat} (hl : lane < width) (hs16 : size < 16)
    (rows : List (List Nat)) (sizes : List Nat)
    (hlen : rows.length = sizes.length)
    (hall : ∀ sz ∈ sizes, sz < 16)
    (hvalid : rowsSizeDiffAligned width rows sizes = 0)
    {lv : List Nat} (hlv : lv ∈ rows) :
    tiedMaxLineConsistent (baseVecOfRow rows lv)
      (mbTiedDerived (fullMask width) rows sizes size)
      (amTiedDerived width rows lv size sizes) lane (laneLine lv lane) size := by
  constructor
  · intro hcard
    rcases exists_size_mem_zip_of_mem rows sizes hlen hlv with ⟨sz, hp⟩
    have hszval := card_eq_of_mem_zip_of_aligned_zero hl rows sizes hall hvalid hp
    have hszeq : sz = size := by omega
    have hmem := baseVecOfRow_mem_tiedBaseVecs_of_zip rows sizes hp hszeq
    unfold mbTiedDerived
    rw [val4_max4List hl]
    exact le_maxValList_of_mem _ _ lane hmem
  · unfold amTiedDerived
    rw [laneBit_tiedArgmaxPlane_correct hl hs16]

/-- Mixed-size scan integration with internally derived base counts, tied maximum,
and tied argmax planes.  No structural arithmetic witnesses are trusted: the only
kernel facts left are the concrete size profile bounds, the full-coverage equality,
pair completeness, and the final take-plane bit. -/
theorem LaneInput.scanInsertionOK_of_derivedProfileTake_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13)) (pairs : List (Nat × Nat)) (sizes : List Nat)
    (hlen : I.lineVertexPlanes.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (halign : I.lineVertexPlanes.length = sizes.length)
    (hallSizes : ∀ size ∈ sizes, size < 16)
    (hprofileLe : ∀ size ∈ sizes, size ≤ x.card)
    (hsizeValid : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0)
    (hprofileCostBound : lineCost x + (sizes.map costOfSize).sum ≤ 23)
    (hfull : foldOr (I.lineVertexPlanes.map fun lv =>
        amTiedDerived width I.lineVertexPlanes lv x.card sizes) = fullMask width)
    (hpairs : PairListComplete pairs x)
    (htake : laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map fun lv => amTiedDerived width I.lineVertexPlanes lv x.card sizes)
        (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card)) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlen
  have hndrows : (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).Nodup := by
    change I.lines.Nodup
    exact I.lines_nodup
  have hx16 : x.card < 16 := by omega
  exact LaneInput.scanInsertionOK_of_profileTiedTake_lane I hl
    (fun lv => amTiedDerived width I.lineVertexPlanes lv x.card sizes)
    (baseVecOfRow I.lineVertexPlanes)
    (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card)
    x pairs sizes hlenlines hsizeOk hallSizes hprofileLe hsizeValid hprofileCostBound
    (basecorrect_derived I.lineVertexPlanes I.lane hlen hndrows)
    (fun lv hlv => tiedMaxLineConsistent_amTiedDerived hl hx16 I.lineVertexPlanes sizes
      halign hallSizes hsizeValid hlv)
    hfull hpairs htake


/-- Larger-than-maximum candidate integration.  This is the automatic-pass case of
DVFECSI01: there are no tied rows, so neither a full argmax plane nor any maximum
consistency proof is needed; the take plane is used for legality while the size
profile makes tied arithmetic vacuous. -/
theorem LaneInput.scanInsertionOK_of_derivedLargerTake_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13)) (pairs : List (Nat × Nat)) (sizes : List Nat)
    (hlen : I.lineVertexPlanes.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hallSizes : ∀ size ∈ sizes, size < 16)
    (hprofileLt : ∀ size ∈ sizes, size < x.card)
    (hsizeValid : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0)
    (hprofileCostBound : lineCost x + (sizes.map costOfSize).sum ≤ 23)
    (hpairs : PairListComplete pairs x)
    (htake : laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map fun lv => amTiedDerived width I.lineVertexPlanes lv x.card sizes)
        (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card)) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlen
  exact LaneInput.scanInsertionOK_of_profileLargerTake_lane I hl
    (fun lv => amTiedDerived width I.lineVertexPlanes lv x.card sizes)
    (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card)
    x pairs sizes hlenlines hsizeOk hallSizes hprofileLt hsizeValid hprofileCostBound
    hpairs htake

#print axioms tiedMaxLineConsistent_amTiedDerived
#print axioms LaneInput.scanInsertionOK_of_derivedProfileTake_lane
#print axioms LaneInput.scanInsertionOK_of_derivedLargerTake_lane

end BitplaneDerivedMixedTake
