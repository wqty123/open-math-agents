import BitplaneScanVarStrict

namespace BitplaneScanVarTied

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality BitplaneCardinalityValidation
open BitplaneScanLogic BitplaneLaneGeometry BiglineFamilyBasic BitplaneMaskLaneInput
open BitplaneMixedCostValidation BitplaneFamilyValidity BitplaneScanVarLegality
open BitplaneDerivedBase BitplaneDerivedMax SizeInterScanSemantics SizeInterMaximality SizeInterListModel
open BitplaneScanVarStrict BitplaneTiedScanBridge BitplaneDerivedMixedTake BitplaneScanSemanticBridge

/-- Lane-wise equality between the lane-varying candidate intersection plane and the
uniform-candidate intersection value of the candidate represented in that lane. -/
theorem laneBit_icPlaneVar_eq_icValFor_vertValList
    (lv cv : List Nat) (lane : Nat) :
    laneBit (icPlaneVar lv cv) lane =
      icValFor lv (vertValList (laneLine cv lane)) lane := by
  rw [Bool.eq_iff_iff, icValFor_vertValList_eq_intersects]
  constructor
  · intro h
    unfold icPlaneVar at h
    rw [laneBit_foldOr] at h
    rcases List.any_eq_true.mp h with ⟨vp, hvp, hbit⟩
    rcases List.mem_map.mp hvp with ⟨v, hv, rfl⟩
    rw [laneBit_land, Bool.and_eq_true] at hbit
    have hv13 : v < 13 := List.mem_range.mp hv
    let vv : Fin 13 := ⟨v, hv13⟩
    refine ⟨vv, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact (mem_laneLine lv lane vv).mpr hbit.1
    · exact (mem_laneLine cv lane vv).mpr hbit.2
  · intro h
    rcases h with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    have hlv : laneBit (lv.getD v.val 0) lane = true :=
      (mem_laneLine lv lane v).mp hv.1
    have hcv : laneBit (cv.getD v.val 0) lane = true :=
      (mem_laneLine cv lane v).mp hv.2
    unfold icPlaneVar
    rw [laneBit_foldOr]
    apply List.any_eq_true.mpr
    refine ⟨(lv.getD v.val 0) &&& (cv.getD v.val 0), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨v.val, List.mem_range.mpr v.isLt, rfl⟩
    · rw [laneBit_land, Bool.and_eq_true]
      exact ⟨hlv, hcv⟩


/-- Counts of lane-varying candidate intersection planes agree with the uniform
semantic candidate intersection planes at the lane whose candidate is being reflected. -/
theorem countVal_icPlanesVar_eq_uniform
    (rows : List (List Nat)) (cv : List Nat) (lane : Nat) :
    countVal (icPlanesVar rows cv) lane =
      countVal (icPlanes' rows (vertValList (laneLine cv lane))) lane := by
  induction rows with
  | nil => rfl
  | cons lv rows ih =>
      simp [icPlanesVar, icPlanes', countVal,
        laneBit_icPlaneVar_eq_icValFor_vertValList, laneBit_icPlaneFor]
      unfold countVal icPlanesVar icPlanes' at ih
      rw [List.map_map, List.map_map] at ih
      exact ih

/-- Hit-max values agree for the same reason, when the argmax list follows the same
row order on both sides. -/
theorem hitMaxVal_icPlanesVar_eq_uniform
    (rows : List (List Nat)) (cv : List Nat) (lane : Nat) (amOf : List Nat → Nat) :
    hitMaxVal (icPlanesVar rows cv) (rows.map amOf) lane =
      hitMaxVal (icPlanes' rows (vertValList (laneLine cv lane))) (rows.map amOf) lane := by
  induction rows with
  | nil => rfl
  | cons lv rows ih =>
      simp [hitMaxVal, icPlanesVar, icPlanes',
        laneBit_icPlaneVar_eq_icValFor_vertValList, laneBit_icPlaneFor]
      unfold hitMaxVal icPlanesVar icPlanes' at ih
      rw [ih]

/-- Therefore the scan-pass bit of the lane-varying executable plane is identical to
the uniform semantic scan-pass bit at the reflected lane. -/
theorem laneBit_scanPassPlane_icVar_eq_uniform
    {width lane : Nat} (hl : lane < width)
    (rows : List (List Nat)) (cv : List Nat) (amOf : List Nat → Nat) (mb : Vec4)
    (hlen : rows.length ≤ 15) :
    laneBit (scanPassPlane (fullMask width) (icPlanesVar rows cv) (rows.map amOf) mb) lane =
      laneBit (scanPassPlane (fullMask width)
        (icPlanes' rows (vertValList (laneLine cv lane))) (rows.map amOf) mb) lane := by
  have hlenv : (icPlanesVar rows cv).length ≤ 15 := by
    simp [icPlanesVar, hlen]
  have hlenu : (icPlanes' rows (vertValList (laneLine cv lane))).length ≤ 15 := by
    simp [icPlanes', hlen]
  rw [scanPassPlane_correct hl _ _ mb hlenv, scanPassPlane_correct hl _ _ mb hlenu,
    countVal_icPlanesVar_eq_uniform rows cv lane,
    hitMaxVal_icPlanesVar_eq_uniform rows cv lane amOf]

#print axioms BitplaneScanVarTied.laneBit_scanPassPlane_icVar_eq_uniform

#print axioms BitplaneScanVarTied.laneBit_icPlaneVar_eq_icValFor_vertValList


/-- Extract the arithmetic pass bit from a tied edge-variable scan success.  The
strict-larger branch is impossible because the validated candidate cardinality equals
the maximum parent row size. -/
theorem scanPass_of_scanVarPass_tied_lane
    {width lane : Nat} (hl : lane < width)
    (rows : List (List Nat)) (sizes : List Nat) (cv : List Nat) (mx csize : Nat)
    (hmx : mx = csize) (hcsize16 : csize < 16)
    (hcandSizeValid : rowSizeDiff width cv csize = 0)
    (hscan : laneBit (scanVarPass width (fullMask width) rows sizes cv mx) lane = true) :
    laneBit (scanPassPlane (fullMask width) (icPlanesVar rows cv)
      (rows.map fun lv => amTiedDerived width rows lv mx sizes)
      (mbTiedDerived (fullMask width) rows sizes mx)) lane = true := by
  have hscan0 := hscan
  unfold scanVarPass at hscan0
  rw [laneBit_land] at hscan0
  rw [Bool.and_eq_true] at hscan0
  have hrest := hscan0.2
  rw [laneBit_lor] at hrest
  have hcandfalse := laneBit_false_of_eq_zero _ lane hcandSizeValid
  have hxcard : (laneLine cv lane).card = csize :=
    card_eq_of_rowSizeDiff_lane_false hl hcsize16 cv hcandfalse
  have hlargerfalse : laneBit (gt4 (fullMask width) (cardVecOfPlanes cv)
      (constVec4 width mx)) lane = false := by
    rw [gt4_correct hl, cardVecOfPlanes_correct, val4_constVec4 hl (by omega : mx < 16)]
    have hlt : ¬ (laneLine cv lane).card > mx := by
      rw [hxcard, hmx]
      exact Nat.lt_irrefl csize
    simp [hlt]
  have htiedpass : laneBit (eq4 (fullMask width) (cardVecOfPlanes cv) (constVec4 width mx) &&&
      pass4 (fullMask width) (count4 (icPlanesVar rows cv))
        (mbTiedDerived (fullMask width) rows sizes mx)
        (hitMaxPlane (icPlanesVar rows cv)
          (rows.map fun lv => amTiedDerived width rows lv mx sizes))) lane = true := by
    cases hor : laneBit (gt4 (fullMask width) (cardVecOfPlanes cv) (constVec4 width mx)) lane
    · rw [hor] at hrest
      simp at hrest
      exact hrest
    · rw [hlargerfalse] at hor
      cases hor
  rw [laneBit_land] at htiedpass
  rw [Bool.and_eq_true] at htiedpass
  have hpass := htiedpass.2
  change laneBit (scanPassPlane (fullMask width) (icPlanesVar rows cv)
    (rows.map fun lv => amTiedDerived width rows lv mx sizes)
    (mbTiedDerived (fullMask width) rows sizes mx)) lane = true
  exact hpass

/-- Full semantic reflection of a tied edge-variable scan lane.  The plane validates
parent-row sizes, candidate size, pairwise legality, internally derived tied maxima,
and full argmax coverage; the theorem turns those kernel facts into the mathematical
`ScanInsertionOK` contract with no trusted structural witness. -/
theorem scanInsertionOK_of_scanVarPass_tied_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (cv : List Nat) (sizes : List Nat) (mx csize : Nat)
    (hmx : mx = csize)
    (hlenSizes : sizes.length ≤ 15)
    (hcsizeOk : 3 ≤ csize ∧ csize ≤ 5)
    (hprofileLe : ∀ size ∈ sizes, size ≤ csize)
    (hsizeValid : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0)
    (hcostTable : costOfSize csize + (sizes.map costOfSize).sum ≤ 23)
    (hcandSizeValid : rowSizeDiff width cv csize = 0)
    (hfull : foldOr (I.lineVertexPlanes.map fun lv =>
        amTiedDerived width I.lineVertexPlanes lv mx sizes) = fullMask width)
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
  have hxnot : x ∉ I.lines := by
    intro hx
    apply hxnotFinset
    rw [← I.lines_toFinset]
    exact List.mem_toFinset.mpr hx
  have hall16 : ∀ size ∈ sizes, size < 16 := by
    intro size hs
    have hle := hprofileLe size hs
    omega
  have hprofileLeX : ∀ size ∈ sizes, size ≤ x.card := by
    intro size hs
    rw [hxcard]
    exact hprofileLe size hs
  have hcostOk : lineCost x + familyCost I.Fset ≤ 23 := by
    have hc := familyCost_eq_sizeCostSum_of_aligned_zero I hl sizes hall16 hsizeValid
    rw [hc, lineCost_eq_costOfSize_of_card hxcard]
    exact hcostTable
  have hsizeMax : SizeDominates I.Fset x :=
    sizeDominates_of_aligned_zero I hl sizes hall16 hprofileLeX hsizeValid
  have hpassvar := scanPass_of_scanVarPass_tied_lane hl I.lineVertexPlanes sizes cv mx csize
    hmx hcsize16 hcandSizeValid hscan
  have halign0 : I.lineVertexPlanes.length = sizes.length := by
    exact length_eq_of_aligned_lane_false hl I.lineVertexPlanes sizes
      (laneBit_false_of_eq_zero _ I.lane hsizeValid)
  have hlenrows : I.lineVertexPlanes.length ≤ 15 := by
    rw [halign0]
    exact hlenSizes
  have hpassuniform : laneBit (scanPassPlane (fullMask width)
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => amTiedDerived width I.lineVertexPlanes lv mx sizes)
      (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes mx)) I.lane = true := by
    rw [← laneBit_scanPassPlane_icVar_eq_uniform hl I.lineVertexPlanes cv
      (fun lv => amTiedDerived width I.lineVertexPlanes lv mx sizes)
      (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes mx) hlenrows]
    exact hpassvar
  -- Rewrite the tied size index as the candidate cardinality expected by the bridge.
  have hmxcard : mx = x.card := by
    rw [hmx, ← hxcard]
  rw [hmxcard] at hfull hpassuniform
  have hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseVecOfRow I.lineVertexPlanes lv) I.lane =
        interCountList I.lines (laneLine lv I.lane) := by
    exact basecorrect_derived I.lineVertexPlanes I.lane hlenrows I.lines_nodup
  have halign : I.lineVertexPlanes.length = sizes.length := by
    exact length_eq_of_aligned_lane_false hl I.lineVertexPlanes sizes
      (laneBit_false_of_eq_zero _ I.lane hsizeValid)
  have htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseVecOfRow I.lineVertexPlanes lv)
        (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card)
        (amTiedDerived width I.lineVertexPlanes lv x.card sizes)
        I.lane (laneLine lv I.lane) x.card := by
    intro lv hlv
    exact tiedMaxLineConsistent_amTiedDerived hl (by omega) I.lineVertexPlanes sizes
      halign hall16 hsizeValid hlv
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlenrows
  exact LaneInput.scanInsertionOK_of_tied_scanPassPlane_lane I hl
    (fun lv => amTiedDerived width I.lineVertexPlanes lv x.card sizes)
    (baseVecOfRow I.lineVertexPlanes)
    (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card)
    x hxnotFinset hxnot hlenlines hsizeOk hpairLegal hcostOk hsizeMax
    hbasecorrect htiedcons hfull hpassuniform


/-- Completeness direction for tied scan lanes: the mathematical tied-pass condition
makes the deterministic edge-variable scan plane hot.  This is the exact lane-wise
scan/no-omission reflection once the shard validates full argmax coverage. -/
theorem scanVarPass_true_of_scanInsertionOK_tied_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (cv : List Nat) (sizes : List Nat) (mx csize : Nat)
    (hmx : mx = csize)
    (hlenSizes : sizes.length ≤ 15)
    (hallSizes : ∀ size ∈ sizes, size < 16)
    (hsizeValid : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0)
    (hcsize16 : csize < 16)
    (hcandSizeValid : rowSizeDiff width cv csize = 0)
    (hfull : foldOr (I.lineVertexPlanes.map fun lv =>
        amTiedDerived width I.lineVertexPlanes lv mx sizes) = fullMask width)
    (hscanok : ScanInsertionOK I.Fset (laneLine cv I.lane)) :
    laneBit (scanVarPass width (fullMask width) I.lineVertexPlanes sizes cv mx) I.lane = true := by
  let x : Finset (Fin 13) := laneLine cv I.lane
  have hcandfalse := laneBit_false_of_eq_zero _ I.lane hcandSizeValid
  have hxcard : x.card = csize :=
    card_eq_of_rowSizeDiff_lane_false hl hcsize16 cv hcandfalse
  have hmxcard : mx = x.card := by
    rw [hmx, ← hxcard]
  rw [hmxcard] at hfull
  have hillegal : laneBit (illegalVarPlane I.lineVertexPlanes cv) I.lane = false :=
    illegalVarPlane_false_of_pairLegal I.lineVertexPlanes cv I.lane
      I.lines I.Fset rfl I.lines_toFinset hscanok.pairLegal
  have hf : laneBit (fullMask width) I.lane = true := laneBit_fullMask hl
  have hlegal : laneBit (bn (fullMask width) (illegalVarPlane I.lineVertexPlanes cv)) I.lane = true := by
    rw [laneBit_bn hf, hillegal]
    rfl
  have htiebit : laneBit (eq4 (fullMask width) (cardVecOfPlanes cv) (constVec4 width mx)) I.lane = true := by
    rw [eq4_correct hl, cardVecOfPlanes_correct, val4_constVec4 hl (by omega : mx < 16)]
    have heq : x.card = mx := hmxcard.symm
    simp [x, heq]
  have halign : I.lineVertexPlanes.length = sizes.length := by
    exact length_eq_of_aligned_lane_false hl I.lineVertexPlanes sizes
      (laneBit_false_of_eq_zero _ I.lane hsizeValid)
  have hlenrows : I.lineVertexPlanes.length ≤ 15 := by
    rw [halign]
    exact hlenSizes
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlenrows
  have hxnotFinset : x ∉ I.Fset := hscanok.notMem
  have hxnot : x ∉ I.lines := by
    intro hx
    apply hxnotFinset
    rw [← I.lines_toFinset]
    exact List.mem_toFinset.mpr hx
  have hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseVecOfRow I.lineVertexPlanes lv) I.lane =
        interCountList I.lines (laneLine lv I.lane) := by
    exact basecorrect_derived I.lineVertexPlanes I.lane hlenrows I.lines_nodup
  have htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseVecOfRow I.lineVertexPlanes lv)
        (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card)
        (amTiedDerived width I.lineVertexPlanes lv x.card sizes)
        I.lane (laneLine lv I.lane) x.card := by
    intro lv hlv
    exact tiedMaxLineConsistent_amTiedDerived hl (by omega) I.lineVertexPlanes sizes
      halign hallSizes hsizeValid hlv
  -- Derive the maximum, existence, and hit interpretations from full argmax coverage.
  have hmax : ∀ i : Fin I.lines.length,
      (I.lines[i]).card = x.card → interCountList I.lines I.lines[i] ≤
        val4 (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card) I.lane := by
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
        ((I.lineVertexPlanes.map fun lv => laneLine lv I.lane)[i.val]'himap) ≤
        val4 (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card) I.lane
    rw [hm]
    change interCountList I.lines (laneLine (I.lineVertexPlanes[i.val]) I.lane) ≤
      val4 (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card) I.lane
    rw [← hbase]
    exact hcons.1 (by
      have hmtie : (laneLine (I.lineVertexPlanes[i.val]) I.lane).card = x.card := by
        rw [← hm]
        exact _htie
      exact hmtie)
  have hexists : ∃ i : Fin I.lines.length,
      (I.lines[i]).card = x.card ∧ interCountList I.lines I.lines[i] =
        val4 (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card) I.lane := by
    have ha := exists_laneBit_true_of_foldOr_eq_full hl (I.lineVertexPlanes.map fun lv =>
      amTiedDerived width I.lineVertexPlanes lv x.card sizes) hfull
    rcases ha with ⟨a, ha_mem, ha_bit⟩
    rw [List.mem_map] at ha_mem
    rcases ha_mem with ⟨lv, hlv, rfl⟩
    have hcons := htiedcons lv hlv
    have hbaseeq : val4 (baseVecOfRow I.lineVertexPlanes lv) I.lane =
        val4 (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card) I.lane ∧
        (laneLine lv I.lane).card = x.card :=
      (hcons.2).mp ha_bit
    have hbasecorr := hbasecorrect lv hlv
    have hmemP : ∃ lv2 ∈ I.lineVertexPlanes,
        ((laneLine lv2 I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv2 I.lane) =
            val4 (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card) I.lane) := by
      exact ⟨lv, hlv, hbaseeq.2, by rw [← hbasecorr, hbaseeq.1]⟩
    exact (exists_laneLine_mem_iff_fin I.lineVertexPlanes I.lane
      (fun line => line.card = x.card ∧ interCountList I.lines line =
        val4 (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card) I.lane)).mp hmemP
  have ham : ∀ lv ∈ I.lineVertexPlanes,
      (laneBit (amTiedDerived width I.lineVertexPlanes lv x.card sizes) I.lane = true) ↔
        (laneLine lv I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv I.lane) =
            val4 (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card) I.lane := by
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
  have htiedIndexed : IndexedTiedPass I.lines x :=
    (indexedTiedPass_iff_tiedPass I.lines I.Fset x I.lines_nodup I.lines_toFinset).mpr hscanok.tiedPass
  have hpassuniform : laneBit (scanPassPlane (fullMask width)
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => amTiedDerived width I.lineVertexPlanes lv x.card sizes)
      (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card)) I.lane = true := by
    exact scanPassPlane_true_of_indexedTiedPass_aligned hl I.lineVertexPlanes
      (fun lv => amTiedDerived width I.lineVertexPlanes lv x.card sizes)
      (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card)
      x hxnot hlenlines hmax hexists ham htiedIndexed
  have hpassvar : laneBit (scanPassPlane (fullMask width) (icPlanesVar I.lineVertexPlanes cv)
      (I.lineVertexPlanes.map fun lv => amTiedDerived width I.lineVertexPlanes lv x.card sizes)
      (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card)) I.lane = true := by
    rw [laneBit_scanPassPlane_icVar_eq_uniform hl I.lineVertexPlanes cv
      (fun lv => amTiedDerived width I.lineVertexPlanes lv x.card sizes)
      (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes x.card) hlenrows]
    exact hpassuniform
  -- Assemble legality, the tied bit, and the arithmetic pass into scanVarPass.
  have hpassbit : laneBit (pass4 (fullMask width)
      (count4 (icPlanesVar I.lineVertexPlanes cv))
      (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes mx)
      (hitMaxPlane (icPlanesVar I.lineVertexPlanes cv)
        (I.lineVertexPlanes.map fun lv => amTiedDerived width I.lineVertexPlanes lv mx sizes))) I.lane = true := by
    change laneBit (scanPassPlane (fullMask width) (icPlanesVar I.lineVertexPlanes cv)
      (I.lineVertexPlanes.map fun lv => amTiedDerived width I.lineVertexPlanes lv mx sizes)
      (mbTiedDerived (fullMask width) I.lineVertexPlanes sizes mx)) I.lane = true
    rw [hmxcard]
    exact hpassvar
  unfold scanVarPass
  rw [laneBit_land, laneBit_lor, laneBit_land]
  rw [hlegal, htiebit, hpassbit]
  simp


#print axioms BitplaneScanVarTied.scanVarPass_true_of_scanInsertionOK_tied_lane

#print axioms BitplaneScanVarTied.scanPass_of_scanVarPass_tied_lane
#print axioms BitplaneScanVarTied.scanInsertionOK_of_scanVarPass_tied_lane

end BitplaneScanVarTied
