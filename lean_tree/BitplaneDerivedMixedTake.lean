import BitplaneDerivedUniformTake

namespace BitplaneDerivedMixedTake

open BitplaneDerivedBase BitplaneDerivedMax BitplaneMaskLaneInput BitplaneLaneGeometry
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 BitplaneTiedScanBridge
open BitplaneTakeScanBridge BitplaneLegalityBridge BitplaneCardinality BitplaneScanSemanticBridge SizeInterListModel SizeInterScanSemantics
open SizeInterMaximality BiglineFamilyBasic E19Atomic E19AtomicMask E19Sat

/-- Mask every digit plane of a packed 4-bit vector. -/
def maskVec4 (mask : Nat) (v : Vec4) : Vec4 :=
  ⟨v.b0 &&& mask, v.b1 &&& mask, v.b2 &&& mask, v.b3 &&& mask⟩

theorem val4_maskVec4 (mask : Nat) (v : Vec4) (lane : Nat) :
    val4 (maskVec4 mask v) lane =
      if laneBit mask lane then val4 v lane else 0 := by
  cases hm : laneBit mask lane <;>
  cases b0 : laneBit v.b0 lane <;>
  cases b1 : laneBit v.b1 lane <;>
  cases b2 : laneBit v.b2 lane <;>
  cases b3 : laneBit v.b3 lane <;>
  simp [maskVec4, val4, laneBit_land, hm, b0, b1, b2, b3, bval]

/-- Base vector of a row, zeroed outside lanes where the row has size `size`. -/
def tiedBaseVecOfRow (width : Nat) (rows : List (List Nat)) (lv : List Nat) (size : Nat) : Vec4 :=
  maskVec4 (sizeTiePlane width lv size) (baseVecOfRow rows lv)

/-- Per-size tied base maximum derived from row planes. -/
def tmbDerived (width : Nat) (rows : List (List Nat)) (size : Nat) : Vec4 :=
  max4List (fullMask width) (rows.map fun lv => tiedBaseVecOfRow width rows lv size)

/-- Per-row mixed-size argmax plane derived from row planes. -/
def tamDerived (width : Nat) (rows : List (List Nat)) (lv : List Nat) (size : Nat) : Nat :=
  tiedArgmaxPlane width lv size (baseVecOfRow rows lv) (tmbDerived width rows size)

theorem tiedMaxLineConsistent_tamDerived {width lane size : Nat} (hl : lane < width)
    (hs : size < 16) (rows : List (List Nat)) {lv : List Nat} (hlv : lv ∈ rows) :
    tiedMaxLineConsistent (baseVecOfRow rows lv)
      (tmbDerived width rows size)
      (tamDerived width rows lv size) lane
      (laneLine lv lane) size := by
  constructor
  · intro hcard
    have htie : laneBit (sizeTiePlane width lv size) lane = true := by
      rw [sizeTiePlane_correct hl hs]
      simp [hcard]
    have hmem : tiedBaseVecOfRow width rows lv size ∈
        rows.map (fun lv => tiedBaseVecOfRow width rows lv size) := by
      exact List.mem_map.mpr ⟨lv, hlv, rfl⟩
    have hlelist : val4 (tiedBaseVecOfRow width rows lv size) lane ≤
        maxValList (rows.map (fun lv => tiedBaseVecOfRow width rows lv size)) lane :=
      le_maxValList_of_mem _ _ _ hmem
    have hmaxeq : val4 (tmbDerived width rows size) lane =
        maxValList (rows.map (fun lv => tiedBaseVecOfRow width rows lv size)) lane := by
      unfold tmbDerived
      exact val4_max4List hl _
    rw [tiedBaseVecOfRow, val4_maskVec4, htie] at hlelist
    rw [← hmaxeq] at hlelist
    exact hlelist
  · constructor
    · intro hb
      have hcorrect := laneBit_tiedArgmaxPlane_correct hl hs lv
        (baseVecOfRow rows lv) (tmbDerived width rows size)
      unfold tamDerived at hb
      exact hcorrect.mp hb
    · intro hsem
      have hcorrect := laneBit_tiedArgmaxPlane_correct hl hs lv
        (baseVecOfRow rows lv) (tmbDerived width rows size)
      unfold tamDerived
      exact hcorrect.mpr hsem

theorem maxValList_eq_zero_of_forall (xs : List Vec4) (lane : Nat)
    (h : ∀ v ∈ xs, val4 v lane = 0) : maxValList xs lane = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : val4 x lane = 0 := h x (by simp)
      have ht : maxValList xs lane = 0 := ih (fun y hy => h y (by simp [hy]))
      simp [maxValList, hx, ht]

/-- If any represented row has the candidate size, the derived tied maximum is
attained by such a row.  Untied rows are masked to zero, so when the maximum is
zero any tied row attains it. -/
theorem exists_tied_base_eq_tmbDerived
    {width lane size : Nat} (hl : lane < width) (hs : size < 16)
    (rows : List (List Nat))
    (htied : ∃ lv ∈ rows, (laneLine lv lane).card = size) :
    ∃ lv ∈ rows, (laneLine lv lane).card = size ∧
      val4 (baseVecOfRow rows lv) lane = val4 (tmbDerived width rows size) lane := by
  classical
  rcases htied with ⟨lv0, hlv0, hcard0⟩
  let xs := rows.map fun lv => tiedBaseVecOfRow width rows lv size
  have hxne : xs ≠ [] := by
    intro hx
    have hm : tiedBaseVecOfRow width rows lv0 size ∈ xs :=
      List.mem_map.mpr ⟨lv0, hlv0, rfl⟩
    rw [hx] at hm
    contradiction
  obtain ⟨v, hv, hvmax⟩ := exists_eq_maxValList_of_mem xs lane hxne
  have hvxs : v ∈ xs := hv
  rw [List.mem_map] at hvxs
  rcases hvxs with ⟨lv, hlv, rfl⟩
  have hmaxeq : val4 (tmbDerived width rows size) lane = maxValList xs lane := by
    unfold tmbDerived xs
    exact val4_max4List hl _
  by_cases htie : laneBit (sizeTiePlane width lv size) lane = true
  · have hcard : (laneLine lv lane).card = size := by
      have hc := sizeTiePlane_correct hl hs lv
      rw [hc] at htie
      exact of_decide_eq_true htie
    refine ⟨lv, hlv, hcard, ?_⟩
    have hvbase : val4 (tiedBaseVecOfRow width rows lv size) lane =
        val4 (baseVecOfRow rows lv) lane := by
      rw [tiedBaseVecOfRow, val4_maskVec4, htie]
      simp
    rw [← hvbase, hvmax, ← hmaxeq]
  · have hvzero : val4 (tiedBaseVecOfRow width rows lv size) lane = 0 := by
      rw [tiedBaseVecOfRow, val4_maskVec4]
      simp [htie]
    have hmaxzero : maxValList xs lane = 0 := by
      rw [← hvmax, hvzero]
    refine ⟨lv0, hlv0, hcard0, ?_⟩
    have hm0 : tiedBaseVecOfRow width rows lv0 size ∈ xs :=
      List.mem_map.mpr ⟨lv0, hlv0, rfl⟩
    have hle0 : val4 (tiedBaseVecOfRow width rows lv0 size) lane ≤ maxValList xs lane :=
      le_maxValList_of_mem _ _ _ hm0
    have htb0 : val4 (tiedBaseVecOfRow width rows lv0 size) lane = 0 := by
      rw [hmaxzero] at hle0
      exact Nat.eq_zero_of_le_zero hle0
    have htie0 : laneBit (sizeTiePlane width lv0 size) lane = true := by
      rw [sizeTiePlane_correct hl hs]
      simp [hcard0]
    have hb0 : val4 (baseVecOfRow rows lv0) lane = 0 := by
      rw [tiedBaseVecOfRow, val4_maskVec4, htie0] at htb0
      simpa using htb0
    rw [hb0, hmaxeq, hmaxzero]

/-- Lanes where some represented row is larger than the candidate. -/
def sizeExceedPlane (width : Nat) (rows : List (List Nat)) (size : Nat) : Nat :=
  foldOr (rows.map fun lv => gt4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size))

theorem sizeDominates_of_sizeExceedPlane_false
    {width lane size : Nat} (hl : lane < width) (hs : size < 16)
    (rows : List (List Nat))
    (hbit : laneBit (sizeExceedPlane width rows size) lane = false) :
    ∀ lv ∈ rows, (laneLine lv lane).card ≤ size := by
  intro lv hlv
  by_contra hn
  have hgtsize : (laneLine lv lane).card > size := by omega
  have hgt : laneBit (gt4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size)) lane = true := by
    rw [gt4_correct hl, cardVecOfPlanes_correct, val4_constVec4 hl hs]
    simp [hgtsize]
  have hmem : gt4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size) ∈
      rows.map (fun lv => gt4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size)) := by
    exact List.mem_map.mpr ⟨lv, hlv, rfl⟩
  have hany : (rows.map (fun lv =>
      gt4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size))).any
      (fun x => laneBit x lane) = true := by
    exact List.any_eq_true.mpr ⟨_, hmem, hgt⟩
  have hfold : laneBit (sizeExceedPlane width rows size) lane = true := by
    unfold sizeExceedPlane
    rw [laneBit_foldOr]
    exact hany
  rw [hfold] at hbit
  cases hbit

theorem sizeExceedPlane_false_of_rows_le
    {width lane size : Nat} (hl : lane < width) (hs : size < 16)
    (rows : List (List Nat))
    (hle : ∀ lv ∈ rows, (laneLine lv lane).card ≤ size) :
    laneBit (sizeExceedPlane width rows size) lane = false := by
  cases hb : laneBit (sizeExceedPlane width rows size) lane
  · rfl
  · exfalso
    unfold sizeExceedPlane at hb
    rw [laneBit_foldOr] at hb
    rcases List.any_eq_true.mp hb with ⟨x, hx, hxbit⟩
    rw [List.mem_map] at hx
    rcases hx with ⟨lv, hlv, rfl⟩
    rw [gt4_correct hl, cardVecOfPlanes_correct, val4_constVec4 hl hs] at hxbit
    have hgt : (laneLine lv lane).card > size := of_decide_eq_true hxbit
    exact not_le_of_gt hgt (hle lv hlv)

/-- Take plane with explicit size dominance: no represented row may exceed the
candidate size, in addition to pair legality and tied-pass arithmetic. -/
def mixedTakePlane (width : Nat) (lineVertexPlanes : List (List Nat))
    (pairs : List (Nat × Nat)) (ics ams : List Nat) (mb : Vec4) (size : Nat) : Nat :=
  (bn (fullMask width) (sizeExceedPlane width lineVertexPlanes size)) &&&
    takePlane (fullMask width) lineVertexPlanes pairs ics ams mb

theorem scanPass_of_mixedTakePlane_true {width lane size : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat))
    (ics ams : List Nat) (mb : Vec4) (hlen : ics.length ≤ 15)
    (h : laneBit (mixedTakePlane width lineVertexPlanes pairs ics ams mb size) lane = true) :
    laneBit (scanPassPlane (fullMask width) ics ams mb) lane = true ∧
      laneBit (sizeExceedPlane width lineVertexPlanes size) lane = false ∧
      illegalVal lineVertexPlanes pairs lane = false := by
  unfold mixedTakePlane at h
  rw [laneBit_land, Bool.and_eq_true] at h
  rcases h with ⟨hsize, htake⟩
  have htakeparts := scanPass_of_takePlane_true hl lineVertexPlanes pairs ics ams mb hlen htake
  have hillegal := illegalVal_false_of_takePlane_true hl lineVertexPlanes pairs ics ams mb hlen htake
  rw [laneBit_bn (laneBit_fullMask hl)] at hsize
  have hszfalse : laneBit (sizeExceedPlane width lineVertexPlanes size) lane = false := by
    cases hb : laneBit (sizeExceedPlane width lineVertexPlanes size) lane
    · rfl
    · simp [hb] at hsize
  exact ⟨htakeparts, hszfalse, hillegal⟩

/-- Soundness of the fully derived mixed-size take plane.  Pair legality,
nonmembership, and size dominance are bitplane-derived.  The tied-pass branch is
proved either from the derived per-size argmax row or vacuously when the lane has
no row of the candidate size.  Cost remains an explicit arithmetic hypothesis. -/
theorem LaneInput.scanInsertionOK_of_derivedMixedTake_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13)) (pairs : List (Nat × Nat))
    (hlen : I.lineVertexPlanes.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hpairs : PairListComplete pairs x)
    (htake : laneBit (mixedTakePlane width I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
        (tmbDerived width I.lineVertexPlanes x.card) x.card) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  classical
  have hsx : x.card < 16 := by omega
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlen
  have hlics : (icPlanes' I.lineVertexPlanes (vertValList x)).length ≤ 15 := by
    simpa [LaneInput.lines, icPlanes'] using hlenlines
  obtain ⟨hpass, hszfalse, hillegal⟩ :=
    scanPass_of_mixedTakePlane_true hl I.lineVertexPlanes pairs
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card) hlics htake
  have hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1 :=
    pairLegal_of_illegalVal_false I.lineVertexPlanes pairs I.lane I.lines I.Fset x
      rfl I.lines_toFinset hpairs hillegal
  have hxnotFinset : x ∉ I.Fset := by
    intro hxmem
    have hcap := hpairLegal x hxmem
    rw [Finset.inter_self x] at hcap
    omega
  have hxnot : x ∉ I.lines := by
    intro hxmem
    exact hxnotFinset (by
      rw [← I.lines_toFinset]
      exact List.mem_toFinset.mpr hxmem)
  have hrowle : ∀ lv ∈ I.lineVertexPlanes,
      (laneLine lv I.lane).card ≤ x.card :=
    sizeDominates_of_sizeExceedPlane_false hl hsx I.lineVertexPlanes hszfalse
  have hsizeMax : SizeDominates I.Fset x := by
    intro m hm
    rw [← I.lines_toFinset] at hm
    have hmLines : m ∈ I.lines := List.mem_toFinset.mp hm
    rw [LaneInput.lines, List.mem_map] at hmLines
    rcases hmLines with ⟨lv, hlv, rfl⟩
    exact hrowle lv hlv
  by_cases htiedexists : ∃ lv ∈ I.lineVertexPlanes,
      (laneLine lv I.lane).card = x.card
  · have hndrows : (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).Nodup := by
      change I.lines.Nodup
      exact I.lines_nodup
    have hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
        val4 (baseVecOfRow I.lineVertexPlanes lv) I.lane =
          interCountList I.lines (laneLine lv I.lane) :=
      basecorrect_derived I.lineVertexPlanes I.lane hlen hndrows
    have htiedcons : ∀ lv ∈ I.lineVertexPlanes,
        tiedMaxLineConsistent (baseVecOfRow I.lineVertexPlanes lv)
          (tmbDerived width I.lineVertexPlanes x.card)
          (tamDerived width I.lineVertexPlanes lv x.card) I.lane
          (laneLine lv I.lane) x.card := by
      intro lv hlv
      exact tiedMaxLineConsistent_tamDerived hl hsx I.lineVertexPlanes hlv
    have hmax : ∀ i : Fin I.lines.length,
        (I.lines[i]).card = x.card →
          interCountList I.lines I.lines[i] ≤
            val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
      intro i htie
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
        val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane
      rw [hm]
      change interCountList I.lines (laneLine (I.lineVertexPlanes[i.val]) I.lane) ≤
        val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane
      rw [← hbase]
      exact hcons.1 (by
        have hmtie : (laneLine (I.lineVertexPlanes[i.val]) I.lane).card = x.card := by
          rw [← hm]
          exact htie
        exact hmtie)
    have hexists : ∃ i : Fin I.lines.length,
        (I.lines[i]).card = x.card ∧
          interCountList I.lines I.lines[i] =
            val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
      obtain ⟨lv, hlv, hcard, hbaseeq⟩ :=
        exists_tied_base_eq_tmbDerived hl hsx I.lineVertexPlanes htiedexists
      have hbasecorr := hbasecorrect lv hlv
      have hmemP : ∃ lv2 ∈ I.lineVertexPlanes,
          ((laneLine lv2 I.lane).card = x.card ∧
            interCountList I.lines (laneLine lv2 I.lane) =
              val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane) := by
        exact ⟨lv, hlv, hcard, by rw [← hbasecorr, hbaseeq]⟩
      exact (exists_laneLine_mem_iff_fin I.lineVertexPlanes I.lane
        (fun line => line.card = x.card ∧ interCountList I.lines line =
          val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane)).mp hmemP
    have ham : ∀ lv ∈ I.lineVertexPlanes,
        (laneBit (tamDerived width I.lineVertexPlanes lv x.card) I.lane = true) ↔
          (laneLine lv I.lane).card = x.card ∧
            interCountList I.lines (laneLine lv I.lane) =
              val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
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
    exact LaneInput.scanInsertionOK_of_scanPassPlane_lane I hl
      (fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card) x
      hxnotFinset hxnot hlenlines hsizeOk hpairLegal hcostOk hsizeMax
      hmax hexists ham hpass
  · have htiedVac : TiedPass I.Fset x := by
      intro m hm hmcard
      rw [← I.lines_toFinset] at hm
      have hmLines : m ∈ I.lines := List.mem_toFinset.mp hm
      rw [LaneInput.lines, List.mem_map] at hmLines
      rcases hmLines with ⟨lv, hlv, rfl⟩
      exfalso
      exact htiedexists ⟨lv, hlv, hmcard⟩
    exact {
      notMem := hxnotFinset
      sizeOk := hsizeOk
      pairLegal := hpairLegal
      costOk := hcostOk
      sizeMax := hsizeMax
      tiedPass := htiedVac
    }

/-- No-omission direction for the fully derived mixed-size take plane.  In the
vacuous tied case the derived maximum is zero and no argmax bit can fire, so the
scan-pass comparison is automatically true. -/
theorem LaneInput.mixedTakePlane_true_of_scanInsertionOK
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13)) (pairs : List (Nat × Nat))
    (hlen : I.lineVertexPlanes.length ≤ 15)
    (hpairsSound : PairListSound pairs x)
    (hscan : ScanInsertionOK I.Fset x) :
    laneBit (mixedTakePlane width I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
        (tmbDerived width I.lineVertexPlanes x.card) x.card) I.lane = true := by
  classical
  have hsx : x.card < 16 := by
    have hxc := hscan.sizeOk.2
    omega
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlen
  have hlics : (icPlanes' I.lineVertexPlanes (vertValList x)).length ≤ 15 := by
    simpa [LaneInput.lines, icPlanes'] using hlenlines
  have hrowle : ∀ lv ∈ I.lineVertexPlanes,
      (laneLine lv I.lane).card ≤ x.card := by
    intro lv hlv
    have hm : laneLine lv I.lane ∈ I.Fset := by
      rw [← I.lines_toFinset]
      apply List.mem_toFinset.mpr
      rw [LaneInput.lines]
      exact List.mem_map.mpr ⟨lv, hlv, rfl⟩
    exact hscan.sizeMax _ hm
  have hszfalse := sizeExceedPlane_false_of_rows_le hl hsx I.lineVertexPlanes hrowle
  have hillegal : illegalVal I.lineVertexPlanes pairs I.lane = false :=
    illegalVal_false_of_pairLegal I.lineVertexPlanes pairs I.lane I.lines I.Fset x
      rfl I.lines_toFinset hpairsSound hscan.pairLegal
  have hxnotList : x ∉ I.lines := by
    intro hx
    exact hscan.notMem (by
      rw [← I.lines_toFinset]
      exact List.mem_toFinset.mpr hx)
  have htiedIndex : IndexedTiedPass I.lines x :=
    (indexedTiedPass_iff_tiedPass I.lines I.Fset x I.lines_nodup I.lines_toFinset).mpr hscan.tiedPass
  have hndrows : (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).Nodup := by
    change I.lines.Nodup
    exact I.lines_nodup
  have hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseVecOfRow I.lineVertexPlanes lv) I.lane =
        interCountList I.lines (laneLine lv I.lane) :=
    basecorrect_derived I.lineVertexPlanes I.lane hlen hndrows
  have htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseVecOfRow I.lineVertexPlanes lv)
        (tmbDerived width I.lineVertexPlanes x.card)
        (tamDerived width I.lineVertexPlanes lv x.card) I.lane
        (laneLine lv I.lane) x.card := by
    intro lv hlv
    exact tiedMaxLineConsistent_tamDerived hl hsx I.lineVertexPlanes hlv
  have hpass : laneBit (scanPassPlane (fullMask width)
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card)) I.lane = true := by
    by_cases htiedexists : ∃ lv ∈ I.lineVertexPlanes,
        (laneLine lv I.lane).card = x.card
    · have hmax : ∀ i : Fin I.lines.length,
          (I.lines[i]).card = x.card →
            interCountList I.lines I.lines[i] ≤
              val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
        intro i htie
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
          val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane
        rw [hm]
        change interCountList I.lines (laneLine (I.lineVertexPlanes[i.val]) I.lane) ≤
          val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane
        rw [← hbase]
        exact hcons.1 (by
          have hmtie : (laneLine (I.lineVertexPlanes[i.val]) I.lane).card = x.card := by
            rw [← hm]
            exact htie
          exact hmtie)
      have hexists : ∃ i : Fin I.lines.length,
          (I.lines[i]).card = x.card ∧
            interCountList I.lines I.lines[i] =
              val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
        obtain ⟨lv, hlv, hcard, hbaseeq⟩ :=
          exists_tied_base_eq_tmbDerived hl hsx I.lineVertexPlanes htiedexists
        have hbasecorr := hbasecorrect lv hlv
        have hmemP : ∃ lv2 ∈ I.lineVertexPlanes,
            ((laneLine lv2 I.lane).card = x.card ∧
              interCountList I.lines (laneLine lv2 I.lane) =
                val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane) := by
          exact ⟨lv, hlv, hcard, by rw [← hbasecorr, hbaseeq]⟩
        exact (exists_laneLine_mem_iff_fin I.lineVertexPlanes I.lane
          (fun line => line.card = x.card ∧ interCountList I.lines line =
            val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane)).mp hmemP
      have ham : ∀ lv ∈ I.lineVertexPlanes,
          (laneBit (tamDerived width I.lineVertexPlanes lv x.card) I.lane = true) ↔
            (laneLine lv I.lane).card = x.card ∧
              interCountList I.lines (laneLine lv I.lane) =
                val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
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
      exact scanPassPlane_true_of_indexedTiedPass_aligned hl I.lineVertexPlanes
        (fun lv => tamDerived width I.lineVertexPlanes lv x.card)
        (tmbDerived width I.lineVertexPlanes x.card) x
        hxnotList hlenlines hmax hexists ham htiedIndex
    · have htiedbasezero : ∀ v ∈ I.lineVertexPlanes.map
          (fun lv => tiedBaseVecOfRow width I.lineVertexPlanes lv x.card),
          val4 v I.lane = 0 := by
        intro v hv
        rw [List.mem_map] at hv
        rcases hv with ⟨lv, hlv, rfl⟩
        rw [tiedBaseVecOfRow, val4_maskVec4]
        have htiefalse : laneBit (sizeTiePlane width lv x.card) I.lane = false := by
          cases hb : laneBit (sizeTiePlane width lv x.card) I.lane
          · rfl
          · exfalso
            have hc := sizeTiePlane_correct hl hsx lv
            rw [hc] at hb
            exact htiedexists ⟨lv, hlv, of_decide_eq_true hb⟩
        simp [htiefalse]
      have hmaxzero : maxValList (I.lineVertexPlanes.map
          (fun lv => tiedBaseVecOfRow width I.lineVertexPlanes lv x.card)) I.lane = 0 :=
        maxValList_eq_zero_of_forall _ _ htiedbasezero
      have hmbzero : val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane = 0 := by
        unfold tmbDerived
        rw [val4_max4List hl]
        exact hmaxzero
      have hamvac : ∀ lv ∈ I.lineVertexPlanes,
          (laneBit (tamDerived width I.lineVertexPlanes lv x.card) I.lane = true) ↔
            ((laneLine lv I.lane).card = x.card ∧
              interCountList I.lines (laneLine lv I.lane) =
                val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane) := by
        intro lv hlv
        constructor
        · intro hb
          have hboth := (htiedcons lv hlv).2.mp hb
          exact False.elim (htiedexists ⟨lv, hlv, hboth.2⟩)
        · intro hboth
          exact False.elim (htiedexists ⟨lv, hlv, hboth.1⟩)
      have hhitiff :=
        hitMaxVal_aligned_iff_exists I.lineVertexPlanes I.lane x
          (fun lv => tamDerived width I.lineVertexPlanes lv x.card)
          (fun lv => (laneLine lv I.lane).card = x.card ∧
            interCountList I.lines (laneLine lv I.lane) =
              val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane) hamvac
      have hhitfalse : hitMaxVal
          (icPlanes' I.lineVertexPlanes (vertValList x))
          (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
          I.lane = false := by
        cases hh : hitMaxVal (icPlanes' I.lineVertexPlanes (vertValList x))
          (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card) I.lane
        · rfl
        · exfalso
          rcases (hhitiff.mp hh) with ⟨lv, hlv, -, hcard, -⟩
          exact htiedexists ⟨lv, hlv, hcard⟩
      have hform := scanPassPlane_correct hl
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
        (tmbDerived width I.lineVertexPlanes x.card) hlics
      have hor : countVal (icPlanes' I.lineVertexPlanes (vertValList x)) I.lane >
          val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane ∨
        (countVal (icPlanes' I.lineVertexPlanes (vertValList x)) I.lane =
          val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane ∧
          hitMaxVal (icPlanes' I.lineVertexPlanes (vertValList x))
            (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
            I.lane = false) := by
        cases hc : countVal (icPlanes' I.lineVertexPlanes (vertValList x)) I.lane
        · right
          constructor
          · rw [hmbzero]
          · exact hhitfalse
        · left
          omega
      rw [hform]
      simp [hor]
  have htakebit : laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card)) I.lane = true := by
    have htakecorrect := takePlane_correct hl I.lineVertexPlanes pairs
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card) hlics
    have hscanform := scanPassPlane_correct hl
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card) hlics
    rw [htakecorrect]
    rw [hscanform] at hpass
    simp [hillegal, hpass]
  unfold mixedTakePlane
  rw [laneBit_land, Bool.and_eq_true]
  constructor
  · rw [laneBit_bn (laneBit_fullMask hl), hszfalse]
    rfl
  · exact htakebit

#print axioms LaneInput.scanInsertionOK_of_derivedMixedTake_lane
#print axioms LaneInput.mixedTakePlane_true_of_scanInsertionOK

end BitplaneDerivedMixedTake
