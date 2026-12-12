import BitplaneBucket31Compute
import BitplaneLaneVaryingReference
import L3Bucket31Coverage
import SizeInterScanSemantics
import Mathlib.Tactic.FinCases

namespace BitplaneBucket31Semantic

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality
open BitplaneScanLogic BitplaneLaneGeometry BitplaneLaneVaryingPerm BitplaneFamilySetEquality
open BitplaneBucket31Compute BitplaneLaneVaryingReference BitplaneLaneVaryingPerm MaskReferenceBridge PermutationNoOmission PermutationAction BiglineFamilyBasic SizeInterScanSemantics SizeInterMaximality
open L3Bucket31Coverage Finset E19Atomic E19AtomicMask

def b31Fam : Finset (Finset (Fin 13)) := {bucket31Line}

theorem mask31_testBit_lt5 (v : Fin 13) :
    (31 : Nat).testBit v.val = decide (v.val < 5) := by
  fin_cases v <;> decide

theorem laneLine_b31ParentPlanes {width lane : Nat} (hl : lane < width) :
    laneLine (b31ParentPlanes width) lane = bucket31Line := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  ext v
  simp [b31ParentPlanes, constVertexPlanes, laneLine, bucket31Line, laneBit, mask31_testBit_lt5]
  by_cases hv : v.val < 5
  · simp [hv]
    exact laneBit_fullMask hl
  · simp [hv]

#print axioms laneLine_b31ParentPlanes


theorem card_eq5_and_inter_le1_of_b31CandidateScanPlane
    {width lane : Nat} (hl : lane < width) (cv : List Nat)
    (hscan : laneBit (b31CandidateScanPlane width cv) lane = true) :
    (laneLine cv lane).card = 5 ∧
      ((laneLine cv lane) ∩ bucket31Line).card ≤ 1 := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  have h0 := hscan
  unfold b31CandidateScanPlane at h0
  rw [laneBit_land, Bool.and_eq_true] at h0
  have hsizebit := h0.1
  have hinterbit := h0.2
  have hsize : (laneLine cv lane).card = 5 := by
    rw [eq4_correct hl, cardVecOfPlanes_correct,
      val4_constVec4 hl (by omega : 5 < 16)] at hsizebit
    exact of_decide_eq_true hsizebit
  have hinter : ((laneLine cv lane) ∩ bucket31Line).card ≤ 1 := by
    unfold le1Plane at hinterbit
    rw [laneBit_bn hf] at hinterbit
    have hgtfalse : laneBit (gt4 (fullMask width)
        (count4 (overlapPlanes (b31ParentPlanes width) cv)) (constVec4 width 1)) lane = false := by
      cases hb : laneBit (gt4 (fullMask width)
        (count4 (overlapPlanes (b31ParentPlanes width) cv)) (constVec4 width 1)) lane
      · rfl
      · rw [hb] at hinterbit
        contradiction
    have hgt := gt4_correct hl (count4 (overlapPlanes (b31ParentPlanes width) cv))
      (constVec4 width 1)
    rw [hgt] at hgtfalse
    have hlen : (overlapPlanes (b31ParentPlanes width) cv).length ≤ 15 := by
      simp [overlapPlanes]
    have hcnt : val4 (count4 (overlapPlanes (b31ParentPlanes width) cv)) lane =
        countVal (overlapPlanes (b31ParentPlanes width) cv) lane :=
      count4_correct_of_length_le_15 _ lane hlen
    rw [hcnt, val4_constVec4 hl (by omega : 1 < 16)] at hgtfalse
    have hcard := countVal_overlapPlanes_eq_card_inter (b31ParentPlanes width) cv lane
    rw [hcard] at hgtfalse
    have hparent := laneLine_b31ParentPlanes hl
    have hswap : (laneLine (b31ParentPlanes width) lane ∩ laneLine cv lane) =
        (laneLine cv lane ∩ bucket31Line) := by
      rw [Finset.inter_comm, hparent]
    rw [hswap] at hgtfalse
    have hnot : ¬ ((laneLine cv lane ∩ bucket31Line).card > 1) :=
      of_decide_eq_false hgtfalse
    omega
  exact ⟨hsize, hinter⟩

#print axioms card_eq5_and_inter_le1_of_b31CandidateScanPlane

theorem b31CandidateScanPlane_lane_of_card5_inter
    {width lane : Nat} (hl : lane < width) (cv : List Nat)
    (hcard : (laneLine cv lane).card = 5)
    (hinter : ((laneLine cv lane) ∩ bucket31Line).card ≤ 1) :
    laneBit (b31CandidateScanPlane width cv) lane = true := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold b31CandidateScanPlane
  rw [laneBit_land, Bool.and_eq_true]
  constructor
  · rw [eq4_correct hl, cardVecOfPlanes_correct,
      val4_constVec4 hl (by omega : 5 < 16)]
    simp [hcard]
  · unfold le1Plane
    rw [laneBit_bn hf]
    have hlen : (overlapPlanes (b31ParentPlanes width) cv).length ≤ 15 := by
      simp [overlapPlanes]
    have hcnt : val4 (count4 (overlapPlanes (b31ParentPlanes width) cv)) lane =
        countVal (overlapPlanes (b31ParentPlanes width) cv) lane :=
      count4_correct_of_length_le_15 _ lane hlen
    have hswap : (laneLine (b31ParentPlanes width) lane ∩ laneLine cv lane) =
        (laneLine cv lane ∩ bucket31Line) := by
      rw [Finset.inter_comm, laneLine_b31ParentPlanes hl]
    have hnotgt : ¬ ((laneLine (b31ParentPlanes width) lane ∩ laneLine cv lane).card > 1) := by
      rw [hswap]
      omega
    rw [gt4_correct hl, hcnt, val4_constVec4 hl (by omega : 1 < 16),
      countVal_overlapPlanes_eq_card_inter]
    simp [hnotgt]

#print axioms b31CandidateScanPlane_lane_of_card5_inter

theorem scanInsertionOK_bucket31_of_card5_inter
    (x : Finset (Fin 13))
    (hcard : x.card = 5) (hinter : (x ∩ bucket31Line).card ≤ 1) :
    ScanInsertionOK b31Fam x := by
  have hpcard : bucket31Line.card = 5 := by
    decide +kernel
  have hcostx : lineCost x = 9 := by
    unfold lineCost
    rw [hcard]
  have hcostp : lineCost bucket31Line = 9 := by
    unfold lineCost
    rw [hpcard]
  have hxnot : x ∉ b31Fam := by
    intro hx
    have hxeq : x = bucket31Line := by
      simpa [b31Fam] using hx
    subst x
    rw [Finset.inter_self] at hinter
    omega
  refine {
    notMem := hxnot
    sizeOk := by omega
    pairLegal := by
      intro m hm
      have hmEq : m = bucket31Line := by
        simpa [b31Fam] using hm
      subst m
      exact hinter
    costOk := by
      have hfam : familyCost b31Fam = 9 := by
        simp [familyCost, b31Fam, hcostp]
      rw [hcostx, hfam]
      omega
    sizeMax := by
      intro m hm
      have hmEq : m = bucket31Line := by
        simpa [b31Fam] using hm
      subst m
      omega
    tiedPass := by
      intro m hm hcardm
      have hmEq : m = bucket31Line := by
        simpa [b31Fam] using hm
      subst m
      have hxne : x ≠ bucket31Line := by
        intro h
        exact hxnot (by rw [h]; simp [b31Fam])
      have hleft : interCount b31Fam x =
          (if Intersects bucket31Line x then 1 else 0) := by
        unfold interCount
        simp only [b31Fam, Finset.sum_singleton]
        have hpne : bucket31Line ≠ x := Ne.symm hxne
        by_cases hi : Intersects bucket31Line x
        · simp [hpne, hi]
        · simp [hi]
      have hright : interCount b31Fam bucket31Line = 0 := by
        unfold interCount
        simp only [b31Fam, Finset.sum_singleton]
        simp
      rw [hleft, hright]
      by_cases hi : Intersects bucket31Line x <;> simp [hi]
  }

#print axioms scanInsertionOK_bucket31_of_card5_inter


theorem laneLine_constVertexPlanes {width lane mask : Nat} (hl : lane < width) :
    laneLine (constVertexPlanes width mask) lane = decode 13 mask := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  ext v
  simp [constVertexPlanes, laneLine, decode, laneBit]
  by_cases hb : mask.testBit v.val
  · simp [hb]
    exact laneBit_fullMask hl
  · simp [hb]

#print axioms laneLine_constVertexPlanes

theorem laneBit_selectPlane {width lane sel yes no : Nat} (hl : lane < width) :
    laneBit (selectPlane (fullMask width) sel yes no) lane =
      (if laneBit sel lane then laneBit yes lane else laneBit no lane) := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold selectPlane
  rw [laneBit_lor, laneBit_land, laneBit_land, laneBit_bn hf]
  cases hs : laneBit sel lane <;> cases hy : laneBit yes lane <;> cases hn : laneBit no lane <;> simp [hs, hy, hn]

#print axioms laneBit_selectPlane


theorem laneLine_selectVertexPlanes {width lane : Nat} (hl : lane < width)
    (sel : Nat) (yes no : List Nat) :
    laneLine (selectVertexPlanes (fullMask width) sel yes no) lane =
      (if laneBit sel lane then laneLine yes lane else laneLine no lane) := by
  ext v
  rw [mem_laneLine]
  have hg : (selectVertexPlanes (fullMask width) sel yes no).getD v.val 0 =
      selectPlane (fullMask width) sel (yes.getD v.val 0) (no.getD v.val 0) := by
    unfold selectVertexPlanes
    simpa using List.getD_map (List.range 13) 0 (fun z =>
      selectPlane (fullMask width) sel (yes.getD z 0) (no.getD z 0))
  rw [hg, laneBit_selectPlane hl]
  cases hs : laneBit sel lane
  · simp [hs, mem_laneLine]
  · simp [hs, mem_laneLine]

#print axioms laneLine_selectVertexPlanes


theorem b31TargetFamily_eq_child_rows {width lane : Nat} (hl : lane < width) (sel : Nat) :
    ((b31TargetPlanes width sel).map fun lv => laneLine lv lane).toFinset =
      (if laneBit sel lane then
        (([31, 992] : List Nat).map fun m => decode 13 m).toFinset
      else
        (([31, 481] : List Nat).map fun m => decode 13 m).toFinset) := by
  cases hs : laneBit sel lane
  · simp [b31TargetPlanes, hs, laneLine_selectVertexPlanes hl,
      laneLine_constVertexPlanes hl]
  · simp [b31TargetPlanes, hs, laneLine_selectVertexPlanes hl,
      laneLine_constVertexPlanes hl]

#print axioms b31TargetFamily_eq_child_rows


theorem scanInsertionOK_of_b31CandidateScanPlane_lane
    {width lane : Nat} (hl : lane < width) (cv : List Nat)
    (hscan : laneBit (b31CandidateScanPlane width cv) lane = true) :
    ScanInsertionOK b31Fam (laneLine cv lane) := by
  rcases card_eq5_and_inter_le1_of_b31CandidateScanPlane hl cv hscan with ⟨hcard, hinter⟩
  exact scanInsertionOK_bucket31_of_card5_inter _ hcard hinter

#print axioms scanInsertionOK_of_b31CandidateScanPlane_lane

theorem certOrbit_of_laneVaryingUnorderedReference
    (Certified : Finset (Finset (Fin 13)) → Prop)
    {width lane : Nat} (hl : lane < width)
    (queryRows targetRows : List (List Nat)) (pdigs : List (List Nat))
    (hlenpdigs : pdigs.length = 13)
    (hpermvalid : laneBit (permValidPlane (fullMask width) pdigs) lane = true)
    (hseteq : laneBit (familySetEqPlane (fullMask width)
      (muxRowsPlanes (fullMask width) queryRows pdigs) targetRows) lane = true)
    (hrep : Certified ((targetRows.map fun lv => laneLine lv lane).toFinset)) :
    CertOrbit Certified ((queryRows.map fun lv => laneLine lv lane).toFinset) := by
  rcases exists_equiv_of_permValidPlane hl hlenpdigs hpermvalid with ⟨e, he⟩
  have hrow : ∀ lv ∈ queryRows,
      laneLine (muxRowPlanes (fullMask width) lv pdigs) lane =
        (laneLine lv lane).map e.symm.toEmbedding := by
    intro lv hlv
    exact laneLine_muxRowPlanes_eq_perm_symm_of_digitEquiv hl lv hlenpdigs hpermvalid e he
  have hperm := permFamily_symm_maskFamily_muxRows e queryRows pdigs hrow
  rw [maskFamily_masksAtPlanes, maskFamily_masksAtPlanes] at hperm
  have hset := laneLines_toFinset_eq_of_laneBit_familySetEqPlane hl hseteq
  have hmap : permFamily e.symm ((queryRows.map fun lv => laneLine lv lane).toFinset) =
      ((targetRows.map fun lv => laneLine lv lane).toFinset) := by
    rw [hperm, hset]
  exact certOrbit_of_referenceEdge Certified e.symm hrep hmap

#print axioms certOrbit_of_laneVaryingUnorderedReference


theorem queryFamily_b31_eq_insert {width lane : Nat} (hl : lane < width) (cv : List Nat) :
    (([b31ParentPlanes width, cv].map fun lv => laneLine lv lane).toFinset) =
      insert (laneLine cv lane) b31Fam := by
  ext y
  have hp := laneLine_b31ParentPlanes hl
  simp [b31Fam, hp]
  exact or_comm

#print axioms queryFamily_b31_eq_insert

theorem scan_and_certOrbit_insert_of_b31PlaneCheck_lane
    (Certified : Finset (Finset (Fin 13)) → Prop)
    {width lane : Nat} (hl : lane < width)
    (active : Nat) (cv : List Nat) (pdigs : List (List Nat)) (childB : Nat)
    (hlenpdigs : pdigs.length = 13)
    (hrepA : Certified ((([31, 481] : List Nat).map fun m => decode 13 m).toFinset))
    (hrepB : Certified ((([31, 992] : List Nat).map fun m => decode 13 m).toFinset))
    (hcheck : laneBit (b31PlaneCheck width active cv pdigs childB) lane = true) :
    ScanInsertionOK b31Fam (laneLine cv lane) ∧
      CertOrbit Certified (insert (laneLine cv lane) b31Fam) := by
  have h0 := hcheck
  unfold b31PlaneCheck at h0
  rw [laneBit_land, Bool.and_eq_true] at h0
  rcases h0 with ⟨hleft, hactive⟩
  rw [laneBit_land, Bool.and_eq_true] at hleft
  rcases hleft with ⟨hleft2, hfam⟩
  rw [laneBit_land, Bool.and_eq_true] at hleft2
  rcases hleft2 with ⟨hscan, hperm⟩
  have hscanok := scanInsertionOK_of_b31CandidateScanPlane_lane hl cv hscan
  have htargetcert : Certified (((b31TargetPlanes width childB).map fun lv => laneLine lv lane).toFinset) := by
    have ht := b31TargetFamily_eq_child_rows hl childB
    cases hs : laneBit childB lane
    · rw [ht]
      simp [hs]
      exact hrepA
    · rw [ht]
      simp [hs]
      exact hrepB
  have hc := certOrbit_of_laneVaryingUnorderedReference Certified hl
    [b31ParentPlanes width, cv] (b31TargetPlanes width childB) pdigs
    hlenpdigs hperm hfam htargetcert
  rw [queryFamily_b31_eq_insert hl cv] at hc
  exact ⟨hscanok, hc⟩

#print axioms scan_and_certOrbit_insert_of_b31PlaneCheck_lane


/-- Pure Nat/Bool extraction of one vertex contribution to a 13-bit row mask. -/
def extractBit13 (lv : List Nat) (lane v : Nat) : Nat :=
  if laneBit (lv.getD v 0) lane then 1 <<< v else 0

/-- Pure Nat/Bool extraction of the 13-bit row mask at one lane. -/
def extractMask13 (lv : List Nat) (lane : Nat) : Nat :=
  extractBit13 lv lane 0 |||
    (extractBit13 lv lane 1 |||
      (extractBit13 lv lane 2 |||
        (extractBit13 lv lane 3 |||
          (extractBit13 lv lane 4 |||
            (extractBit13 lv lane 5 |||
              (extractBit13 lv lane 6 |||
                (extractBit13 lv lane 7 |||
                  (extractBit13 lv lane 8 |||
                    (extractBit13 lv lane 9 |||
                      (extractBit13 lv lane 10 |||
                        (extractBit13 lv lane 11 |||
                          extractBit13 lv lane 12)))))))))))

theorem laneBit_extractBit13 (lv : List Nat) (lane v j : Nat) :
    laneBit (extractBit13 lv lane v) j =
      (laneBit (lv.getD v 0) lane && decide (v = j)) := by
  unfold extractBit13
  cases h : laneBit (lv.getD v 0) lane
  · simp [laneBit]
  · simp [laneBit, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem laneBit_extractMask13 (lv : List Nat) (lane v : Nat) (hv : v < 13) :
    laneBit (extractMask13 lv lane) v = laneBit (lv.getD v 0) lane := by
  unfold extractMask13
  interval_cases v <;> simp [laneBit_lor, laneBit_extractBit13]

theorem extractBit13_lt_8192 (lv : List Nat) (lane v : Nat) (hv : v < 13) :
    extractBit13 lv lane v < 2 ^ 13 := by
  unfold extractBit13
  cases h : laneBit (lv.getD v 0) lane
  · simp
  · simp [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hv

theorem extractMask13_lt_8192 (lv : List Nat) (lane : Nat) :
    extractMask13 lv lane < 2 ^ 13 := by
  unfold extractMask13
  exact Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 0 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 1 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 2 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 3 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 4 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 5 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 6 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 7 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 8 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 9 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 10 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 11 (by decide))
      (extractBit13_lt_8192 lv lane 12 (by decide)))))))))))))

theorem extractMask13_high_testBit_false (lv : List Nat) (lane j : Nat) (hj : 13 ≤ j) :
    (extractMask13 lv lane).testBit j = false := by
  have hsmall : extractMask13 lv lane < 2 ^ j :=
    (extractMask13_lt_8192 lv lane).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  exact Nat.testBit_lt_two_pow hsmall

theorem encode_laneLine_eq_extractMask13 (lv : List Nat) (lane : Nat) :
    encode (laneLine lv lane) = extractMask13 lv lane := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 13
  · rw [Bool.eq_iff_iff]
    rw [testBit_encode (laneLine lv lane) ⟨j, hj⟩]
    have hx := laneBit_extractMask13 lv lane j hj
    rw [laneBit] at hx
    rw [hx]
    exact mem_laneLine lv lane ⟨j, hj⟩
  · have hjge : 13 ≤ j := Nat.le_of_not_lt hj
    have hsmall : encode (laneLine lv lane) < 2 ^ j :=
      (encode_lt _).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hjge)
    rw [Nat.testBit_lt_two_pow hsmall, extractMask13_high_testBit_false lv lane j hjge]

theorem laneLine_eq_decode_extractMask13 (lv : List Nat) (lane : Nat) :
    laneLine lv lane = decode 13 (extractMask13 lv lane) := by
  calc
    laneLine lv lane = decode 13 (encode (laneLine lv lane)) := (decode_encode _).symm
    _ = decode 13 (extractMask13 lv lane) := by rw [encode_laneLine_eq_extractMask13]

#print axioms encode_laneLine_eq_extractMask13
#print axioms laneLine_eq_decode_extractMask13

end BitplaneBucket31Semantic
