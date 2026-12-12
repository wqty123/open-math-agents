import BitplaneFixedColoringReflection
import BitplaneLaneVaryingPermMin
import BitplaneCyclicColoringCompute
import CyclicCoveredRoundRobinGlue

/-!
Lane-bit reflection for the optimized cyclic large/pair collision plane.
-/

namespace CyclicLargePairReflection

open BitplaneFixedColoringReflection BitplaneLaneVaryingPerm
open BitplaneCyclicColoringCompute
open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic E19Split
open CyclicPairColoringBackbone LowcliqueCyclicRoundRobinGlue

theorem lor_eq_zero_iff {a b : Nat} : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
    · have hi := congrArg (fun x : Nat => x.testBit i) h
      rw [Nat.testBit_or] at hi
      simp at hi
      exact by simpa using hi.1
    · have hi := congrArg (fun x : Nat => x.testBit i) h
      rw [Nat.testBit_or] at hi
      simp at hi
      exact by simpa using hi.2
  · intro h
    simp [h.1, h.2]

theorem laneBit_foldOrB_false_all (xs : List Nat) (lane : Nat)
    (h : laneBit (foldOrB xs) lane = false) :
    ∀ x ∈ xs, laneBit x lane = false := by
  rw [laneBit_foldOrB] at h
  rw [List.any_eq_false] at h
  intro x hx
  have hn := h x hx
  cases hb : laneBit x lane
  · rfl
  · contradiction

theorem laneBit_colorEqConstPlane_eq_digitEqPlane {width lane : Nat} (hl : lane < width)
    (bits : List Nat) (x : Nat) :
    laneBit (colorEqConstPlane (fullMask width) bits x) lane =
      laneBit (digitEqPlane (fullMask width) bits x) lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold colorEqConstPlane digitEqPlane bvNot bn
  rw [show List.range 4 = [0,1,2,3] by rfl]
  simp [foldAnd, laneBit_land, hf, getN_eq_listGetD]
  ac_rfl

theorem laneBit_colorEqConstPlane_true_iff {width lane : Nat} (hl : lane < width)
    (bits : List Nat) (x : Nat) (hx : x < 16) :
    laneBit (colorEqConstPlane (fullMask width) bits x) lane = true ↔
      digitVal4 bits lane = x := by
  rw [laneBit_colorEqConstPlane_eq_digitEqPlane hl bits x]
  exact laneBit_digitEqPlane_iff hl bits x hx

theorem coverPairPlanes_getD_of_zip {slots : List (List Nat)} {ij : Nat × Nat} {qi : Nat}
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx) :
    (coverPairPlanes slots).getD qi 0 = coverPairGo ij.1 ij.2 slots := by
  have hs : (pairIndicesB 13)[qi]? = some ij := by
    have hz := (List.mem_zipIdx_iff_getElem?.mp hzip)
    simpa using hz
  obtain ⟨hq, hget⟩ := List.getElem?_eq_some_iff.mp hs
  unfold coverPairPlanes
  have hqmap : qi < ((pairIndicesB 13).map fun ij => coverPairGo ij.1 ij.2 slots).length := by
    simpa using hq
  rw [List.getD_eq_getElem _ 0 hqmap]
  rw [List.getElem_map]
  exact congrArg (fun x => coverPairGo x.1 x.2 slots) hget

theorem largePairBad_item_false {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat)) (covers : List Nat)
    (hzero : laneBit (largePairBadPlane (fullMask width) slots colors covers) lane = false)
    {si qi : Nat} {ij : Nat × Nat}
    (hsi : si < slots.length)
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx) :
    laneBit
      ((((getN (slots.getD si []) ij.1) ||| (getN (slots.getD si []) ij.2)) &&&
        bvNot (fullMask width) (covers.getD qi 0)) &&&
        colorEqConstPlane (fullMask width) (colors.getD si []) ((ij.1 + ij.2) % 13))
      lane = false := by
  unfold largePairBadPlane at hzero
  apply laneBit_foldOrB_false_all _ lane hzero
  rw [List.mem_flatMap]
  refine ⟨si, List.mem_range.mpr hsi, ?_⟩
  rw [List.mem_map]
  refine ⟨(ij, qi), hzip, ?_⟩
  rfl

theorem digit_ne_of_largePairBad_hit_active {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat)) (covers : List Nat)
    (hzero : laneBit (largePairBadPlane (fullMask width) slots colors covers) lane = false)
    {si qi : Nat} {ij : Nat × Nat}
    (hsi : si < slots.length)
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx)
    (hhit : laneBit ((getN (slots.getD si []) ij.1) ||| (getN (slots.getD si []) ij.2)) lane = true)
    (hactive : laneBit (bvNot (fullMask width) (covers.getD qi 0)) lane = true) :
    digitVal4 (colors.getD si []) lane ≠ (ij.1 + ij.2) % 13 := by
  have hitem := largePairBad_item_false hl slots colors covers hzero hsi hzip
  intro heq
  have hcol : laneBit (colorEqConstPlane (fullMask width) (colors.getD si [])
      ((ij.1 + ij.2) % 13)) lane = true := by
    apply (laneBit_colorEqConstPlane_true_iff hl (colors.getD si [])
      ((ij.1 + ij.2) % 13) (by omega : (ij.1 + ij.2) % 13 < 16)).mpr
    exact heq
  rw [laneBit_land, laneBit_land] at hitem
  simp at hitem
  have hcf := hitem hhit hactive
  have hcf0 : laneBit (colorEqConstPlane (fullMask width) (colors.getD si []) ((ij.1 + ij.2) % 13)) lane = false := hcf
  rw [hcf0] at hcol
  contradiction


theorem pair_mem_of_zip {ij : Nat × Nat} {qi : Nat}
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx) :
    ij.1 < 13 ∧ ij.1 < ij.2 ∧ ij.2 < 13 := by
  have hs : (pairIndicesB 13)[qi]? = some ij := by
    have hz := (List.mem_zipIdx_iff_getElem?.mp hzip)
    simpa using hz
  obtain ⟨hq, hget⟩ := List.getElem?_eq_some_iff.mp hs
  have hmem : ij ∈ pairIndicesB 13 := by
    rw [← hget]
    exact List.getElem_mem hq
  have hmemr : ij ∈ rowIndexPairsB 13 := by
    change ij ∈ pairIndicesB 13
    exact hmem
  exact mem_rowIndexPairsB.mp hmemr

theorem active_of_coverCount_zero {width lane qi : Nat} {ij : Nat × Nat}
    (hl : lane < width) (slots : List (List Nat)) (covers : List Nat)
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx)
    (hcovers : covers = coverPairPlanes slots)
    (hcover : coverCount (laneMasksOfPlanes slots lane) (pairMask (ij.1, ij.2)) = 0) :
    laneBit (bvNot (fullMask width) (covers.getD qi 0)) lane = true := by
  have hb := pair_mem_of_zip hzip
  have hactive0 : laneBit (bvNot (fullMask width) (coverPairGo ij.1 ij.2 slots)) lane = true :=
    (pairSlot_active_iff_coverCount_zero (bigSlots := slots) hl
      (by omega : ij.1 < 13) (by omega : ij.2 < 13)).mpr hcover
  have hceq := coverPairPlanes_getD_of_zip (slots:=slots) hzip
  rw [hcovers, hceq]
  exact hactive0

theorem endpoint_mem_of_largePair_hit {width lane si : Nat} {ij : Nat × Nat}
    (slots : List (List Nat))
    (hhit : laneBit ((getN (slots.getD si []) ij.1) |||
      (getN (slots.getD si []) ij.2)) lane = true)
    (hpair : ij.1 < ij.2 ∧ ij.2 < 13) :
    (⟨ij.1, by omega⟩ : Fin 13) ∈ laneLineC (slots.getD si []) lane ∨
      (⟨ij.2, by omega⟩ : Fin 13) ∈ laneLineC (slots.getD si []) lane := by
  rw [laneBit_lor, Bool.or_eq_true] at hhit
  rcases hhit with h | h
  · left
    exact (mem_laneLineC (slots.getD si []) lane ⟨ij.1, by omega⟩).mpr h
  · right
    exact (mem_laneLineC (slots.getD si []) lane ⟨ij.2, by omega⟩).mpr h

theorem digit_ne_of_largePairBad_uncovered_hit {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat)) (covers : List Nat)
    (hzero : laneBit (largePairBadPlane (fullMask width) slots colors covers) lane = false)
    {si qi : Nat} {ij : Nat × Nat}
    (hsi : si < slots.length)
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx)
    (hcovers : covers = coverPairPlanes slots)
    (hcover : coverCount (laneMasksOfPlanes slots lane) (pairMask (ij.1, ij.2)) = 0)
    (hhit : laneBit ((getN (slots.getD si []) ij.1) |||
      (getN (slots.getD si []) ij.2)) lane = true) :
    digitVal4 (colors.getD si []) lane ≠ (ij.1 + ij.2) % 13 := by
  have hactive := active_of_coverCount_zero hl slots covers hzip hcovers hcover
  exact digit_ne_of_largePairBad_hit_active hl slots colors covers hzero hsi hzip hhit hactive

#print axioms digit_ne_of_largePairBad_uncovered_hit



theorem zip_mem_of_mem_pairIndices {ij : Nat × Nat}
    (hmem : ij ∈ pairIndicesB 13) :
    ∃ qi, (ij, qi) ∈ (pairIndicesB 13).zipIdx := by
  rw [List.mem_iff_getElem?] at hmem
  obtain ⟨qi, hq⟩ := hmem
  refine ⟨qi, ?_⟩
  rw [List.mem_zipIdx_iff_getElem?]
  exact hq

theorem conflictVal_false_of_no_covering_slot (rows : List (List Nat)) (lane u v : Nat)
    (hno : ∀ lv ∈ rows, ¬
      ((laneBit (lv.getD u 0) lane = true) ∧ (laneBit (lv.getD v 0) lane = true))) :
    BitplaneScanLogic.conflictVal rows u v lane = false := by
  rw [BitplaneScanLogic.conflictVal, List.any_eq_false]
  intro lv hlv hctr
  rw [Bool.and_eq_true] at hctr
  exact hno lv hlv hctr

#print axioms conflictVal_false_of_no_covering_slot



theorem pairMask_comm (i j : Nat) : pairMask (i, j) = pairMask (j, i) := by
  unfold pairMask bit
  rw [Nat.or_comm]

theorem cyclic_collision_impossible_ordered {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hzero : laneBit (largePairBadPlane (fullMask width) slots colors
      (coverPairPlanes slots)) lane = false)
    {si : Nat} (hsi : si < slots.length)
    {x y c : Fin 13} (hxy : x.val < y.val)
    (hcover : coverCount (laneMasksOfPlanes slots lane) (pairMask (x.val, y.val)) = 0)
    (hhitpair : laneBit ((getN (slots.getD si []) x.val) |||
      (getN (slots.getD si []) y.val)) lane = true)
    (hcol : digitVal4 (colors.getD si []) lane = c.val)
    (hsum : (x.val + y.val) % 13 = c.val) : False := by
  let ij : Nat × Nat := (x.val, y.val)
  have hmem : ij ∈ pairIndicesB 13 := by
    change ij ∈ rowIndexPairsB 13
    exact mem_rowIndexPairsB.mpr ⟨x.isLt, hxy, y.isLt⟩
  obtain ⟨qi, hzip⟩ := zip_mem_of_mem_pairIndices hmem
  have hhit : laneBit ((getN (slots.getD si []) ij.1) |||
      (getN (slots.getD si []) ij.2)) lane = true := by
    simpa [ij] using hhitpair
  have hne := digit_ne_of_largePairBad_uncovered_hit hl slots colors
    (coverPairPlanes slots) hzero hsi hzip rfl hcover hhit
  apply hne
  rw [hcol, hsum]

theorem cyclicPartner_covered_or_loop_of_largePairBad {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hzero : laneBit (largePairBadPlane (fullMask width) slots colors
      (coverPairPlanes slots)) lane = false)
    {si : Nat} (hsi : si < slots.length)
    {x c : Fin 13}
    (hx : x ∈ laneLineC (slots.getD si []) lane)
    (hcol : digitVal4 (colors.getD si []) lane = c.val) :
    cyclicPartner13 c x = x ∨
      ∃ lv ∈ slots, x ∈ laneLineC lv lane ∧ cyclicPartner13 c x ∈ laneLineC lv lane := by
  classical
  let y : Fin 13 := cyclicPartner13 c x
  by_cases hloop : y = x
  · exact Or.inl hloop
  · right
    by_contra hnone
    have hnoslots : ∀ lv ∈ slots, ¬
        ((laneBit (lv.getD x.val 0) lane = true) ∧
          (laneBit (lv.getD y.val 0) lane = true)) := by
      intro lv hlv hboth
      apply hnone
      refine ⟨lv, hlv, ?_, ?_⟩
      · rw [mem_laneLineC, getN_eq_listGetD]
        exact hboth.1
      · rw [mem_laneLineC, getN_eq_listGetD]
        exact hboth.2
    have hconf := conflictVal_false_of_no_covering_slot slots lane x.val y.val hnoslots
    have hcovxy : coverCount (laneMasksOfPlanes slots lane) (pairMask (x.val, y.val)) = 0 :=
      (coverCount_laneMasks_eq_zero_iff_not_conflict slots lane x y).mpr hconf
    have hsumxy : (x.val + y.val) % 13 = c.val := by
      have hp := congrArg Fin.val (cycColor13_partner c x)
      rw [cycColor13_val] at hp
      simpa [y] using hp
    have hne : x ≠ y := fun h => hloop h.symm
    by_cases hxy : x.val < y.val
    · exact cyclic_collision_impossible_ordered hl slots colors hzero hsi hxy hcovxy
        (by
          have hxbit : laneBit (getN (slots.getD si []) x.val) lane = true :=
            (mem_laneLineC (slots.getD si []) lane x).mp hx
          rw [laneBit_lor, Bool.or_eq_true]
          left
          exact hxbit)
        hcol hsumxy
    · have hyx : y.val < x.val := by
        have hvalne : x.val ≠ y.val := by
          intro hv
          exact hne (Fin.ext hv)
        omega
      have hcovyx : coverCount (laneMasksOfPlanes slots lane) (pairMask (y.val, x.val)) = 0 := by
        rw [← pairMask_comm x.val y.val]
        exact hcovxy
      have hsumyx : (y.val + x.val) % 13 = c.val := by
        rw [Nat.add_comm]
        exact hsumxy
      exact cyclic_collision_impossible_ordered hl slots colors hzero hsi hyx hcovyx
        (by
          have hxbit : laneBit (getN (slots.getD si []) x.val) lane = true :=
            (mem_laneLineC (slots.getD si []) lane x).mp hx
          rw [laneBit_lor, Bool.or_eq_true]
          right
          exact hxbit)
        hcol hsumyx

#print axioms cyclicPartner_covered_or_loop_of_largePairBad



theorem bval_eq_toNat (b : Bool) : BitplaneCount4.bval b = b.toNat := by
  cases b <;> rfl

theorem laneColorCB_eq_digitVal4 (cb : List Nat) (lane : Nat) :
    laneColorCB cb lane = digitVal4 cb lane := by
  simp [laneColorCB, digitVal4, getN_eq_listGetD, bval_eq_toNat]

theorem laneLines_disjoint_of_largeLargeBad_zero {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hzero : largeLargeBadPlane (fullMask width) slots colors = 0)
    {si sj : Nat} (hsj : si < sj) (hj : sj < slots.length)
    (hcolor : digitVal4 (colors.getD si []) lane = digitVal4 (colors.getD sj []) lane) :
    laneLineC (slots.getD si []) lane ∩ laneLineC (slots.getD sj []) lane = ∅ := by
  have hp : pairwiseCollisionPlane (fullMask width) slots colors = 0 := hzero
  have hfalse := pairCollision_false_of_zero hl slots colors hp hsj hj
  have hclane : laneColorCB (colors.getD si []) lane = laneColorCB (colors.getD sj []) lane := by
    rw [laneColorCB_eq_digitVal4, laneColorCB_eq_digitVal4]
    exact hcolor
  exact inter_empty_of_pairCollision_false hl
    (slots.getD si []) (colors.getD si []) (slots.getD sj []) (colors.getD sj [])
    hfalse hclane

theorem digitVal_lt13_of_invalidColors_zero {width lane : Nat} (hl : lane < width)
    (colors : List (List Nat))
    (hzero : invalidColorsPlane (fullMask width) colors = 0)
    {si : Nat} (hi : si < colors.length) :
    digitVal4 (colors.getD si []) lane < 13 := by
  have hb := invalidColor_lt13_of_zero hl colors hzero hi
  rwa [← laneColorCB_eq_digitVal4]

#print axioms laneLines_disjoint_of_largeLargeBad_zero
#print axioms digitVal_lt13_of_invalidColors_zero


#print axioms digit_ne_of_largePairBad_hit_active

end CyclicLargePairReflection
