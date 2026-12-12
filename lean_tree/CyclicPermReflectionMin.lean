import BitplaneLaneVaryingPermMin
import BitplaneCyclicColoringCompute
import BitplaneFixedColoringReflection

namespace CyclicPermReflectionMin

open BitplaneLaneVaryingPerm BitplaneCyclicColoringCompute BitplaneCompare4 BitplaneCount4 BitplaneScanLogic BitplaneFixedColoringReflection

theorem laneBit_colorEqConstPlane_eq_digitEqPlane {width lane : Nat} (hl : lane < width)
    (bits : List Nat) (x : Nat) :
    laneBit (colorEqConstPlane (fullMask width) bits x) lane =
      laneBit (digitEqPlane (fullMask width) bits x) lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold colorEqConstPlane digitEqPlane bvNot bn
  rw [show List.range 4 = [0,1,2,3] by rfl]
  simp [foldAnd, laneBit_land, hf, getN_eq_listGetD]
  ac_rfl


theorem digitLt13BadPlane_eq_digitInvalidPlane (bits : List Nat) :
    digitLt13BadPlane bits = digitInvalidPlane bits := by
  unfold digitLt13BadPlane invalidColorPlane digitInvalidPlane
  simp [getN_eq_listGetD]
  ac_rfl


theorem invalidColorPlane_eq_digitInvalidPlane (bits : List Nat) :
    invalidColorPlane 0 bits = digitInvalidPlane bits :=
  digitLt13BadPlane_eq_digitInvalidPlane bits

theorem invalidColorPlane_full_eq_digitInvalidPlane (full : Nat) (bits : List Nat) :
    invalidColorPlane full bits = digitInvalidPlane bits := by
  unfold invalidColorPlane digitInvalidPlane
  simp [getN_eq_listGetD]
  ac_rfl


theorem laneBit_bvNot {full x lane : Nat} (hf : laneBit full lane = true) :
    laneBit (bvNot full x) lane = !laneBit x lane := by
  have hf' : full.testBit lane = true := hf
  simp [bvNot, laneBit, hf']

theorem laneBit_colorEqPlane_eq_digitValueEqPlane {width lane : Nat} (hl : lane < width)
    (a b : List Nat) :
    laneBit (colorEqPlane (fullMask width) a b) lane =
      laneBit (digitValueEqPlane (fullMask width) a b) lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold colorEqPlane digitValueEqPlane eqPlane
  rw [show List.range 4 = [0,1,2,3] by rfl]
  simp [foldAnd, laneBit_land, laneBit_bn, laneBit_bvNot, hf, getN_eq_listGetD]


theorem bool_or_eq_false {a b : Bool} : (a || b) = false ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide

theorem laneBit_cyclicFoldOr (xs : List Nat) (lane : Nat) :
    laneBit (foldOrB xs) lane =
      xs.any (fun x => laneBit x lane) := by
  induction xs with
  | nil => simp [foldOrB, laneBit]
  | cons x xs ih => simp [foldOrB, laneBit_lor, ih]

theorem pairIndicesB_eq_rowIndexPairs (n : Nat) :
    pairIndicesB n = rowIndexPairs n := rfl

theorem permValidPlane_true_iff_permDigitsBadPlane_false {width lane : Nat} (hl : lane < width)
    (pd : List (List Nat)) :
    laneBit (permValidPlane (fullMask width) pd) lane = true ↔
      laneBit (permDigitsBadPlane (fullMask width) pd) lane = false := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold permValidPlane permDigitsBadPlane digitNePlane invalidColorsPlane
  rw [laneBit_foldAnd _ hf, List.all_append, Bool.and_eq_true, List.all_eq_true]
  rw [laneBit_lor, laneBit_cyclicFoldOr, laneBit_cyclicFoldOr, bool_or_eq_false]
  simp [List.all_eq_true, List.any_eq_false, invalidColorPlane_full_eq_digitInvalidPlane, pairIndicesB_eq_rowIndexPairs,
    laneBit_bn, hf, laneBit_colorEqPlane_eq_digitValueEqPlane hl]


theorem laneBit_permSelectPlanes_iff {width lane : Nat} (hl : lane < width)
    (pd : List (List Nat)) {x q : Nat} (hx : x < 13) (hq : q < 13) :
    laneBit ((((permSelectPlanes (fullMask width) pd).getD x []).getD q 0)) lane = true ↔
      digitVal4 (pd.getD x []) lane = q := by
  unfold permSelectPlanes
  have hxlen : x < ((List.range 13).map fun x =>
      (List.range 13).map fun q => colorEqConstPlane (fullMask width) (pd.getD x []) q).length := by
    simpa using hx
  rw [List.getD_eq_getElem _ [] hxlen]
  rw [List.getElem_map]
  have hxr : x < (List.range 13).length := by simpa using hx
  rw [List.getElem_range hxr]
  have hqlen : q < ((List.range 13).map fun q =>
      colorEqConstPlane (fullMask width) (pd.getD x []) q).length := by
    simpa using hq
  rw [List.getD_eq_getElem _ 0 hqlen]
  rw [List.getElem_map]
  have hqr : q < (List.range 13).length := by simpa using hq
  rw [List.getElem_range hqr]
  rw [laneBit_colorEqConstPlane_eq_digitEqPlane hl]
  exact laneBit_digitEqPlane_iff hl (pd.getD x []) q (by omega : q < 16)


theorem laneBit_applyPermMaskRow_eq_source {width lane : Nat} (hl : lane < width)
    (lv : List Nat) (pd : List (List Nat)) {x q : Nat} (hx : x < 13) (hq : q < 13)
    (hdigit : digitVal4 (pd.getD x []) lane = q)
    (hunique : ∀ x' < 13, digitVal4 (pd.getD x' []) lane = q → x' = x) :
    laneBit (foldOrB ((List.range 13).map fun x' =>
      (lv.getD x' 0) &&&
        (((permSelectPlanes (fullMask width) pd).getD x' []).getD q 0))) lane =
      laneBit (lv.getD x 0) lane := by
  rw [Bool.eq_iff_iff]
  rw [laneBit_cyclicFoldOr, List.any_map]
  constructor
  · intro hany
    rcases List.any_eq_true.mp hany with ⟨x', hxmem, hbit⟩
    have hx13 : x' < 13 := List.mem_range.mp hxmem
    simp only [Function.comp_apply] at hbit
    rw [laneBit_land, Bool.and_eq_true] at hbit
    have heq : digitVal4 (pd.getD x' []) lane = q :=
      (laneBit_permSelectPlanes_iff hl pd hx13 hq).mp hbit.2
    have hxeq : x' = x := hunique x' hx13 heq
    subst x'
    exact hbit.1
  · intro hsrc
    apply List.any_eq_true.mpr
    refine ⟨x, List.mem_range.mpr hx, ?_⟩
    change laneBit ((lv.getD x 0) &&&
      (((permSelectPlanes (fullMask width) pd).getD x []).getD q 0)) lane = true
    rw [laneBit_land, Bool.and_eq_true]
    constructor
    · exact hsrc
    · exact (laneBit_permSelectPlanes_iff hl pd hx hq).mpr hdigit


def applyPermMaskRowPlanes (lv : List Nat) (sel : List (List Nat)) : List Nat :=
  (List.range 13).map fun q =>
    foldOrB ((List.range 13).map fun x =>
      (lv.getD x 0) &&& ((sel.getD x []).getD q 0))

theorem laneLine_applyPermMaskRowPlanes_eq_image_of_digitEquiv {width lane : Nat} (hl : lane < width)
    (lv : List Nat) {pd : List (List Nat)} (hlen : pd.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pd) lane = true)
    (e : Fin 13 ≃ Fin 13)
    (he : ∀ z : Fin 13, (e z).val = digitVal4 (pd.getD z.val []) lane) :
    laneLine (applyPermMaskRowPlanes lv (permSelectPlanes (fullMask width) pd)) lane =
      (laneLine lv lane).map e.toEmbedding := by
  apply Finset.ext
  intro q
  let x : Fin 13 := e.symm q
  have hq13 : q.val < 13 := q.isLt
  have hx13 : x.val < 13 := x.isLt
  have hdigitx : digitVal4 (pd.getD x.val []) lane = q.val := by
    rw [← he x]
    change (e (e.symm q)).val = q.val
    rw [Equiv.apply_symm_apply]
  have hunique : ∀ x' < 13, digitVal4 (pd.getD x' []) lane = q.val → x' = x.val := by
    intro x' hx' hdig
    let xf : Fin 13 := ⟨x', hx'⟩
    have hexf : (e xf).val = q.val := by
      rw [he xf]
      exact hdig
    have heqfin : e xf = q := Fin.ext hexf
    have hxeq : xf = x := by
      apply e.injective
      rw [heqfin]
      exact (Equiv.apply_symm_apply e q).symm
    exact congrArg Fin.val hxeq
  unfold applyPermMaskRowPlanes
  have hqlen : q.val < ((List.range 13).map fun q =>
      foldOrB ((List.range 13).map fun x =>
        (lv.getD x 0) &&&
          (((permSelectPlanes (fullMask width) pd).getD x []).getD q 0))).length := by
    simpa using hq13
  rw [mem_laneLine]
  rw [List.getD_eq_getElem _ 0 hqlen]
  rw [List.getElem_map]
  have hqr : q.val < (List.range 13).length := by simpa using hq13
  rw [List.getElem_range hqr]
  rw [laneBit_applyPermMaskRow_eq_source hl lv pd hx13 hq13 hdigitx hunique]
  rw [← mem_laneLine lv lane x]
  constructor
  · intro hxmem
    exact Finset.mem_map.mpr ⟨x, hxmem, by change e (e.symm q) = q; rw [Equiv.apply_symm_apply]⟩
  · intro hmem
    rcases Finset.mem_map.mp hmem with ⟨y, hy, hyq⟩
    have hyfin : y = x := by
      apply e.injective
      rw [show e y = q from hyq]
      exact (Equiv.apply_symm_apply e q).symm
    rw [hyfin] at hy
    exact hy


theorem laneLine_applyPermMaskRowPlanes_eq_image {width lane : Nat} (hl : lane < width)
    (lv : List Nat) {pd : List (List Nat)} (hlen : pd.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pd) lane = true) :
    ∃ e : Fin 13 ≃ Fin 13,
      laneLine (applyPermMaskRowPlanes lv (permSelectPlanes (fullMask width) pd)) lane =
        (laneLine lv lane).map e.toEmbedding := by
  rcases exists_equiv_of_permValidPlane hl hlen hvalid with ⟨e, he⟩
  exact ⟨e, laneLine_applyPermMaskRowPlanes_eq_image_of_digitEquiv hl lv hlen hvalid e he⟩

theorem applyPermMaskPlanes_eq_map_row (slots : List (List Nat)) (sel : List (List Nat)) :
    applyPermMaskPlanes slots sel =
      slots.map fun lv => applyPermMaskRowPlanes lv sel := by
  simp [applyPermMaskPlanes, applyPermMaskRowPlanes, getN_eq_listGetD]

theorem laneLine_applyPermMaskPlanes_getD_eq_image_of_digitEquiv {width lane : Nat} (hl : lane < width)
    (slots : List (List Nat)) {pd : List (List Nat)} (hlen : pd.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pd) lane = true)
    (e : Fin 13 ≃ Fin 13)
    (he : ∀ z : Fin 13, (e z).val = digitVal4 (pd.getD z.val []) lane)
    {i : Nat} (hi : i < slots.length) :
    laneLine ((applyPermMaskPlanes slots (permSelectPlanes (fullMask width) pd)).getD i []) lane =
      (laneLine (slots.getD i []) lane).map e.toEmbedding := by
  rw [applyPermMaskPlanes_eq_map_row]
  have him : i < (slots.map fun lv => applyPermMaskRowPlanes lv (permSelectPlanes (fullMask width) pd)).length := by
    simpa using hi
  rw [List.getD_eq_getElem _ [] him]
  rw [List.getElem_map]
  have hslemi : slots.getD i [] = slots[i] := List.getD_eq_getElem slots [] hi
  rw [hslemi]
  exact laneLine_applyPermMaskRowPlanes_eq_image_of_digitEquiv hl slots[i] hlen hvalid e he




theorem laneLine_eq_laneLineC (lv : List Nat) (lane : Nat) :
    laneLine lv lane = laneLineC lv lane := by
  ext v
  simp [laneLine, laneLineC, getN_eq_listGetD]

#print axioms laneLine_applyPermMaskPlanes_getD_eq_image_of_digitEquiv

end CyclicPermReflectionMin
