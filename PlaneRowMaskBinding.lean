import PlaneRowKeyReflection
import E19m.PlaneCoverageReflection

/-!
# Width-parallel binding of row planes to scalar row masks

This module is the production adapter complementing `activeRowMasksAt`: a bitplane
validator compares every lane row with constant vertex planes generated from scalar
canonical masks.  At an active lane, the gathered plane masks are therefore exactly
those scalar masks.  Zero padding is then filtered by the existing `activeRowMasksAt`
interface.
-/

namespace PlaneRowMaskBinding

open PlaneRowKeyReflection StateKeyCore StateKeyFamilyReflection
open E19PlaneGeometry E19PlaneCoverageReflection

/-- Constant vertex planes representing the low thirteen bits of a scalar row mask. -/
def constLinePlanes (ones m : Nat) : Fin 13 → Nat :=
  fun x => if m.testBit x.val then ones else 0

theorem testBit_constLinePlanes (ones m lane : Nat) (x : Fin 13)
    (hones : ones.testBit lane = true) :
    (constLinePlanes ones m x).testBit lane = m.testBit x.val := by
  cases hm : m.testBit x.val <;> simp [constLinePlanes, hm, hones]

theorem gatherPlaneMask_constLinePlanes (ones m lane : Nat)
    (hones : ones.testBit lane = true) (hm : m < 2 ^ 13) :
    gatherPlaneMask (constLinePlanes ones m) lane = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 13
  · let x : Fin 13 := ⟨j,hj⟩
    have hx : x.val = j := rfl
    rw [← hx, testBit_gatherPlaneMask, testBit_constLinePlanes ones m lane x hones]
  · have hge : 13 ≤ j := Nat.le_of_not_gt hj
    rw [testBit_gatherPlaneMask_high _ _ _ hge]
    exact (Nat.testBit_lt_two_pow (x:=m) (i:=j) (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hge)) ).symm

theorem gatherPlaneMask_eq_of_planeSet_eq (a b : Fin 13 → Nat) (lane : Nat)
    (h : planeSet a lane = planeSet b lane) :
    gatherPlaneMask a lane = gatherPlaneMask b lane := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 13
  · let x : Fin 13 := ⟨j,hj⟩
    have hx : x.val = j := rfl
    rw [← hx, testBit_gatherPlaneMask, testBit_gatherPlaneMask]
    have hxmem := Finset.ext_iff.mp h x
    rw [mem_planeSet, mem_planeSet] at hxmem
    cases ha : (a x).testBit lane <;> cases hb : (b x).testBit lane <;>
      simp [ha, hb] at hxmem ⊢
  · have hge : 13 ≤ j := Nat.le_of_not_gt hj
    rw [testBit_gatherPlaneMask_high _ _ _ hge, testBit_gatherPlaneMask_high _ _ _ hge]

/-- Width-parallel equality plane between one row's vertex planes and a scalar mask. -/
def rowMaskEqPlane (ones : Nat) (line : Fin 13 → Nat) (m : Nat) : Nat :=
  lineEqPlane ones line (constLinePlanes ones m)

theorem gatherPlaneMask_eq_of_rowMaskEqPlane (ones lane m : Nat) (line : Fin 13 → Nat)
    (hones : ones.testBit lane = true) (hm : m < 2 ^ 13)
    (h : (rowMaskEqPlane ones line m).testBit lane = true) :
    gatherPlaneMask line lane = m := by
  have hset := (lineEqPlane_correct ones line (constLinePlanes ones m) lane hones).mp h
  have hg := gatherPlaneMask_eq_of_planeSet_eq line (constLinePlanes ones m) lane hset
  rw [gatherPlaneMask_constLinePlanes ones m lane hones hm] at hg
  exact hg

/-- Validate all fixed11 row slots against scalar masks in row-slot order.  Missing or
padding slots should use mask zero. -/
def rowMasksEqPlane (ones : Nat) (lines : Fin 11 → Fin 13 → Nat) (masks : List Nat) : Nat :=
  foldAnd (List.finRange 11) (fun i =>
    rowMaskEqPlane ones (lines i) (masks.getD i.val 0)) ones

theorem rowMasksEqPlane_spec (ones lane : Nat) (lines : Fin 11 → Fin 13 → Nat) (masks : List Nat)
    (hones : ones.testBit lane = true)
    (hbound : ∀ i : Fin 11, masks.getD i.val 0 < 2 ^ 13)
    (h : (rowMasksEqPlane ones lines masks).testBit lane = true) :
    ∀ i : Fin 11, gatherPlaneMask (lines i) lane = masks.getD i.val 0 := by
  unfold rowMasksEqPlane at h
  rw [testBit_foldAnd, hones] at h
  simp [List.all_eq_true] at h
  intro i
  have hi := h i
  exact gatherPlaneMask_eq_of_rowMaskEqPlane ones lane (masks.getD i.val 0) (lines i)
    hones (hbound i) hi

theorem finRange_map_getD_eq_self (masks : List Nat) (hlen : masks.length = 11) :
    (List.finRange 11).map (fun i => masks.getD i.val 0) = masks := by
  rw [← List.ofFn_get masks]
  rw [← hlen]
  rw [List.ofFn_eq_map]
  apply List.map_congr_left
  intro i hi
  simp

/-- At a validated lane, even the ordered active scalar-mask list is exactly the
nonzero part of the fixed11 scalar row-slot list. -/
theorem activeRowMasksAt_eq_filter_of_rowMasksEqPlane
    (ones lane : Nat) (lines : Fin 11 → Fin 13 → Nat) (masks : List Nat)
    (hones : ones.testBit lane = true) (hlen : masks.length = 11)
    (hbound : ∀ i : Fin 11, masks.getD i.val 0 < 2 ^ 13)
    (h : (rowMasksEqPlane ones lines masks).testBit lane = true) :
    activeRowMasksAt lines lane = masks.filter fun m => m != 0 := by
  have hg := rowMasksEqPlane_spec ones lane lines masks hones hbound h
  unfold activeRowMasksAt
  congr 1
  rw [List.map_congr_left (l := List.finRange 11) (f := fun i => gatherPlaneMask (lines i) lane)
    (g := fun i => masks.getD i.val 0) (by intro i hi; exact hg i)]
  exact finRange_map_getD_eq_self masks hlen

/-- Set-valued form directly usable as the terminal bridge `hrows` premise. -/
theorem activeRowMasksAt_toFinset_eq_of_rowMasksEqPlane
    (ones lane : Nat) (lines : Fin 11 → Fin 13 → Nat) (masks : List Nat)
    (hones : ones.testBit lane = true) (hlen : masks.length = 11)
    (hbound : ∀ i : Fin 11, masks.getD i.val 0 < 2 ^ 13)
    (h : (rowMasksEqPlane ones lines masks).testBit lane = true) :
    (activeRowMasksAt lines lane).toFinset = (masks.filter fun m => m != 0).toFinset := by
  rw [activeRowMasksAt_eq_filter_of_rowMasksEqPlane ones lane lines masks hones hlen hbound h]

#print axioms gatherPlaneMask_constLinePlanes
#print axioms gatherPlaneMask_eq_of_rowMaskEqPlane
#print axioms rowMasksEqPlane_spec
#print axioms activeRowMasksAt_toFinset_eq_of_rowMasksEqPlane

end PlaneRowMaskBinding
