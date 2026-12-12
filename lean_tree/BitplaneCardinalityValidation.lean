import BitplaneCardinality
import BitplaneScanLogic

namespace BitplaneCardinalityValidation

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality BitplaneScanLogic BitplaneLaneGeometry

/-- Direct bitwise inequality accumulator for 4-bit vectors. -/

theorem bool_eq_of_ne_eq_false {x y : Bool} (h : (x != y) = false) : x = y := by
  cases x <;> cases y <;> simp at h ⊢

def vecDiff4 (a b : Vec4) : Nat :=
  (a.b0 ^^^ b.b0) ||| (a.b1 ^^^ b.b1) ||| (a.b2 ^^^ b.b2) ||| (a.b3 ^^^ b.b3)

theorem val4_eq_of_vecDiff4_lane_false (a b : Vec4) (lane : Nat)
    (h : laneBit (vecDiff4 a b) lane = false) :
    val4 a lane = val4 b lane := by
  have hbits :
      ((laneBit (a.b0 ^^^ b.b0) lane = false ∧
        laneBit (a.b1 ^^^ b.b1) lane = false) ∧
        laneBit (a.b2 ^^^ b.b2) lane = false) ∧
        laneBit (a.b3 ^^^ b.b3) lane = false := by
    simpa [vecDiff4, laneBit_lor, Bool.or_eq_false_iff] using h
  have e0 : laneBit a.b0 lane = laneBit b.b0 lane := by
    have hx := hbits.1.1.1
    rw [laneBit_xor] at hx
    exact bool_eq_of_ne_eq_false hx
  have e1 : laneBit a.b1 lane = laneBit b.b1 lane := by
    have hx := hbits.1.1.2
    rw [laneBit_xor] at hx
    exact bool_eq_of_ne_eq_false hx
  have e2 : laneBit a.b2 lane = laneBit b.b2 lane := by
    have hx := hbits.1.2
    rw [laneBit_xor] at hx
    exact bool_eq_of_ne_eq_false hx
  have e3 : laneBit a.b3 lane = laneBit b.b3 lane := by
    have hx := hbits.2
    rw [laneBit_xor] at hx
    exact bool_eq_of_ne_eq_false hx
  simp [val4, e0, e1, e2, e3]

/-- Cardinality mismatch plane of one row against a fixed line size. -/
def rowSizeDiff (width : Nat) (lv : List Nat) (size : Nat) : Nat :=
  vecDiff4 (cardVecOfPlanes lv) (constVec4 width size)

theorem card_eq_of_rowSizeDiff_lane_false {width lane size : Nat}
    (hl : lane < width) (hs : size < 16) (lv : List Nat)
    (h : laneBit (rowSizeDiff width lv size) lane = false) :
    (laneLine lv lane).card = size := by
  have hv := val4_eq_of_vecDiff4_lane_false (cardVecOfPlanes lv) (constVec4 width size) lane h
  rw [cardVecOfPlanes_correct, val4_constVec4 hl hs] at hv
  exact hv

/-- Accumulated cardinality mismatch plane for a batch of rows.  This is exactly
the foldl form used by the fast kernel benchmark. -/
def rowsSizeDiff (width : Nat) (rows : List (List Nat)) (size : Nat) : Nat :=
  rows.foldl (fun acc lv => acc ||| rowSizeDiff width lv size) 0

theorem laneBit_foldl_or_false_iff (rows : List (List Nat)) (f : List Nat → Nat)
    (acc lane : Nat) :
    laneBit (rows.foldl (fun a lv => a ||| f lv) acc) lane = false ↔
      laneBit acc lane = false ∧ ∀ lv ∈ rows, laneBit (f lv) lane = false := by
  induction rows generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp [List.foldl_cons, laneBit_lor, ih, List.mem_cons]
      tauto

theorem card_eq_of_rowsSizeDiff_lane_false {width lane size : Nat}
    (hlane : lane < width) (hs : size < 16)
    (rows : List (List Nat)) {lv : List Nat} (hlv : lv ∈ rows)
    (h : laneBit (rowsSizeDiff width rows size) lane = false) :
    (laneLine lv lane).card = size := by
  unfold rowsSizeDiff at h
  have hz := (laneBit_foldl_or_false_iff rows (fun lv => rowSizeDiff width lv size) 0 lane).mp h
  have hv := hz.2 lv hlv
  exact card_eq_of_rowSizeDiff_lane_false hlane hs lv hv

/-- If the whole accumulated mismatch plane is zero, every represented row has the
target cardinality in every valid lane. -/
theorem card_eq_of_rowsSizeDiff_eq_zero {width lane size : Nat}
    (hlane : lane < width) (hs : size < 16)
    (rows : List (List Nat)) {lv : List Nat} (hlv : lv ∈ rows)
    (hzero : rowsSizeDiff width rows size = 0) :
    (laneLine lv lane).card = size := by
  have hb := laneBit_false_of_eq_zero _ lane hzero
  exact card_eq_of_rowsSizeDiff_lane_false hlane hs rows hlv hb

#print axioms val4_eq_of_vecDiff4_lane_false
#print axioms card_eq_of_rowSizeDiff_lane_false
#print axioms card_eq_of_rowsSizeDiff_eq_zero

end BitplaneCardinalityValidation
