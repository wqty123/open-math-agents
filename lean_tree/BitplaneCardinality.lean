import BitplaneLaneGeometry
import BitplaneCompare4
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace BitplaneCardinality

open BitplaneCount4 BitplaneCompare4 BitplaneLaneGeometry


theorem countP_eq_sum_bval {α} (p : α → Bool) : ∀ xs : List α,
    List.countP p xs = (xs.map fun x => bval (p x)).sum
  | [] => rfl
  | x :: xs => by
      simp [List.countP_cons, countP_eq_sum_bval p xs]
      cases p x <;> simp [bval]
      omega

/-- Canonical 13 vertex planes for one row, ordered as `Fin 13`. -/
def vertexPlanesFin (lv : List Nat) : List Nat :=
  (List.finRange 13).map fun v => lv.getD v.val 0

theorem countVal_vertexPlanesFin_eq_countP (lv : List Nat) (lane : Nat) :
    countVal (vertexPlanesFin lv) lane =
      List.countP (fun v => laneBit (lv.getD v.val 0) lane) (List.finRange 13) := by
  rw [countP_eq_sum_bval]
  rfl


/-- The number of one-bits in the 13 vertex planes is exactly the cardinality of the
lane line. -/
theorem countVal_vertexPlanesFin_eq_card_laneLine (lv : List Nat) (lane : Nat) :
    countVal (vertexPlanesFin lv) lane = (laneLine lv lane).card := by
  rw [countVal_vertexPlanesFin_eq_countP]
  unfold laneLine
  have hu : (Finset.univ : Finset (Fin 13)) = (List.finRange 13).toFinset := by simp
  rw [hu]
  have hconv :
      List.countP (fun v => laneBit (lv.getD v.val 0) lane) (List.finRange 13) =
        List.countP (fun v => decide (laneBit (lv.getD v.val 0) lane = true)) (List.finRange 13) := by
    apply List.countP_congr
    intro v hv
    cases hb : laneBit (lv.getD v.val 0) lane <;> simp [hb]
  rw [hconv]
  exact (List.Nodup.card_eq_countP
    (P := fun v : Fin 13 => laneBit (lv.getD v.val 0) lane = true)
    (List.nodup_finRange 13)).symm

/-- Packed lane-wise cardinality vector of one row. -/
def cardVecOfPlanes (lv : List Nat) : Vec4 := count4 (vertexPlanesFin lv)

theorem cardVecOfPlanes_correct (lv : List Nat) (lane : Nat) :
    val4 (cardVecOfPlanes lv) lane = (laneLine lv lane).card := by
  unfold cardVecOfPlanes
  have hlen : (vertexPlanesFin lv).length ≤ 15 := by simp [vertexPlanesFin]
  rw [count4_correct_of_length_le_15 _ lane hlen]
  exact countVal_vertexPlanesFin_eq_card_laneLine lv lane

/-- Constant 4-bit vector equal to `n` on all lanes below `width`. -/
def constVec4 (width n : Nat) : Vec4 :=
  ⟨if n % 2 = 1 then fullMask width else 0,
   if (n / 2) % 2 = 1 then fullMask width else 0,
   if (n / 4) % 2 = 1 then fullMask width else 0,
   if (n / 8) % 2 = 1 then fullMask width else 0⟩

theorem val4_constVec4 {width lane n : Nat} (hl : lane < width) (hn : n < 16) :
    val4 (constVec4 width n) lane = n := by
  have hf : (fullMask width).testBit lane = true := laneBit_fullMask hl
  interval_cases n <;> norm_num [constVec4, val4, hf, laneBit, bval]

/-- Lane-wise size-tie plane between a row and a constant candidate size. -/
def sizeTiePlane (width : Nat) (lv : List Nat) (size : Nat) : Nat :=
  eq4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size)

theorem sizeTiePlane_correct {width lane size : Nat} (hl : lane < width)
    (hs : size < 16) (lv : List Nat) :
    laneBit (sizeTiePlane width lv size) lane =
      decide ((laneLine lv lane).card = size) := by
  unfold sizeTiePlane
  rw [eq4_correct hl, cardVecOfPlanes_correct, val4_constVec4 hl hs]

#print axioms countVal_vertexPlanesFin_eq_card_laneLine
#print axioms cardVecOfPlanes_correct
#print axioms val4_constVec4
#print axioms sizeTiePlane_correct

end BitplaneCardinality
