import BitplaneCount4
import BitplaneFixedColoringCompute
import Mathlib.Tactic

open BitplaneCount4

def bitAt (lv : List Nat) (lane v : Nat) : Nat :=
  if laneBit (getN lv v) lane then 1 <<< v else 0

def extractMask13 (lv : List Nat) (lane : Nat) : Nat :=
  bitAt lv lane 0 ||| bitAt lv lane 1 ||| bitAt lv lane 2 ||| bitAt lv lane 3 |||
  bitAt lv lane 4 ||| bitAt lv lane 5 ||| bitAt lv lane 6 ||| bitAt lv lane 7 |||
  bitAt lv lane 8 ||| bitAt lv lane 9 ||| bitAt lv lane 10 ||| bitAt lv lane 11 |||
  bitAt lv lane 12

theorem laneBit_one_shiftLeft_local (lane k : Nat) :
    laneBit (1 <<< k) lane = decide (k = lane) := by
  rw [Nat.one_shiftLeft]
  exact Nat.testBit_two_pow

theorem laneBit_bitAt (lv : List Nat) (lane v j : Nat) :
    laneBit (bitAt lv lane v) j =
      (laneBit (getN lv v) lane && decide (v = j)) := by
  unfold bitAt
  cases h : laneBit (getN lv v) lane
  · simp [h, laneBit]
  · simp [h, laneBit_one_shiftLeft_local]

theorem testlow (lv : List Nat) (lane v : Nat) (hv : v < 13) :
    laneBit (extractMask13 lv lane) v = laneBit (getN lv v) lane := by
  unfold extractMask13
  interval_cases v <;> simp [laneBit_lor, laneBit_bitAt]
#check Nat.or_lt_two_pow
