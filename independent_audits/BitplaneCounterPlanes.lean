import BitplaneCompare4
import Mathlib.Data.Nat.Bitwise

namespace BitplaneCounterPlanes

open BitplaneCount4 BitplaneCompare4

def counterPlane : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v =>
      if v = n then
        fullMask (2^n) <<< (2^n)
      else if v < n then
        let p := counterPlane n v
        p ||| (p <<< (2^n))
      else
        0

theorem testBit_fullMask_false {width lane : Nat} (h : width ≤ lane) :
    (fullMask width).testBit lane = false := by
  unfold fullMask
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp [Nat.not_lt_of_le h]

theorem counterPlane_high_false : ∀ n v lane,
    2^n ≤ lane → (counterPlane n v).testBit lane = false := by
  intro n
  induction n with
  | zero =>
      intro v lane hl
      simp [counterPlane]
  | succ n ih =>
      intro v lane hl
      change (if v = n then
        fullMask (2^n) <<< (2^n)
      else if v < n then
        let p := counterPlane n v
        p ||| (p <<< (2^n))
      else
        0 : Nat).testBit lane = false
      by_cases hvn : v = n
      · subst v
        rw [if_pos rfl, Nat.testBit_shiftLeft]
        have hhalf : 2^n ≤ lane := by
          have hp : 2^n ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        have hbase : 2^n ≤ lane - 2^n := by omega
        have hf : (fullMask (2^n)).testBit (lane - 2^n) = false :=
          testBit_fullMask_false hbase
        simp [hhalf, hf]
      · by_cases hlt : v < n
        · rw [if_neg hvn, if_pos hlt]
          rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
          have hhalf : 2^n ≤ lane := by
            have hp : 2^n ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          have hdirect : (counterPlane n v).testBit lane = false := ih v lane hhalf
          have hshiftbase : (counterPlane n v).testBit (lane - 2^n) = false := ih v (lane - 2^n) (by omega)
          simp [hhalf, hdirect, hshiftbase]
        · rw [if_neg hvn, if_neg hlt]
          simp

theorem laneBit_counterPlane_eq_testBit : ∀ n v lane,
    v < n → lane < 2^n →
    laneBit (counterPlane n v) lane = lane.testBit v := by
  intro n
  induction n with
  | zero =>
      intro v lane hv hl
      omega
  | succ n ih =>
      intro v lane hv hl
      change laneBit (if v = n then
        fullMask (2^n) <<< (2^n)
      else if v < n then
        let p := counterPlane n v
        p ||| (p <<< (2^n))
      else
        0 : Nat) lane = lane.testBit v
      by_cases hvn : v = n
      · subst v
        rw [if_pos rfl]
        unfold laneBit
        rw [Nat.testBit_shiftLeft]
        by_cases hge : lane ≥ 2^n
        · have hlow : lane - 2^n < 2^n := by
            have hp : 2^(n+1) = 2^n + 2^n := by
              rw [Nat.pow_succ]
              omega
            omega
          have hf : (fullMask (2^n)).testBit (lane - 2^n) = true := by
            unfold fullMask
            rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
            simp [hlow]
          have ht : lane.testBit n = true := by
            apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hge
            exact hl
          simp [hge, hf, ht]
        · have hltlane : lane < 2^n := by omega
          have ht : lane.testBit n = false := Nat.testBit_lt_two_pow hltlane
          simp [hge, ht]
      · have hlt : v < n := by omega
        rw [if_neg hvn, if_pos hlt]
        unfold laneBit
        rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
        by_cases hge : lane ≥ 2^n
        · have hlow : lane - 2^n < 2^n := by
            have hp : 2^(n+1) = 2^n + 2^n := by
              rw [Nat.pow_succ]
              omega
            omega
          have hih := ih v (lane - 2^n) hlt hlow
          change (counterPlane n v).testBit (lane - 2^n) = (lane - 2^n).testBit v at hih
          have hhighfalse : (counterPlane n v).testBit lane = false :=
            counterPlane_high_false n v lane (by omega)
          have hdecomp : lane = 2^n + (lane - 2^n) := by omega
          have hbit : lane.testBit v = (lane - 2^n).testBit v := by
            conv_lhs => rw [hdecomp]
            exact Nat.testBit_two_pow_add_gt hlt (lane - 2^n)
          simp [hge, hhighfalse, hbit, hih]
        · have hltlane : lane < 2^n := by omega
          have hih := ih v lane hlt hltlane
          change (counterPlane n v).testBit lane = lane.testBit v at hih
          simp [hge, hih]

end BitplaneCounterPlanes
