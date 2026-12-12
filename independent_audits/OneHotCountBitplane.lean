import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

namespace OneHotCountBitplane

/-- Bitwise lane mux: lanes of `a` where `cond` is 1, lanes of `b` where it is 0.
`ones` is the finite lane-width mask; outside it the result is zero. -/
def selectPlane (ones cond a b : Nat) : Nat :=
  (cond &&& a) ||| ((ones ^^^ cond) &&& b)

theorem selectPlane_testBit (ones cond a b : Nat) (lane : ℕ)
    (hwidth : ones.testBit lane = true) :
    (selectPlane ones cond a b).testBit lane =
      (if cond.testBit lane then a.testBit lane else b.testBit lane) := by
  unfold selectPlane
  by_cases hc : cond.testBit lane
  · simp [Nat.testBit_xor, hwidth, hc]
  · simp [Nat.testBit_xor, hwidth, hc]

/-- One-hot increment plane for index `k`, using bitwise lane-parallel muxing. -/
def oneHotIncPlane (ones hit prev same : Nat) : Nat :=
  selectPlane ones hit prev same

theorem oneHotIncPlane_testBit (ones hit prev same : Nat) (lane : ℕ)
    (hwidth : ones.testBit lane = true) :
    (oneHotIncPlane ones hit prev same).testBit lane =
      ((hit.testBit lane && prev.testBit lane) ||
       ((!hit.testBit lane) && same.testBit lane)) := by
  unfold oneHotIncPlane
  rw [selectPlane_testBit ones hit prev same lane hwidth]
  by_cases h : hit.testBit lane <;> simp [h]

#print axioms selectPlane_testBit
#print axioms oneHotIncPlane_testBit

end OneHotCountBitplane
