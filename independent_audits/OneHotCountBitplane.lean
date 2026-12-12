import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

namespace OneHotCountBitplane

/-- Bitwise lane mux: lanes of `a` where `cond` is 1, lanes of `b` where it is 0.
`ones` is the finite lane-width mask; outside it the result is zero.  Both branches
are explicitly width-masked, so stray high bits in `cond`, `a`, or `b` cannot leak. -/
def selectPlane (ones cond a b : Nat) : Nat :=
  (ones &&& cond &&& a) ||| (ones &&& (ones ^^^ cond) &&& b)

theorem selectPlane_testBit (ones cond a b : Nat) (lane : ℕ)
    (hwidth : ones.testBit lane = true) :
    (selectPlane ones cond a b).testBit lane =
      (if cond.testBit lane then a.testBit lane else b.testBit lane) := by
  unfold selectPlane
  by_cases hc : cond.testBit lane
  · simp [Nat.testBit_xor, hwidth, hc]
  · simp [Nat.testBit_xor, hwidth, hc]

theorem selectPlane_testBit_false_of_not_width (ones cond a b : Nat) (lane : ℕ)
    (hwidth : ones.testBit lane = false) :
    (selectPlane ones cond a b).testBit lane = false := by
  unfold selectPlane
  simp [hwidth]

/-- One-hot increment plane for index `k`, using bitwise lane-parallel muxing.
For `k=0`, callers must pass `prev=0`; the guard is represented explicitly at the
call/theorem layer rather than by arithmetic subtraction in the bitplane. -/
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

theorem oneHotIncPlane_testBit_false_of_not_width (ones hit prev same : Nat) (lane : ℕ)
    (hwidth : ones.testBit lane = false) :
    (oneHotIncPlane ones hit prev same).testBit lane = false :=
  selectPlane_testBit_false_of_not_width ones hit prev same lane hwidth

#print axioms selectPlane_testBit
#print axioms selectPlane_testBit_false_of_not_width
#print axioms oneHotIncPlane_testBit
#print axioms oneHotIncPlane_testBit_false_of_not_width

end OneHotCountBitplane
