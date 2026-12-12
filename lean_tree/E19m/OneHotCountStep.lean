import Mathlib.Tactic

namespace OneHotCountStep

/-- Lane-wise one-hot representation of a count `c` in range `0...n`. -/
def oneHotCountAt (planes : ℕ → Nat) (n lane c : ℕ) : Prop :=
  ∀ k, k ≤ n → (planes k).testBit lane = decide (k = c)

/-- Lane-wise correctness of one one-hot increment step.
If `hit` is true, the one-hot token moves from `k-1` to `k`; otherwise it stays at `k`. -/
def oneHotStepBit (inp out : ℕ → Nat) (hit : Nat) (lane k : ℕ) : Prop :=
  (out k).testBit lane =
    ((hit.testBit lane && decide (0 < k) && (inp (k - 1)).testBit lane) ||
     ((!hit.testBit lane) && (inp k).testBit lane))

theorem oneHotStep_correct
    (inp out : ℕ → Nat) (hit : Nat) (n lane c delta : ℕ)
    (hdelta : delta ≤ 1)
    (hcout : c + delta ≤ n)
    (hhit : hit.testBit lane = decide (delta = 1))
    (hin : oneHotCountAt inp n lane c)
    (hstep : ∀ k, k ≤ n → oneHotStepBit inp out hit lane k) :
    oneHotCountAt out n lane (c + delta) := by
  intro k hk
  unfold oneHotStepBit at hstep
  rw [hstep k hk]
  by_cases hd : delta = 1
  · subst delta
    rw [hhit]
    simp
    by_cases hz : k = 0
    · subst k
      simp
    · have hk1 : k - 1 ≤ n := by omega
      have hin0 := hin 0 (by omega)
      have hinkm1 := hin (k - 1) hk1
      have hink := hin k hk
      rw [hinkm1]
      by_cases h0 : 0 < k
      · by_cases hkmc : k - 1 = c
        · simp [h0,hkmc]
          omega
        · simp [h0,hkmc]
          omega
      · omega
  · have hd0 : delta = 0 := by omega
    subst delta
    rw [hhit]
    simp
    have hink := hin k hk
    rw [hink]

#print axioms oneHotStep_correct

end OneHotCountStep
