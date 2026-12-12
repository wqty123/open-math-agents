import E19m.SizeInterMaximality
import Mathlib.Tactic

namespace SizeInterMaximality

/-- Packed scan tie formula: either the candidate count is strictly above the maximum
base count, or it is equal and no argmax-base tied line intersects the candidate. -/
def ScanTieFormula {V : Type} [DecidableEq V]
    (F : Finset (Finset V)) (x : Finset V) (mb cc : ℕ) : Prop :=
  (cc > mb) ∨
    (cc = mb ∧ ¬ ∃ m ∈ F, m.card = x.card ∧ interCount F m = mb ∧ Intersects m x)

/-- Direct semantic form of the packed scan formula.  If `mb` is the maximum base
intersection count among same-size lines and such a line exists, the packed formula is
exactly `TiedPass`. -/
theorem scanTieFormula_iff_tiedPass {V : Type} [DecidableEq V]
    (F : Finset (Finset V)) (x : Finset V) (mb : ℕ)
    (hmax : ∀ m ∈ F, m.card = x.card → interCount F m ≤ mb)
    (hargmax : ∃ m ∈ F, m.card = x.card ∧ interCount F m = mb) :
    ScanTieFormula F x mb (interCount F x) ↔ TiedPass F x := by
  unfold ScanTieFormula TiedPass
  constructor
  · intro hp m hmF hcard
    have hmbase := hmax m hmF hcard
    cases hp with
    | inl hgt =>
        by_cases hhit : Intersects m x
        · have hadd : (if Intersects m x then 1 else 0) = 1 := by simp [hhit]
          omega
        · have hadd : (if Intersects m x then 1 else 0) = 0 := by simp [hhit]
          omega
    | inr heqhit =>
        rcases heqhit with ⟨hcc, hnohit⟩
        by_cases hhit : Intersects m x
        · have hnotmax : interCount F m ≠ mb := by
            intro hmb
            exact hnohit ⟨m, hmF, hcard, hmb, hhit⟩
          have hlt : interCount F m < mb := Nat.lt_of_le_of_ne hmbase hnotmax
          have hadd : (if Intersects m x then 1 else 0) = 1 := by simp [hhit]
          omega
        · have hadd : (if Intersects m x then 1 else 0) = 0 := by simp [hhit]
          omega
  · intro htie
    rcases hargmax with ⟨k,hkF,hkcard,hkbase⟩
    by_cases hex : ∃ m ∈ F, m.card = x.card ∧ interCount F m = mb ∧ Intersects m x
    · rcases hex with ⟨m,hmF,hcard,hmb,hhit⟩
      have ht := htie m hmF hcard
      have hadd : (if Intersects m x then 1 else 0) = 1 := by simp [hhit]
      left
      omega
    · have hbasecc : mb ≤ interCount F x := by
        have ht := htie k hkF hkcard
        have hle1 : (if Intersects k x then 1 else 0) ≤ 1 := by
          by_cases h : Intersects k x <;> simp [h]
        omega
      by_cases hgt : interCount F x > mb
      · exact Or.inl hgt
      · right
        constructor
        · omega
        · exact hex

#print axioms scanTieFormula_iff_tiedPass

end SizeInterMaximality
