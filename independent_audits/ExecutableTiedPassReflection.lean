import E19m.TiedPassFormulaBridge
import Mathlib.Tactic

namespace SizeInterMaximality

/-- Boolean form of the packed scan tie test used by the artifact. -/
def scanTakeBit (cc mb : ℕ) (argmaxHit : Bool) : Bool :=
  decide (cc > mb) || (decide (cc = mb) && !argmaxHit)

/-- The executable bit is exactly the semantic packed tie formula. -/
theorem scanTakeBit_true_iff_scanTieFormula {V : Type} [DecidableEq V]
    (F : Finset (Finset V)) (x : Finset V) (mb cc : ℕ) (argmaxHit : Bool)
    (hhit : argmaxHit = true ↔
      ∃ m ∈ F, m.card = x.card ∧ interCount F m = mb ∧ Intersects m x) :
    scanTakeBit cc mb argmaxHit = true ↔ ScanTieFormula F x mb cc := by
  unfold ScanTieFormula
  have hbit : scanTakeBit cc mb argmaxHit = true ↔
      (cc > mb) ∨ (cc = mb ∧ argmaxHit = false) := by
    unfold scanTakeBit
    cases argmaxHit <;> simp
  have hnohit : argmaxHit = false ↔
      ¬ ∃ m ∈ F, m.card = x.card ∧ interCount F m = mb ∧ Intersects m x := by
    constructor
    · intro hf hex
      have ht := hhit.mpr hex
      rw [hf] at ht
      contradiction
    · intro hn
      cases hb : argmaxHit
      · rfl
      · have hex := hhit.mp hb
        exact False.elim (hn hex)
  rw [hbit]
  exact or_congr Iff.rfl (and_congr_right (fun _ => hnohit))

/-- Bidirectional no-omission bridge for equal-size scan rows: exact `cc`, exact
filtered maximum `mb`, existence of argmax, and exact argmax-hit reflection suffice for
the executable take bit to be true exactly when `TiedPass` holds. -/
theorem scanTakeBit_true_iff_tiedPass {V : Type} [DecidableEq V]
    (F : Finset (Finset V)) (x : Finset V) (mb cc : ℕ) (argmaxHit : Bool)
    (hcc : cc = interCount F x)
    (hmax : ∀ m ∈ F, m.card = x.card → interCount F m ≤ mb)
    (hargmax : ∃ m ∈ F, m.card = x.card ∧ interCount F m = mb)
    (hhit : argmaxHit = true ↔
      ∃ m ∈ F, m.card = x.card ∧ interCount F m = mb ∧ Intersects m x) :
    scanTakeBit cc mb argmaxHit = true ↔ TiedPass F x := by
  subst hcc
  exact (scanTakeBit_true_iff_scanTieFormula F x mb _ argmaxHit hhit).trans
    (scanTieFormula_iff_tiedPass F x mb hmax hargmax)

#print axioms scanTakeBit_true_iff_scanTieFormula
#print axioms scanTakeBit_true_iff_tiedPass

end SizeInterMaximality

namespace SizeInterMaximality

/-- In the no-tied-size encoding (`mb=0`, no argmax hit), the packed bit is always true.
This is the executable counterpart of the vacuous larger-than-max/root branch. -/
theorem scanTakeBit_true_of_zero_mb_noargmax (cc : ℕ) :
    scanTakeBit cc 0 false = true := by
  unfold scanTakeBit
  cases cc <;> simp

#print axioms scanTakeBit_true_of_zero_mb_noargmax

end SizeInterMaximality
