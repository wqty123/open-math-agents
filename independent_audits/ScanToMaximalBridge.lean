import E19m.TiedPassFormulaBridge
import Mathlib.Tactic

namespace SizeInterMaximality

/-- If `msz` bounds every parent line size and the candidate is at least that large,
the scan's size-first condition holds. -/
theorem sizeDominates_of_maxsize_le {V : Type} [DecidableEq V]
    (F : Finset (Finset V)) (x : Finset V) (msz : ℕ)
    (hsizebound : ∀ m ∈ F, m.card ≤ msz)
    (hge : msz ≤ x.card) : SizeDominates F x := by
  intro m hm
  exact Nat.le_trans (hsizebound m hm) hge

/-- Full equal-size scan-to-maximality bridge, parameterized only by semantic maxsize
and maxbase facts.  Bitplane validation only has to supply these facts; it does not need
to reprove maximality reasoning lane by lane. -/
theorem maximalSI_insert_of_scanTieFormula {V : Type} [DecidableEq V]
    (F : Finset (Finset V)) (x : Finset V) (msz mb : ℕ) (hx : x ∉ F)
    (hsizebound : ∀ m ∈ F, m.card ≤ msz)
    (hge : msz ≤ x.card)
    (hmaxbase : ∀ m ∈ F, m.card = x.card → interCount F m ≤ mb)
    (hargmax : ∃ m ∈ F, m.card = x.card ∧ interCount F m = mb)
    (hscan : ScanTieFormula F x mb (interCount F x)) :
    MaximalSI (insert x F) x := by
  have hdom := sizeDominates_of_maxsize_le F x msz hsizebound hge
  have htie := (scanTieFormula_iff_tiedPass F x mb hmaxbase hargmax).mp hscan
  exact (pass_iff_maximalSI_insert F x hx).mp ⟨hdom,htie⟩

#print axioms sizeDominates_of_maxsize_le
#print axioms maximalSI_insert_of_scanTieFormula

end SizeInterMaximality
