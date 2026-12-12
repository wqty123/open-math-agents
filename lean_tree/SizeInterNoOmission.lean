import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import SizeInterMaximality

namespace SizeInterNoOmission

variable {V : Type} [DecidableEq V]
open SizeInterMaximality

/-- Abstract labeled no-omission induction for the size/intersection deletion invariant.

`Certified` is whatever finite enumeration predicate the certificate implements.  The
`stepClosed` hypothesis says every certified parent has all valid maximal insertions
certified.  Heredity is trivial for the actual linear/cost families, because any subfamily
of a valid family is valid. -/
theorem all_valid_certified_of_stepClosed
    (Certified Valid : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (hereditary : ∀ H x, x ∈ H → Valid H → Valid (H.erase x))
    (stepClosed : ∀ F x, Certified F → x ∉ F →
      Valid (insert x F) → MaximalSI (insert x F) x → Certified (insert x F)) :
    ∀ H, Valid H → Certified H := by
  suffices aux : ∀ n H, H.card ≤ n → Valid H → Certified H by
    intro H hv
    exact aux H.card H (Nat.le_refl _) hv
  intro n
  induction n with
  | zero =>
      intro H hcard hv
      have hceq : H.card = 0 := by omega
      have hempty : H = ∅ := Finset.card_eq_zero.mp hceq
      rw [hempty]
      exact hroot
  | succ n ih =>
      intro H hcard hv
      by_cases hn : H.Nonempty
      · obtain ⟨x, hxmax⟩ := exists_maximalSI H hn
        rcases hxmax with ⟨hxH, hsz, hcnt⟩
        let F := H.erase x
        have hxnotF : x ∉ F := by simp [F]
        have hvF : Valid F := hereditary H x hxH hv
        have hlt : F.card < H.card := Finset.card_erase_lt_of_mem hxH
        have hFle : F.card ≤ n := by omega
        have hcertF : Certified F := ih F hFle hvF
        have hinsert : insert x F = H := Finset.insert_erase hxH
        have hstep : Certified (insert x F) :=
          stepClosed F x hcertF hxnotF
            (by rw [hinsert]; exact hv)
            (by rw [hinsert]; exact ⟨hxH, hsz, hcnt⟩)
        rwa [hinsert] at hstep
      · have hempty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        rw [hempty]
        exact hroot

#print axioms all_valid_certified_of_stepClosed

end SizeInterNoOmission
