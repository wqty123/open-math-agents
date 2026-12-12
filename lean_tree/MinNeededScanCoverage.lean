import NeededScanCoverage

/-!
# Minimum-deletion need-guarded scan coverage

Production minimum-parent shards do not need closure for every maximal deletion parent.
They only need the parent selected by the intrinsic minimum-key rule.  This file isolates
that sharper induction.  `MinSel` is abstract here; production instantiates it with the
round3 minimum-modpoly-parent-key predicate, its existence theorem, its permutation
invariance, and its implied `MaximalSI` property.
-/

namespace MinNeededScanCoverage

variable {V : Type} [DecidableEq V]
open SizeInterMaximality PermutationAction PermutationNoOmission

/-- Need-guarded deletion induction where deletion always follows an abstract minimum
selector. -/
theorem all_needed_valid_certified_of_minStep
    (Certified Valid Needed : Finset (Finset V) → Prop)
    (MinSel : Finset (Finset V) → Finset V → Prop)
    (hroot : Certified ∅)
    (hmin_exists : ∀ H, H.Nonempty → ∃ x, MinSel H x)
    (hmin_maximal : ∀ H x, MinSel H x → MaximalSI H x)
    (hneeded_erase_min : ∀ H x, MinSel H x → Needed H → Needed (H.erase x))
    (hereditary : ∀ H x, x ∈ H → Valid H → Valid (H.erase x))
    (stepClosed : ∀ F x, Certified F → x ∉ F → MinSel (insert x F) x →
      Needed (insert x F) → Valid (insert x F) → Certified (insert x F)) :
    ∀ H, Needed H → Valid H → Certified H := by
  suffices aux : ∀ n H, H.card ≤ n → Needed H → Valid H → Certified H by
    intro H hn hv
    exact aux H.card H (Nat.le_refl _) hn hv
  intro n
  induction n with
  | zero =>
      intro H hcard hn hv
      have hceq : H.card = 0 := by omega
      have hempty : H = ∅ := Finset.card_eq_zero.mp hceq
      rw [hempty]
      exact hroot
  | succ n ih =>
      intro H hcard hn hv
      by_cases hne : H.Nonempty
      · obtain ⟨x,hxsel⟩ := hmin_exists H hne
        have hxmax := hmin_maximal H x hxsel
        rcases hxmax with ⟨hxH, hsz, hcnt⟩
        let F := H.erase x
        have hxnotF : x ∉ F := by simp [F]
        have hnF : Needed F := hneeded_erase_min H x hxsel hn
        have hvF : Valid F := hereditary H x hxH hv
        have hlt : F.card < H.card := Finset.card_erase_lt_of_mem hxH
        have hFle : F.card ≤ n := by omega
        have hcertF : Certified F := ih F hFle hnF hvF
        have hinsert : insert x F = H := Finset.insert_erase hxH
        have hstep : Certified (insert x F) :=
          stepClosed F x hcertF hxnotF
            (by rw [hinsert]; exact hxsel)
            (by rw [hinsert]; exact hn)
            (by rw [hinsert]; exact hv)
        rwa [hinsert] at hstep
      · have hempty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hempty]
        exact hroot

/-- Orbit transport of one minimum-selected insertion step. -/
theorem needed_certOrbit_minStep
    (Certified Valid Needed : Finset (Finset V) → Prop)
    (MinSel : Finset (Finset V) → Finset V → Prop)
    (hvalidperm : ∀ π H, Valid H ↔ Valid (permFamily π H))
    (hneededperm : ∀ π H, Needed H ↔ Needed (permFamily π H))
    (hminperm : ∀ π H x, MinSel H x ↔ MinSel (permFamily π H) (permLine π x))
    (hmin_maximal : ∀ H x, MinSel H x → MaximalSI H x)
    (scanStep : ∀ R x, Certified R → x ∉ R → MinSel (insert x R) x →
      Needed (insert x R) → Valid (insert x R) →
      CertOrbit Certified (insert x R)) :
    ∀ F x, CertOrbit Certified F → x ∉ F → MinSel (insert x F) x →
      Needed (insert x F) → Valid (insert x F) →
      CertOrbit Certified (insert x F) := by
  intro F x hcF hxnot hnsel hn hv
  rcases hcF with ⟨R, hcertR, π, hperm⟩
  let x0 := permLine π.symm x
  have hxx : permLine π x0 = x := permLine_symm_left π x
  have hx0not : x0 ∉ R := by
    intro hx0
    have hmem : permLine π x0 ∈ permFamily π R := Finset.mem_image_of_mem (permLine π) hx0
    rw [hxx, hperm] at hmem
    exact hxnot hmem
  have hinsertperm : permFamily π (insert x0 R) = insert x F := by
    rw [permFamily_insert, hxx, hperm]
  have hn0 : Needed (insert x0 R) := by
    have hp := hneededperm π (insert x0 R)
    apply hp.mpr
    rwa [hinsertperm]
  have hv0 : Valid (insert x0 R) := by
    have hp := hvalidperm π (insert x0 R)
    apply hp.mpr
    rwa [hinsertperm]
  have hnsel0 : MinSel (insert x0 R) x0 := by
    have hp := hminperm π (insert x0 R) x0
    apply hp.mpr
    rwa [hinsertperm, hxx]
  have hc0 := scanStep R x0 hcertR hx0not hnsel0 hn0 hv0
  rcases hc0 with ⟨Q, hcertQ, σ, hσ⟩
  refine ⟨Q, hcertQ, π * σ, ?_⟩
  rw [permFamily_comp, hσ, hinsertperm]

/-- Full need-guarded orbit no-omission theorem following only minimum-selected
deletions. -/
theorem all_needed_valid_certOrbit_of_minScanStep
    (Certified Valid Needed : Finset (Finset V) → Prop)
    (MinSel : Finset (Finset V) → Finset V → Prop)
    (hroot : Certified ∅)
    (hmin_exists : ∀ H, H.Nonempty → ∃ x, MinSel H x)
    (hmin_maximal : ∀ H x, MinSel H x → MaximalSI H x)
    (hvalidperm : ∀ π H, Valid H ↔ Valid (permFamily π H))
    (hneededperm : ∀ π H, Needed H ↔ Needed (permFamily π H))
    (hminperm : ∀ π H x, MinSel H x ↔ MinSel (permFamily π H) (permLine π x))
    (hneeded_erase_min : ∀ H x, MinSel H x → Needed H → Needed (H.erase x))
    (hereditary : ∀ H x, x ∈ H → Valid H → Valid (H.erase x))
    (scanStep : ∀ R x, Certified R → x ∉ R → MinSel (insert x R) x →
      Needed (insert x R) → Valid (insert x R) →
      CertOrbit Certified (insert x R)) :
    ∀ H, Needed H → Valid H → CertOrbit Certified H := by
  have hrootOrbit : CertOrbit Certified ∅ := by
    refine ⟨∅, hroot, 1, ?_⟩
    exact permFamily_one ∅
  have hstep : ∀ F x, CertOrbit Certified F → x ∉ F → MinSel (insert x F) x →
      Needed (insert x F) → Valid (insert x F) →
      CertOrbit Certified (insert x F) :=
    needed_certOrbit_minStep Certified Valid Needed MinSel hvalidperm hneededperm hminperm hmin_maximal scanStep
  suffices aux : ∀ n H, H.card ≤ n → Needed H → Valid H → CertOrbit Certified H by
    intro H hn hv
    exact aux H.card H (Nat.le_refl _) hn hv
  intro n
  induction n with
  | zero =>
      intro H hcard hn hv
      have hceq : H.card = 0 := by omega
      have hempty : H = ∅ := Finset.card_eq_zero.mp hceq
      rw [hempty]
      exact hrootOrbit
  | succ n ih =>
      intro H hcard hn hv
      by_cases hne : H.Nonempty
      · obtain ⟨x,hxsel⟩ := hmin_exists H hne
        have hxmax := hmin_maximal H x hxsel
        rcases hxmax with ⟨hxH, hsz, hcnt⟩
        let F := H.erase x
        have hxnotF : x ∉ F := by simp [F]
        have hnF : Needed F := hneeded_erase_min H x hxsel hn
        have hvF : Valid F := hereditary H x hxH hv
        have hlt : F.card < H.card := Finset.card_erase_lt_of_mem hxH
        have hFle : F.card ≤ n := by omega
        have hcertF : CertOrbit Certified F := ih F hFle hnF hvF
        have hinsert : insert x F = H := Finset.insert_erase hxH
        have hstepres : CertOrbit Certified (insert x F) :=
          hstep F x hcertF hxnotF
            (by rw [hinsert]; exact hxsel)
            (by rw [hinsert]; exact hn)
            (by rw [hinsert]; exact hv)
        rwa [hinsert] at hstepres
      · have hempty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hempty]
        exact hrootOrbit

#print axioms all_needed_valid_certified_of_minStep
#print axioms needed_certOrbit_minStep
#print axioms all_needed_valid_certOrbit_of_minScanStep

end MinNeededScanCoverage
