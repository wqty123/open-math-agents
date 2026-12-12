import PermutationNoOmission

/-!
# Need-guarded scan coverage

Shard-local scan evidence cannot be closed under every forward insertion: that would
force every shard to duplicate large parts of the global scan tree.  The correct local
obligation is weaker.  A finite witness chooses a semantically meaningful set `Needed`
of states (typically the ancestor/orbit closure of the shard's terminal rows), carries
all needed internal states, and proves insertion closure only when the insertion child
is itself needed.

This file isolates that logical interface.  It makes no computational assumption about
how `Needed` or the finite certificate are represented.
-/

namespace NeededScanCoverage

variable {V : Type} [DecidableEq V]
open SizeInterMaximality PermutationAction PermutationNoOmission

/-- Need-guarded labelled deletion induction. -/
theorem all_needed_valid_certified_of_stepClosed
    (Certified Valid Needed : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (hneeded_erase : ∀ H x, x ∈ H → Needed H → Needed (H.erase x))
    (hereditary : ∀ H x, x ∈ H → Valid H → Valid (H.erase x))
    (stepClosed : ∀ F x, Certified F → x ∉ F → Needed (insert x F) →
      Valid (insert x F) → MaximalSI (insert x F) x → Certified (insert x F)) :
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
      · obtain ⟨x, hxmax⟩ := exists_maximalSI H hne
        rcases hxmax with ⟨hxH, hsz, hcnt⟩
        let F := H.erase x
        have hxnotF : x ∉ F := by simp [F]
        have hnF : Needed F := hneeded_erase H x hxH hn
        have hvF : Valid F := hereditary H x hxH hv
        have hlt : F.card < H.card := Finset.card_erase_lt_of_mem hxH
        have hFle : F.card ≤ n := by omega
        have hcertF : Certified F := ih F hFle hnF hvF
        have hinsert : insert x F = H := Finset.insert_erase hxH
        have hstep : Certified (insert x F) :=
          stepClosed F x hcertF hxnotF
            (by rw [hinsert]; exact hn)
            (by rw [hinsert]; exact hv)
            (by rw [hinsert]; exact ⟨hxH, hsz, hcnt⟩)
        rwa [hinsert] at hstep
      · have hempty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hempty]
        exact hroot

/-- Orbit-lifted representative closure, guarded by a permutation-invariant `Needed`
predicate. -/
theorem needed_certOrbit_stepClosed
    (Certified Valid Needed : Finset (Finset V) → Prop)
    (hvalidperm : ∀ π H, Valid H ↔ Valid (permFamily π H))
    (hneededperm : ∀ π H, Needed H ↔ Needed (permFamily π H))
    (scanStep : ∀ R x, Certified R → x ∉ R → Needed (insert x R) →
      Valid (insert x R) → MaximalSI (insert x R) x →
      CertOrbit Certified (insert x R)) :
    ∀ F x, CertOrbit Certified F → x ∉ F → Needed (insert x F) →
      Valid (insert x F) → MaximalSI (insert x F) x →
      CertOrbit Certified (insert x F) := by
  intro F x hcF hxnot hn hv hxmax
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
  have hmax0 : MaximalSI (insert x0 R) x0 := by
    have hp := maximalSI_permLine π (insert x0 R) x0
    apply hp.mpr
    rwa [hinsertperm, hxx]
  have hc0 := scanStep R x0 hcertR hx0not hn0 hv0 hmax0
  rcases hc0 with ⟨Q, hcertQ, σ, hσ⟩
  refine ⟨Q, hcertQ, π * σ, ?_⟩
  rw [permFamily_comp, hσ, hinsertperm]

/-- Full need-guarded orbit no-omission theorem. -/
theorem all_needed_valid_certOrbit_of_scanStep
    (Certified Valid Needed : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (hvalidperm : ∀ π H, Valid H ↔ Valid (permFamily π H))
    (hneededperm : ∀ π H, Needed H ↔ Needed (permFamily π H))
    (hneeded_erase : ∀ H x, x ∈ H → Needed H → Needed (H.erase x))
    (hereditary : ∀ H x, x ∈ H → Valid H → Valid (H.erase x))
    (scanStep : ∀ R x, Certified R → x ∉ R → Needed (insert x R) →
      Valid (insert x R) → MaximalSI (insert x R) x →
      CertOrbit Certified (insert x R)) :
    ∀ H, Needed H → Valid H → CertOrbit Certified H := by
  have hrootOrbit : CertOrbit Certified ∅ := by
    refine ⟨∅, hroot, 1, ?_⟩
    exact permFamily_one ∅
  have hstep : ∀ F x, CertOrbit Certified F → x ∉ F → Needed (insert x F) →
      Valid (insert x F) → MaximalSI (insert x F) x →
      CertOrbit Certified (insert x F) :=
    needed_certOrbit_stepClosed Certified Valid Needed hvalidperm hneededperm scanStep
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
      · obtain ⟨x, hxmax⟩ := exists_maximalSI H hne
        rcases hxmax with ⟨hxH, hsz, hcnt⟩
        let F := H.erase x
        have hxnotF : x ∉ F := by simp [F]
        have hnF : Needed F := hneeded_erase H x hxH hn
        have hvF : Valid F := hereditary H x hxH hv
        have hlt : F.card < H.card := Finset.card_erase_lt_of_mem hxH
        have hFle : F.card ≤ n := by omega
        have hcertF : CertOrbit Certified F := ih F hFle hnF hvF
        have hinsert : insert x F = H := Finset.insert_erase hxH
        have hstepres : CertOrbit Certified (insert x F) :=
          hstep F x hcertF hxnotF
            (by rw [hinsert]; exact hn)
            (by rw [hinsert]; exact hv)
            (by rw [hinsert]; exact ⟨hxH, hsz, hcnt⟩)
        rwa [hinsert] at hstepres
      · have hempty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hempty]
        exact hrootOrbit

#print axioms all_needed_valid_certified_of_stepClosed
#print axioms needed_certOrbit_stepClosed
#print axioms all_needed_valid_certOrbit_of_scanStep

end NeededScanCoverage
