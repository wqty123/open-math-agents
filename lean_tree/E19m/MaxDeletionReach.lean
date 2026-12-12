import E19m.Sat
import Mathlib.Tactic.Cases

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19MaxDeletion

abbrev Fam := Finset (Finset (Fin 13))

/-- Abstract completeness theorem for maximum-deletion forward certificates.

`Good W B` is the filtered one-line extension predicate certified by the scan.
`Maximal H B` is any deletion rule for which every nonempty family has a witness.
The theorem needs no canonicalization: states may be arbitrary labeled representatives. -/
theorem reach_family_maxdeletion {ι : Type*}
    (states : ι → Fam)
    (Good : Fam → Finset (Fin 13) → Prop)
    (Maximal : Fam → Finset (Fin 13) → Prop)
    (Valid : Fam → Prop)
    (hstep : ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → Good W B →
      ∃ i' e', states i' = img e' (insert B W))
    (hgood_delete : ∀ H e, Valid H → e ∈ H → Maximal H e → Good (H.erase e) e)
    (hexmax : ∀ H, H.Nonempty → ∃ e ∈ H, Maximal H e)
    (hvalid_erase : ∀ H e, Valid H → e ∈ H → Valid (H.erase e))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    ∀ H, Valid H → ∃ i e, states i = img e H := by
  intro H hval
  induction' hn : H.card using Nat.strong_induction_on with n ih generalizing H
  by_cases hempty : H = ∅
  · subst H
    exact ⟨i0, e0, hroot⟩
  · have hne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨e, heH, hmax⟩ := hexmax H hne
    let W := H.erase e
    have hltW : W.card < n := by
      have hce : W.card < H.card := Finset.card_erase_lt_of_mem heH
      omega
    have hvalW : Valid W := hvalid_erase H e hval heH
    obtain ⟨i, ei, hi⟩ := ih W.card hltW W hvalW rfl
    obtain ⟨i', ei', hi'⟩ := hstep i ei W e hi (hgood_delete H e hval heH hmax)
    refine ⟨i', ei', ?_⟩
    have hinsert : insert e W = H := by
      rw [Finset.insert_erase heH]
    rwa [hinsert] at hi'

#print axioms reach_family_maxdeletion

end E19MaxDeletion
