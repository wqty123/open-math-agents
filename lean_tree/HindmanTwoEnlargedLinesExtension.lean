import HindmanEnlargedLineExtension

/-!
# Hindman extension enlarging two disjoint residual lines

This is the two-line analogue of `HindmanEnlargedLineExtension`.  The new point lies on two
distinguished enlarged lines; every other line through it is a star pair whose outside point is
not in either distinguished residual line.  Because the two enlarged lines meet at the new
point, their shifted colours must additionally be distinct.
-/

namespace HindmanTwoEnlargedLinesExtension

open Finset
open scoped Classical
open HindmanSplitColoring

/-- Colour assignment for the two-enlarged-line extension. -/
noncomputable def twoEnlargedLineColor (n : ℕ) (A₁ A₂ : Finset ℕ)
    (f cstar : Finset ℕ → ℕ) (B : Finset ℕ) : ℕ :=
  if B = insert (n + 1) A₁ then shiftColor n A₁ (f A₁)
  else if B = insert (n + 1) A₂ then shiftColor n A₂ (f A₂)
  else if n + 1 ∈ B then cstar B
  else shiftColor n B (f B)

/-- Two-enlarged-line Hindman extension. -/
theorem exists_coloring_hindmanTwoEnlargedLinesExtension
    (L : Finset (Finset ℕ)) (n : ℕ) (A₁ A₂ : Finset ℕ)
    (f cstar : Finset ℕ → ℕ)
    (hnewclass : ∀ A ∈ L, n + 1 ∈ A →
      A ≠ insert (n + 1) A₁ → A ≠ insert (n + 1) A₂ →
      ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x ∉ A₁ ∧ x ∉ A₂ ∧ A = {x, n + 1})
    (hcstar : ∀ x : ℕ, 1 ≤ x → x ≤ n → cstar {x, n + 1} = x - 1)
    (hpaletteA₁ : f A₁ < n) (hpaletteA₂ : f A₂ < n)
    (hpalette : ∀ A ∈ L, n + 1 ∉ A → f A < n)
    (hproperA₁ : ∀ B ∈ L, n + 1 ∉ B → (A₁ ∩ B).Nonempty → f A₁ ≠ f B)
    (hproperA₂ : ∀ B ∈ L, n + 1 ∉ B → (A₂ ∩ B).Nonempty → f A₂ ≠ f B)
    (hproper0 : ∀ a ∈ L, ∀ b ∈ L, n + 1 ∉ a → n + 1 ∉ b →
      a ≠ b → (a ∩ b).Nonempty → f a ≠ f b)
    (hsplitA₁ : HindmanSplitColoring.Split A₁ (f A₁))
    (hsplitA₂ : HindmanSplitColoring.Split A₂ (f A₂))
    (hsplit0 : ∀ A ∈ L, n + 1 ∉ A → HindmanSplitColoring.Split A (f A))
    (hshiftA₁free : ∀ x : ℕ, 1 ≤ x → x ≤ n → x ∉ A₁ →
      shiftColor n A₁ (f A₁) ≠ x - 1)
    (hshiftA₂free : ∀ x : ℕ, 1 ≤ x → x ≤ n → x ∉ A₂ →
      shiftColor n A₂ (f A₂) ≠ x - 1)
    (hshift12 : shiftColor n A₁ (f A₁) ≠ shiftColor n A₂ (f A₂)) :
    ∃ c : Finset ℕ → ℕ,
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
      ∀ A ∈ L, c A ≤ n := by
  classical
  use twoEnlargedLineColor n A₁ A₂ f cstar
  constructor
  · intro a ha b hb hne hmeet
    simp only [twoEnlargedLineColor]
    by_cases ha1 : a = insert (n + 1) A₁
    · subst a
      rw [if_pos rfl]
      by_cases hb1 : b = insert (n + 1) A₁
      · subst b
        exact False.elim (hne rfl)
      · rw [if_neg hb1]
        by_cases hb2 : b = insert (n + 1) A₂
        · subst b
          rw [if_pos rfl]
          exact hshift12
        · rw [if_neg hb2]
          by_cases hnb : n + 1 ∈ b
          · rw [if_pos hnb]
            rcases hnewclass b hb hnb hb1 hb2 with ⟨y, hypos, hyn, hyA₁, hyA₂, rb⟩
            subst b
            rw [hcstar y hypos hyn]
            exact hshiftA₁free y hypos hyn hyA₁
          · rw [if_neg hnb]
            obtain ⟨z, hz⟩ := hmeet
            have hza : z ∈ insert (n + 1) A₁ := (Finset.mem_inter.mp hz).1
            have hzb : z ∈ b := (Finset.mem_inter.mp hz).2
            have hzne : z ≠ n + 1 := by
              intro hzn
              subst z
              exact hnb hzb
            have hzA1 : z ∈ A₁ := by
              have hzmem : z = n + 1 ∨ z ∈ A₁ := by
                simpa [Finset.mem_insert] using hza
              rcases hzmem with hzn | hzA
              · exact False.elim (hzne hzn)
              · exact hzA
            exact HindmanSplitColoring.shiftColor_ne_of_intersect_of_ne_of_split
              hpaletteA₁ (hpalette b hb hnb)
              (hproperA₁ b hb hnb ⟨z, Finset.mem_inter.mpr ⟨hzA1, hzb⟩⟩)
              hsplitA₁ (hsplit0 b hb hnb) hzA1 hzb
    · rw [if_neg ha1]
      by_cases ha2 : a = insert (n + 1) A₂
      · subst a
        rw [if_pos rfl]
        by_cases hb1 : b = insert (n + 1) A₁
        · subst b
          rw [if_pos rfl]
          exact hshift12.symm
        · rw [if_neg hb1]
          by_cases hb2 : b = insert (n + 1) A₂
          · subst b
            exact False.elim (hne rfl)
          · rw [if_neg hb2]
            by_cases hnb : n + 1 ∈ b
            · rw [if_pos hnb]
              rcases hnewclass b hb hnb hb1 hb2 with ⟨y, hypos, hyn, hyA₁, hyA₂, rb⟩
              subst b
              rw [hcstar y hypos hyn]
              exact hshiftA₂free y hypos hyn hyA₂
            · rw [if_neg hnb]
              obtain ⟨z, hz⟩ := hmeet
              have hza : z ∈ insert (n + 1) A₂ := (Finset.mem_inter.mp hz).1
              have hzb : z ∈ b := (Finset.mem_inter.mp hz).2
              have hzne : z ≠ n + 1 := by
                intro hzn
                subst z
                exact hnb hzb
              have hzA2 : z ∈ A₂ := by
                have hzmem : z = n + 1 ∨ z ∈ A₂ := by
                  simpa [Finset.mem_insert] using hza
                rcases hzmem with hzn | hzA
                · exact False.elim (hzne hzn)
                · exact hzA
              exact HindmanSplitColoring.shiftColor_ne_of_intersect_of_ne_of_split
                hpaletteA₂ (hpalette b hb hnb)
                (hproperA₂ b hb hnb ⟨z, Finset.mem_inter.mpr ⟨hzA2, hzb⟩⟩)
                hsplitA₂ (hsplit0 b hb hnb) hzA2 hzb
      · rw [if_neg ha2]
        by_cases hna : n + 1 ∈ a
        · rw [if_pos hna]
          rcases hnewclass a ha hna ha1 ha2 with ⟨x, hxpos, hxn, hxA₁, hxA₂, ra⟩
          subst a
          rw [hcstar x hxpos hxn]
          by_cases hb1 : b = insert (n + 1) A₁
          · subst b
            rw [if_pos rfl]
            exact (hshiftA₁free x hxpos hxn hxA₁).symm
          · rw [if_neg hb1]
            by_cases hb2 : b = insert (n + 1) A₂
            · subst b
              rw [if_pos rfl]
              exact (hshiftA₂free x hxpos hxn hxA₂).symm
            · rw [if_neg hb2]
              by_cases hnb : n + 1 ∈ b
              · rw [if_pos hnb]
                rcases hnewclass b hb hnb hb1 hb2 with ⟨y, hypos, hyn, hyA₁, hyA₂, rb⟩
                subst b
                rw [hcstar y hypos hyn]
                intro hxy
                have hxyeq : x = y := by omega
                subst y
                exact hne rfl
              · rw [if_neg hnb]
                obtain ⟨z, hz⟩ := hmeet
                have hza : z ∈ ({x, n + 1} : Finset ℕ) := (Finset.mem_inter.mp hz).1
                have hzb : z ∈ b := (Finset.mem_inter.mp hz).2
                have zval : z = x ∨ z = n + 1 := by
                  simpa [Finset.mem_insert, Finset.mem_singleton] using hza
                have hzx : z = x := by
                  rcases zval with hzx | hzn
                  · exact hzx
                  · subst z
                    exact False.elim (hnb hzb)
                subst z
                exact (HindmanSplitColoring.shiftColor_ne_pred_of_mem hzb hxpos hxn
                  (hsplit0 b hb hnb)).symm
        · rw [if_neg hna]
          by_cases hb1 : b = insert (n + 1) A₁
          · subst b
            rw [if_pos rfl]
            obtain ⟨z, hz⟩ := hmeet
            have hza : z ∈ a := (Finset.mem_inter.mp hz).1
            have hzbins : z ∈ insert (n + 1) A₁ := (Finset.mem_inter.mp hz).2
            have hzne : z ≠ n + 1 := by
              intro hzn
              subst z
              exact hna hza
            have hzA1 : z ∈ A₁ := by
              have hzmem : z = n + 1 ∨ z ∈ A₁ := by
                simpa [Finset.mem_insert] using hzbins
              rcases hzmem with hzn | hzA
              · exact False.elim (hzne hzn)
              · exact hzA
            exact HindmanSplitColoring.shiftColor_ne_of_intersect_of_ne_of_split
              (hpalette a ha hna) hpaletteA₁
              ((hproperA₁ a ha hna ⟨z, Finset.mem_inter.mpr ⟨hzA1, hza⟩⟩).symm)
              (hsplit0 a ha hna) hsplitA₁ hza hzA1
          · rw [if_neg hb1]
            by_cases hb2 : b = insert (n + 1) A₂
            · subst b
              rw [if_pos rfl]
              obtain ⟨z, hz⟩ := hmeet
              have hza : z ∈ a := (Finset.mem_inter.mp hz).1
              have hzbins : z ∈ insert (n + 1) A₂ := (Finset.mem_inter.mp hz).2
              have hzne : z ≠ n + 1 := by
                intro hzn
                subst z
                exact hna hza
              have hzA2 : z ∈ A₂ := by
                have hzmem : z = n + 1 ∨ z ∈ A₂ := by
                  simpa [Finset.mem_insert] using hzbins
                rcases hzmem with hzn | hzA
                · exact False.elim (hzne hzn)
                · exact hzA
              exact HindmanSplitColoring.shiftColor_ne_of_intersect_of_ne_of_split
                (hpalette a ha hna) hpaletteA₂
                ((hproperA₂ a ha hna ⟨z, Finset.mem_inter.mpr ⟨hzA2, hza⟩⟩).symm)
                (hsplit0 a ha hna) hsplitA₂ hza hzA2
            · rw [if_neg hb2]
              by_cases hnb : n + 1 ∈ b
              · rw [if_pos hnb]
                rcases hnewclass b hb hnb hb1 hb2 with ⟨y, hypos, hyn, hyA₁, hyA₂, rb⟩
                subst b
                rw [hcstar y hypos hyn]
                obtain ⟨z, hz⟩ := hmeet
                have hza : z ∈ a := (Finset.mem_inter.mp hz).1
                have hzb : z ∈ ({y, n + 1} : Finset ℕ) := (Finset.mem_inter.mp hz).2
                have zval : z = y ∨ z = n + 1 := by
                  simpa [Finset.mem_insert, Finset.mem_singleton] using hzb
                have hzy : z = y := by
                  rcases zval with hzy | hzn
                  · exact hzy
                  · subst z
                    exact False.elim (hna hza)
                subst z
                exact HindmanSplitColoring.shiftColor_ne_pred_of_mem hza hypos hyn
                  (hsplit0 a ha hna)
              · rw [if_neg hnb]
                obtain ⟨z, hz⟩ := hmeet
                have hza : z ∈ a := (Finset.mem_inter.mp hz).1
                have hzb : z ∈ b := (Finset.mem_inter.mp hz).2
                exact HindmanSplitColoring.shiftColor_ne_of_intersect_of_ne_of_split
                  (hpalette a ha hna) (hpalette b hb hnb)
                  (hproper0 a ha b hb hna hnb hne ⟨z, hz⟩)
                  (hsplit0 a ha hna) (hsplit0 b hb hnb) hza hzb
  · intro A hA
    simp only [twoEnlargedLineColor]
    by_cases hA1 : A = insert (n + 1) A₁
    · rw [if_pos hA1]
      exact HindmanSplitColoring.shiftColor_le_of_lt hpaletteA₁
    · rw [if_neg hA1]
      by_cases hA2 : A = insert (n + 1) A₂
      · rw [if_pos hA2]
        exact HindmanSplitColoring.shiftColor_le_of_lt hpaletteA₂
      · rw [if_neg hA2]
        by_cases hnA : n + 1 ∈ A
        · rw [if_pos hnA]
          rcases hnewclass A hA hnA hA1 hA2 with ⟨x, hxpos, hxn, hxA₁, hxA₂, rA⟩
          subst A
          rw [hcstar x hxpos hxn]
          omega
        · rw [if_neg hnA]
          exact HindmanSplitColoring.shiftColor_le_of_lt (hpalette A hA hnA)

#print axioms exists_coloring_hindmanTwoEnlargedLinesExtension

end HindmanTwoEnlargedLinesExtension
