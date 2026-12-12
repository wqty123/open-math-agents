import HindmanSplitColoring

/-!
# Hindman extension with one enlarged line

This is a small strengthening of Hindman's one-point color shift.  Instead of joining the new
point only by pair lines, one distinguished residual line `A0` is enlarged by the new point.
The construction is valid when the shifted color of `A0` avoids every star-pair color.
Using the new top color `n` is the simplest sufficient case, since all star-pair colors are
strictly below `n`; in particular this happens when `A0` has high color zero.  The theorem is
stated with the weaker free-color hypothesis because an enlarged line only meets star pairs at
the new point.

Only properness is asserted for the extended family; the enlarged line itself need not be split.
-/

namespace HindmanEnlargedLineExtension

open scoped Classical
open HindmanSplitColoring

/-- Coloring used in the enlarged-line extension. -/
noncomputable def enlargedLineColor (n : ℕ) (A0 : Finset ℕ)
    (f cstar : Finset ℕ → ℕ) (A : Finset ℕ) : ℕ :=
  if A = insert (n + 1) A0 then shiftColor n A0 (f A0)
  else if n + 1 ∈ A then cstar A else shiftColor n A (f A)


/-- A residual line colored zero and not low at zero moves to the new top color. -/
theorem shiftColor_eq_top_of_zero_not_low
    (n : ℕ) (A0 : Finset ℕ) (c0 : ℕ)
    (hc0 : c0 = 0) (hnotlow : ¬ Low A0 0) :
    shiftColor n A0 c0 = n := by
  subst c0
  exact shiftColor_of_not_low_of_zero hnotlow

/-- With positive one-based positions, every nonempty line is automatically not low at zero. -/
theorem not_low_zero_of_positive_nonempty
    (A0 : Finset ℕ) (hne : A0.Nonempty)
    (hpos : ∀ x ∈ A0, 1 ≤ x) :
    ¬ Low A0 0 := by
  intro hlow
  rcases hne with ⟨x,hx⟩
  have hxpos := hpos x hx
  have hxle := hlow x hx
  omega

/-- Proper-coloring interface for the one-point extension in which the residual line `A0` is
enlarged to `insert (n+1) A0`.  Blocks through the new point are either that enlarged line or
star pairs `{x,n+1}` with `x ∉ A0`. -/
theorem exists_coloring_hindmanEnlargedLineExtension
    (L : Finset (Finset ℕ)) (n : ℕ) (A0 : Finset ℕ)
    (f cstar : Finset ℕ → ℕ)
    (hA0removed : A0 ∉ L)
    (hnewclass : ∀ A ∈ L, n + 1 ∈ A → A ≠ insert (n + 1) A0 →
      ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x ∉ A0 ∧ A = {x, n + 1})
    (hcstar : ∀ x : ℕ, 1 ≤ x → x ≤ n → cstar {x, n + 1} = x - 1)
    (hpaletteA0 : f A0 < n)
    (hpalette : ∀ A ∈ L, n + 1 ∉ A → f A < n)
    (hproperA0 : ∀ B ∈ L, n + 1 ∉ B → (A0 ∩ B).Nonempty → f A0 ≠ f B)
    (hproper0 : ∀ a ∈ L, ∀ b ∈ L, n + 1 ∉ a → n + 1 ∉ b →
      a ≠ b → (a ∩ b).Nonempty → f a ≠ f b)
    (hsplitA0 : Split A0 (f A0))
    (hsplit0 : ∀ A ∈ L, n + 1 ∉ A → Split A (f A))
    (hshiftA0free : ∀ x : ℕ, 1 ≤ x → x ≤ n → x ∉ A0 →
      shiftColor n A0 (f A0) ≠ x - 1) :
    ∃ c : Finset ℕ → ℕ,
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
      ∀ A ∈ L, c A ≤ n := by
  classical
  use enlargedLineColor n A0 f cstar
  constructor
  · intro a ha b hb hne hmeet
    simp only [enlargedLineColor]
    by_cases hae : a = insert (n + 1) A0
    · subst a
      by_cases hbe : b = insert (n + 1) A0
      · subst b
        exact False.elim (hne rfl)
      · rw [if_pos rfl, if_neg hbe]
        by_cases hnb : n + 1 ∈ b
        · rw [if_pos hnb]
          rcases hnewclass b hb hnb hbe with ⟨y, hypos, hyn, hyA0, rb⟩
          subst b
          rw [hcstar y hypos hyn]
          exact hshiftA0free y hypos hyn hyA0
        · rw [if_neg hnb]
          obtain ⟨z, hz⟩ := hmeet
          have hza : z ∈ insert (n + 1) A0 := (Finset.mem_inter.mp hz).1
          have hzb : z ∈ b := (Finset.mem_inter.mp hz).2
          have hzne : z ≠ n + 1 := by
            intro hzn
            subst z
            exact hnb hzb
          have hzA0 : z ∈ A0 := by
            have hzmem : z = n + 1 ∨ z ∈ A0 := by
              simpa [Finset.mem_insert] using hza
            rcases hzmem with hzn | hzA
            · exact False.elim (hzne hzn)
            · exact hzA
          have hbneA0 : b ≠ A0 := by
            intro h
            subst b
            exact hA0removed hb
          exact shiftColor_ne_of_intersect_of_ne_of_split
            hpaletteA0 (hpalette b hb hnb)
            (hproperA0 b hb hnb ⟨z, Finset.mem_inter.mpr ⟨hzA0, hzb⟩⟩)
            hsplitA0 (hsplit0 b hb hnb) hzA0 hzb
    · by_cases hbe : b = insert (n + 1) A0
      · subst b
        rw [if_neg hae, if_pos rfl]
        by_cases hna : n + 1 ∈ a
        · rw [if_pos hna]
          rcases hnewclass a ha hna hae with ⟨x, hxpos, hxn, hxA0out, ra⟩
          subst a
          rw [hcstar x hxpos hxn]
          exact (hshiftA0free x hxpos hxn hxA0out).symm
        · rw [if_neg hna]
          obtain ⟨z, hz⟩ := hmeet
          have hza : z ∈ a := (Finset.mem_inter.mp hz).1
          have hzbins : z ∈ insert (n + 1) A0 := (Finset.mem_inter.mp hz).2
          have hzne : z ≠ n + 1 := by
            intro hzn
            subst z
            exact hna hza
          have hzA0 : z ∈ A0 := by
            have hzmem : z = n + 1 ∨ z ∈ A0 := by
              simpa [Finset.mem_insert] using hzbins
            rcases hzmem with hzn | hzA
            · exact False.elim (hzne hzn)
            · exact hzA
          have haneA0 : a ≠ A0 := by
            intro h
            subst a
            exact hA0removed ha
          have hm := shiftColor_ne_of_intersect_of_ne_of_split
            (hpalette a ha hna) hpaletteA0
            ((hproperA0 a ha hna ⟨z, Finset.mem_inter.mpr ⟨hzA0, hza⟩⟩).symm)
            (hsplit0 a ha hna) hsplitA0 hza hzA0
          exact hm
      · rw [if_neg hae, if_neg hbe]
        by_cases hna : n + 1 ∈ a
        · by_cases hnb : n + 1 ∈ b
          · rw [if_pos hna, if_pos hnb]
            rcases hnewclass a ha hna hae with ⟨x, hxpos, hxn, hxA0, ra⟩
            rcases hnewclass b hb hnb hbe with ⟨y, hypos, hyn, hyA0, rb⟩
            subst a; subst b
            rw [hcstar x hxpos hxn, hcstar y hypos hyn]
            intro hxy
            have hxyeq : x = y := by omega
            subst y
            exact hne rfl
          · rw [if_pos hna, if_neg hnb]
            rcases hnewclass a ha hna hae with ⟨x, hxpos, hxn, hxA0, ra⟩
            subst a
            rw [hcstar x hxpos hxn]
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
            exact (shiftColor_ne_pred_of_mem hzb hxpos hxn (hsplit0 b hb hnb)).symm
        · by_cases hnb : n + 1 ∈ b
          · rw [if_neg hna, if_pos hnb]
            rcases hnewclass b hb hnb hbe with ⟨y, hypos, hyn, hyA0, rb⟩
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
            exact shiftColor_ne_pred_of_mem hza hypos hyn (hsplit0 a ha hna)
          · rw [if_neg hna, if_neg hnb]
            obtain ⟨z, hz⟩ := hmeet
            have hza : z ∈ a := (Finset.mem_inter.mp hz).1
            have hzb : z ∈ b := (Finset.mem_inter.mp hz).2
            exact shiftColor_ne_of_intersect_of_ne_of_split
              (hpalette a ha hna) (hpalette b hb hnb)
              (hproper0 a ha b hb hna hnb hne ⟨z, hz⟩)
              (hsplit0 a ha hna) (hsplit0 b hb hnb) hza hzb
  · intro A hA
    by_cases hAeq : A = insert (n + 1) A0
    · simp only [enlargedLineColor]
      rw [if_pos hAeq]
      exact shiftColor_le_of_lt hpaletteA0
    · simp only [enlargedLineColor]
      rw [if_neg hAeq]
      by_cases hnA : n + 1 ∈ A
      · rw [if_pos hnA]
        rcases hnewclass A hA hnA hAeq with ⟨x, hxpos, hxn, hxA0, rA⟩
        subst A
        rw [hcstar x hxpos hxn]
        omega
      · rw [if_neg hnA]
        exact shiftColor_le_of_lt (hpalette A hA hnA)

#print axioms shiftColor_eq_top_of_zero_not_low
#print axioms not_low_zero_of_positive_nonempty
#print axioms exists_coloring_hindmanEnlargedLineExtension

end HindmanEnlargedLineExtension
