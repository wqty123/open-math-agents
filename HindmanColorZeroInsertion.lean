import HindmanSplitColoring

/-!
# Hindman color-zero edge insertion

Hindman's shifted coloring does more than add an isolated point.  If the residual line `A`
has color zero, its shifted color is the new top color `n`, while all new star pairs use old
colors.  Hence the star pairs at the endpoints of `A` can be merged back into `A`.  This file
packages that abstract insertion step.
-/

namespace HindmanSplitColoring

open scoped Classical

/-- Remove the residual line `A` and exactly those new-point star pairs whose outside endpoint
lies in `A`, then insert the enlarged line `A∪{n+1}`. -/
def mergeIntoLineFamily (L : Finset (Finset ℕ)) (n : ℕ) (A : Finset ℕ) :
    Finset (Finset ℕ) :=
  insert (insert (n + 1) A) (L.filter fun E =>
    if n + 1 ∈ E then
      ∀ x ∈ A, E ≠ ({x, n + 1} : Finset ℕ)
    else
      E ≠ A)

lemma shiftColor_eq_n_of_color_zero {n : ℕ} {A : Finset ℕ}
    (hne : A.Nonempty) (hpos : ∀ x ∈ A, 1 ≤ x) :
    shiftColor n A 0 = n := by
  apply shiftColor_of_not_low_of_zero
  intro hlow
  obtain ⟨x, hx⟩ := hne
  have hx0 : x ≤ 0 := hlow x hx
  have hx1 : 1 ≤ x := hpos x hx
  omega

/-- Abstract color-zero insertion theorem.  The input is exactly the hypothesis package of
Hindman's one-point extension, plus a residual line `A` of color zero whose points are the
usual positive Hindman indices.  The output is a proper `(n+1)`-palette coloring of the family
in which the endpoint star pairs have been merged into `A`. -/
theorem exists_coloring_mergeIntoLine_of_hindman_colorZero
    (L : Finset (Finset ℕ)) (n : ℕ) (A : Finset ℕ)
    (f cstar : Finset ℕ → ℕ)
    (hA : A ∈ L) (hAnew : n + 1 ∉ A) (hfA : f A = 0)
    (hAne : A.Nonempty) (hApos : ∀ x ∈ A, 1 ≤ x)
    (hstar : ∀ B ∈ L, n + 1 ∈ B →
      ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ B = {x, n + 1})
    (hcstar : ∀ x : ℕ, 1 ≤ x → x ≤ n → cstar {x, n + 1} = x - 1)
    (hpalette : ∀ B ∈ L, n + 1 ∉ B → f B < n)
    (hproper0 : ∀ a ∈ L, ∀ b ∈ L, n + 1 ∉ a → n + 1 ∉ b →
      a ≠ b → (a ∩ b).Nonempty → f a ≠ f b)
    (hsplit0 : ∀ B ∈ L, n + 1 ∉ B → Split B (f B))
    (hpoints : ∀ B ∈ L, n + 1 ∉ B → ∀ x ∈ B, x ≤ n) :
    ∃ c : Finset ℕ → ℕ,
      (∀ a ∈ mergeIntoLineFamily L n A,
        ∀ b ∈ mergeIntoLineFamily L n A,
        a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
      (∀ B ∈ mergeIntoLineFamily L n A, c B < n + 1) := by
  classical
  obtain ⟨c0, hp⟩ :=
    exists_hindman_onePointExtension L n f cstar hstar hcstar hpalette hproper0 hsplit0 hpoints
  obtain ⟨hcproper, hp⟩ := hp
  obtain ⟨hcsplit, hp⟩ := hp
  obtain ⟨hcpalette, hp⟩ := hp
  obtain ⟨hcold, hcstar0⟩ := hp
  let E0 : Finset ℕ := insert (n + 1) A
  have hcA0 : c0 A = shiftColor n A (f A) := hcold A hA hAnew
  have hcA : c0 A = n := by
    rw [hcA0, hfA]
    exact shiftColor_eq_n_of_color_zero hAne hApos
  use fun B => if B = E0 then n else c0 B
  constructor
  · intro a ha b hb hne hmeet
    rw [mergeIntoLineFamily, Finset.mem_insert] at ha hb
    by_cases haE : a = E0
    · by_cases hbE : b = E0
      · subst a; subst b
        exact False.elim (hne rfl)
      · subst a
        rw [if_pos rfl, if_neg hbE]
        have hbL0 : b ∈ L.filter (fun E =>
          if n + 1 ∈ E then ∀ x ∈ A, E ≠ ({x, n + 1} : Finset ℕ) else E ≠ A) := by
          rcases hb with hbEfalse | hbkeep
          · exact False.elim (hbE hbEfalse)
          · exact hbkeep
        have hbL : b ∈ L := (Finset.mem_filter.mp hbL0).1
        have hbkeep := (Finset.mem_filter.mp hbL0).2
        obtain ⟨z, hz⟩ := hmeet
        have hza : z ∈ E0 := (Finset.mem_inter.mp hz).1
        have hzb : z ∈ b := (Finset.mem_inter.mp hz).2
        have zcases : z = n + 1 ∨ z ∈ A := by
          have hzins := Finset.mem_insert.mp hza
          rcases hzins with hzn | hzA
          · exact Or.inl hzn
          · exact Or.inr hzA
        rcases zcases with hzn | hzA
        · subst z
          have hnb : n + 1 ∈ b := hzb
          have hkeepnew : ∀ x ∈ A, b ≠ ({x, n + 1} : Finset ℕ) := by
            simpa [hnb] using hbkeep
          rcases hstar b hbL hnb with ⟨x, hxpos, hxn, rbx⟩
          have hcb : c0 b = x - 1 := by
            subst b
            exact hcstar0 x hxpos hxn
          rw [hcb]
          omega
        · have hnb : n + 1 ∉ b := by
            intro hnin
            have hkeepnew : ∀ x ∈ A, b ≠ ({x, n + 1} : Finset ℕ) := by
              simpa [hnin] using hbkeep
            rcases hstar b hbL hnin with ⟨x, hxpos, hxn, rbx⟩
            have hzmemb : z ∈ b := hzb
            rw [rbx] at hzmemb
            have zval : z = x ∨ z = n + 1 := by
              simpa [Finset.mem_insert, Finset.mem_singleton] using hzmemb
            have hzx : z = x := by
              rcases zval with hzx | hzn
              · exact hzx
              · subst z
                exact False.elim (hAnew hzA)
            have beq : b = ({z, n + 1} : Finset ℕ) := by
              rw [rbx, hzx]
            exact (hkeepnew z hzA) beq
          have hbneA : b ≠ A := by
            simpa [hnb] using hbkeep
          have hmeetAb : (A ∩ b).Nonempty := ⟨z, Finset.mem_inter.mpr ⟨hzA, hzb⟩⟩
          have hneAb : A ≠ b := hbneA.symm
          have hcneq := hcproper A hA b hbL hneAb hmeetAb
          rw [hcA] at hcneq
          exact hcneq
    · by_cases hbE : b = E0
      · subst b
        rw [if_neg haE, if_pos rfl]
        have haL0 : a ∈ L.filter (fun E =>
          if n + 1 ∈ E then ∀ x ∈ A, E ≠ ({x, n + 1} : Finset ℕ) else E ≠ A) := by
          rcases ha with haEfalse | hakeep
          · exact False.elim (haE haEfalse)
          · exact hakeep
        have haL : a ∈ L := (Finset.mem_filter.mp haL0).1
        have hakeep := (Finset.mem_filter.mp haL0).2
        obtain ⟨z, hz⟩ := hmeet
        have hza : z ∈ a := (Finset.mem_inter.mp hz).1
        have hzbE : z ∈ E0 := (Finset.mem_inter.mp hz).2
        have zcases : z = n + 1 ∨ z ∈ A := by
          have hzins := Finset.mem_insert.mp hzbE
          rcases hzins with hzn | hzA
          · exact Or.inl hzn
          · exact Or.inr hzA
        rcases zcases with hzn | hzA
        · subst z
          have hna : n + 1 ∈ a := hza
          have hkeepnew : ∀ x ∈ A, a ≠ ({x, n + 1} : Finset ℕ) := by
            simpa [hna] using hakeep
          rcases hstar a haL hna with ⟨x, hxpos, hxn, rax⟩
          have hca : c0 a = x - 1 := by
            subst a
            exact hcstar0 x hxpos hxn
          rw [hca]
          omega
        · have hna : n + 1 ∉ a := by
            intro hnin
            have hkeepnew : ∀ x ∈ A, a ≠ ({x, n + 1} : Finset ℕ) := by
              simpa [hnin] using hakeep
            rcases hstar a haL hnin with ⟨x, hxpos, hxn, rax⟩
            have hzmema : z ∈ a := hza
            rw [rax] at hzmema
            have zval : z = x ∨ z = n + 1 := by
              simpa [Finset.mem_insert, Finset.mem_singleton] using hzmema
            have hzx : z = x := by
              rcases zval with hzx | hzn
              · exact hzx
              · subst z
                exact False.elim (hAnew hzA)
            have aeq : a = ({z, n + 1} : Finset ℕ) := by
              rw [rax, hzx]
            exact (hkeepnew z hzA) aeq
          have haneA : a ≠ A := by
            simpa [hna] using hakeep
          have hmeetab : (a ∩ A).Nonempty := ⟨z, Finset.mem_inter.mpr ⟨hza, hzA⟩⟩
          have hcneq := hcproper a haL A hA haneA hmeetab
          rw [hcA] at hcneq
          exact hcneq
      · rw [if_neg haE, if_neg hbE]
        have haL0 : a ∈ L.filter (fun E =>
          if n + 1 ∈ E then ∀ x ∈ A, E ≠ ({x, n + 1} : Finset ℕ) else E ≠ A) := by
          rcases ha with haEfalse | hakeep
          · exact False.elim (haE haEfalse)
          · exact hakeep
        have hbL0 : b ∈ L.filter (fun E =>
          if n + 1 ∈ E then ∀ x ∈ A, E ≠ ({x, n + 1} : Finset ℕ) else E ≠ A) := by
          rcases hb with hbEfalse | hbkeep
          · exact False.elim (hbE hbEfalse)
          · exact hbkeep
        exact hcproper a (Finset.mem_filter.mp haL0).1 b (Finset.mem_filter.mp hbL0).1 hne hmeet
  · intro B hB
    rw [mergeIntoLineFamily, Finset.mem_insert] at hB
    by_cases hBE : B = E0
    · rw [if_pos hBE]
      omega
    · rw [if_neg hBE]
      have hBL0 : B ∈ L.filter (fun E =>
        if n + 1 ∈ E then ∀ x ∈ A, E ≠ ({x, n + 1} : Finset ℕ) else E ≠ A) := by
        rcases hB with hBEfalse | hBkeep
        · exact False.elim (hBE hBEfalse)
        · exact hBkeep
      exact hcpalette B (Finset.mem_filter.mp hBL0).1

#print axioms exists_coloring_mergeIntoLine_of_hindman_colorZero

end HindmanSplitColoring
