import Mathlib.Tactic

/-!
# Hindman split-color shifting

This file isolates the arithmetic core of Hindman's one-point extension construction.  It uses
pointwise inequalities rather than `min'`/`max'`: a line is low if every point is at most its
color, and high if every point is strictly above its color.  This is equivalent to the usual
finite-set minimum/maximum formulation for nonempty lines, but is easier to use in the color
shift proof.
-/

namespace HindmanSplitColoring

open scoped Classical

/-- Every point of `A` is at most color `c`. -/
def Low (A : Finset ℕ) (c : ℕ) : Prop := ∀ x ∈ A, x ≤ c

/-- Every point of `A` is strictly above color `c`. -/
def High (A : Finset ℕ) (c : ℕ) : Prop := ∀ x ∈ A, c < x

/-- Hindman's split alternative at a line. -/
def Split (A : Finset ℕ) (c : ℕ) : Prop := High A c ∨ Low A c

/-- Hindman's shifted color after adding one new point `n+1`: low lines keep their color,
color-zero high lines move to the new top color `n`, and other high lines drop by one. -/
noncomputable def shiftColor (n : ℕ) (A : Finset ℕ) (c : ℕ) : ℕ :=
  if Low A c then c else if c = 0 then n else c - 1

theorem shiftColor_of_low {n c : ℕ} {A : Finset ℕ} (h : Low A c) :
    shiftColor n A c = c := by
  rw [shiftColor, if_pos h]

theorem shiftColor_of_not_low_of_zero {n : ℕ} {A : Finset ℕ} (h : ¬ Low A 0) :
    shiftColor n A 0 = n := by
  rw [shiftColor, if_neg h, if_pos rfl]

theorem shiftColor_of_not_low_of_pos {n c : ℕ} {A : Finset ℕ}
    (h : ¬ Low A c) (hc : c ≠ 0) :
    shiftColor n A c = c - 1 := by
  rw [shiftColor, if_neg h, if_neg hc]

/-- The shifted color still satisfies the split alternative. -/
theorem split_shiftColor {n c : ℕ} {A : Finset ℕ}
    (hpoints : ∀ x ∈ A, x ≤ n)
    (hsplit : Split A c) :
    Split A (shiftColor n A c) := by
  by_cases hlow : Low A c
  · rw [shiftColor_of_low hlow]
    exact Or.inr hlow
  · by_cases hc0 : c = 0
    · subst c
      rw [shiftColor_of_not_low_of_zero hlow]
      exact Or.inr fun x hx => hpoints x hx
    · rw [shiftColor_of_not_low_of_pos hlow hc0]
      rcases hsplit with hhigh | hlow'
      · exact Or.inl fun x hx => by
          have hxh := hhigh x hx
          omega
      · exact False.elim (hlow hlow')

/-- Core old-line properness preservation: if two originally differently colored split lines
meet, their shifted colors remain different.  The input palette bound is `c,d < n`. -/
theorem shiftColor_ne_of_intersect_of_ne_of_split
    {n c d : ℕ} {A B : Finset ℕ}
    (hcn : c < n) (hdn : d < n)
    (hcd : c ≠ d)
    (hsA : Split A c) (hsB : Split B d)
    {x : ℕ} (hxA : x ∈ A) (hxB : x ∈ B) :
    shiftColor n A c ≠ shiftColor n B d := by
  by_cases hlowA : Low A c
  · by_cases hlowB : Low B d
    · rw [shiftColor_of_low hlowA, shiftColor_of_low hlowB]
      exact hcd
    · rw [shiftColor_of_low hlowA]
      by_cases hd0 : d = 0
      · subst d
        rw [shiftColor_of_not_low_of_zero hlowB]
        omega
      · rw [shiftColor_of_not_low_of_pos hlowB hd0]
        rcases hsB with hhighB | hlowB'
        · intro heq
          have hxle : x ≤ c := hlowA x hxA
          have hxgt : d < x := hhighB x hxB
          omega
        · exact False.elim (hlowB hlowB')
  · by_cases hlowB : Low B d
    · rw [shiftColor_of_low hlowB]
      by_cases hc0 : c = 0
      · subst c
        rw [shiftColor_of_not_low_of_zero hlowA]
        omega
      · rw [shiftColor_of_not_low_of_pos hlowA hc0]
        rcases hsA with hhighA | hlowA'
        · intro heq
          have hxle : x ≤ d := hlowB x hxB
          have hxgt : c < x := hhighA x hxA
          omega
        · exact False.elim (hlowA hlowA')
    · by_cases hc0 : c = 0
      · subst c
        rw [shiftColor_of_not_low_of_zero hlowA]
        by_cases hd0 : d = 0
        · subst d
          exact False.elim (hcd rfl)
        · rw [shiftColor_of_not_low_of_pos hlowB hd0]
          omega
      · by_cases hd0 : d = 0
        · subst d
          rw [shiftColor_of_not_low_of_zero hlowB,
            shiftColor_of_not_low_of_pos hlowA hc0]
          omega
        · rw [shiftColor_of_not_low_of_pos hlowA hc0,
            shiftColor_of_not_low_of_pos hlowB hd0]
          omega

/-- A shifted old line cannot use the color `x-1` of the new pair `{x,n+1}` when `x` lies in
that old line. -/
theorem shiftColor_ne_pred_of_mem
    {n c x : ℕ} {A : Finset ℕ}
    (hxA : x ∈ A) (hxpos : 1 ≤ x) (hxn : x ≤ n)
    (hsA : Split A c) :
    shiftColor n A c ≠ x - 1 := by
  by_cases hlow : Low A c
  · rw [shiftColor_of_low hlow]
    have hxle : x ≤ c := hlow x hxA
    omega
  · by_cases hc0 : c = 0
    · subst c
      rw [shiftColor_of_not_low_of_zero hlow]
      omega
    · rw [shiftColor_of_not_low_of_pos hlow hc0]
      rcases hsA with hhigh | hlow'
      · have hxgt : c < x := hhigh x hxA
        omega
      · exact False.elim (hlow hlow')



/-- The shifted color stays inside the extended palette `0,...,n` when the input color is below `n`. -/
theorem shiftColor_lt_succ_of_lt {n c : ℕ} {A : Finset ℕ} (hc : c < n) :
    shiftColor n A c < n + 1 := by
  classical
  rw [shiftColor]
  by_cases hlow : Low A c
  · rw [if_pos hlow]
    omega
  · rw [if_neg hlow]
    by_cases hz : c = 0
    · rw [if_pos hz]
      omega
    · rw [if_neg hz]
      omega

/-- Full abstract Hindman one-point extension, packaged in the same style as the finite
one-point interfaces.  Residual blocks are exactly those avoiding the new point `n+1`; every
block through `n+1` is assumed to be a star pair.  The construction keeps low lines, moves
high zero-lines to `n`, drops other high lines by one, and colors `{x,n+1}` by `x-1`. -/
theorem exists_hindman_onePointExtension
    (L : Finset (Finset ℕ)) (n : ℕ)
    (f cstar : Finset ℕ → ℕ)
    (hstar : ∀ A ∈ L, n + 1 ∈ A →
      ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ A = {x, n + 1})
    (hcstar : ∀ x : ℕ, 1 ≤ x → x ≤ n → cstar {x, n + 1} = x - 1)
    (hpalette : ∀ A ∈ L, n + 1 ∉ A → f A < n)
    (hproper0 : ∀ a ∈ L, ∀ b ∈ L, n + 1 ∉ a → n + 1 ∉ b →
      a ≠ b → (a ∩ b).Nonempty → f a ≠ f b)
    (hsplit0 : ∀ A ∈ L, n + 1 ∉ A → Split A (f A))
    (hpoints : ∀ A ∈ L, n + 1 ∉ A → ∀ x ∈ A, x ≤ n) :
    ∃ c : Finset ℕ → ℕ,
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
      (∀ A ∈ L, Split A (c A)) ∧
      (∀ A ∈ L, c A < n + 1) ∧
      (∀ A ∈ L, n + 1 ∉ A → c A = shiftColor n A (f A)) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ n → c {x, n + 1} = x - 1) := by
  classical
  use fun A => if n + 1 ∈ A then cstar A else shiftColor n A (f A)
  constructor
  · intro a ha b hb hne hmeet
    by_cases hna : n + 1 ∈ a
    · by_cases hnb : n + 1 ∈ b
      · rw [if_pos hna, if_pos hnb]
        rcases hstar a ha hna with ⟨x, hxpos, hxn, rax⟩
        rcases hstar b hb hnb with ⟨y, hypos, hyn, rby⟩
        subst a; subst b
        rw [hcstar x hxpos hxn, hcstar y hypos hyn]
        intro hxy
        have hxyeq : x = y := by omega
        subst y
        exact hne rfl
      · rw [if_pos hna, if_neg hnb]
        rcases hstar a ha hna with ⟨x, hxpos, hxn, rax⟩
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
        rcases hstar b hb hnb with ⟨y, hypos, hyn, rby⟩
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
        have hm := shiftColor_ne_pred_of_mem hza hypos hyn (hsplit0 a ha hna)
        exact hm
      · rw [if_neg hna, if_neg hnb]
        obtain ⟨z, hz⟩ := hmeet
        have hza : z ∈ a := (Finset.mem_inter.mp hz).1
        have hzb : z ∈ b := (Finset.mem_inter.mp hz).2
        exact shiftColor_ne_of_intersect_of_ne_of_split
          (hpalette a ha hna) (hpalette b hb hnb)
          (hproper0 a ha b hb hna hnb hne ⟨z, hz⟩)
          (hsplit0 a ha hna) (hsplit0 b hb hnb) hza hzb
  constructor
  · intro A hA
    by_cases hnA : n + 1 ∈ A
    · rw [if_pos hnA]
      rcases hstar A hA hnA with ⟨x, hxpos, hxn, rx⟩
      subst A
      rw [hcstar x hxpos hxn]
      left
      intro z hz
      have zval : z = x ∨ z = n + 1 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hz
      rcases zval with rfl | rfl <;> omega
    · rw [if_neg hnA]
      exact split_shiftColor (hpoints A hA hnA) (hsplit0 A hA hnA)
  · constructor
    · intro A hA
      by_cases hnA : n + 1 ∈ A
      · rw [if_pos hnA]
        rcases hstar A hA hnA with ⟨x, hxpos, hxn, rx⟩
        subst A
        rw [hcstar x hxpos hxn]
        omega
      · rw [if_neg hnA]
        exact shiftColor_lt_succ_of_lt (hpalette A hA hnA)
    · constructor
      · intro A hA hnA
        rw [if_neg hnA]
      · intro x hxpos hxn
        have hmem : n + 1 ∈ ({x, n + 1} : Finset ℕ) := by simp
        rw [if_pos hmem]
        exact hcstar x hxpos hxn

#print axioms exists_hindman_onePointExtension

#print axioms split_shiftColor
#print axioms shiftColor_ne_of_intersect_of_ne_of_split
#print axioms shiftColor_ne_pred_of_mem

end HindmanSplitColoring
