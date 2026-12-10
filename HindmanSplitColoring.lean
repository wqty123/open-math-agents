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

#print axioms split_shiftColor
#print axioms shiftColor_ne_of_intersect_of_ne_of_split
#print axioms shiftColor_ne_pred_of_mem

end HindmanSplitColoring
