/-!
Arithmetic glue for the order-8 lowclique certificate.

This file isolates the pure incidence arithmetic behind `permitsCombinedArithmetic`: the
combined filter follows from the baseline cost/support facts of an eight-vertex incidence
profile.  It is intentionally independent of graph and geometry definitions.
-/

namespace E19Order8ArithmeticGlue

def costOf (x : Nat) : Nat := if x ≤ 3 then 2 else if x = 4 then 5 else 9

def incCost (xs : List Nat) : Nat := (xs.map costOf).sum

def countEq (xs : List Nat) (n : Nat) : Nat := (xs.filter fun x => x = n).length

def permitsCombinedArithmetic (q x : Nat) : Bool :=
  let test := fun n4 n5 =>
    let low := x - 4*n4 - 5*n5
    let k := 8 - n4 - n5
    4*n4 + 5*n5 ≤ x && low ≤ 3*k && 12 ≤ q + 24 - x + n4 + 2*n5
  test 0 0 || test 1 0 || test 2 0 || test 0 1

theorem countEq_cons (x n : Nat) (xs : List Nat) :
    countEq (x :: xs) n = (if x = n then 1 else 0) + countEq xs n := by
  unfold countEq
  rw [List.filter_cons]
  by_cases h : x = n
  · simp [h]
    omega
  · simp [h]

theorem highsum_le_sum (xs : List Nat) :
    4 * countEq xs 4 + 5 * countEq xs 5 ≤ xs.sum := by
  induction xs with
  | nil => simp [countEq]
  | cons x xs ih =>
      rw [countEq_cons x 4 xs, countEq_cons x 5 xs, List.sum_cons]
      by_cases h4 : x = 4
      · subst x
        simp
        omega
      · by_cases h5 : x = 5
        · subst x
          simp [h4]
          omega
        · simp [h4, h5]
          omega

theorem count45_le_length (xs : List Nat) :
    countEq xs 4 + countEq xs 5 ≤ xs.length := by
  induction xs with
  | nil => simp [countEq]
  | cons x xs ih =>
      rw [countEq_cons x 4 xs, countEq_cons x 5 xs]
      by_cases h4 : x = 4
      · subst x
        simp
        omega
      · by_cases h5 : x = 5
        · subst x
          simp [h4]
          omega
        · simp [h4, h5]
          omega

/-- Equivalent profile upper bound written without truncation-prone subtraction. -/
theorem sum_le_profile_bound_expanded (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 5) :
    xs.sum ≤ 3 * xs.length + countEq xs 4 + 2 * countEq xs 5 := by
  induction xs with
  | nil => simp [countEq]
  | cons x xs ih =>
      have hx : x ≤ 5 := h x (by simp)
      have hxs : ∀ y ∈ xs, y ≤ 5 := by
        intro y hy
        exact h y (by simp [hy])
      have ih' := ih hxs
      rw [countEq_cons x 4 xs, countEq_cons x 5 xs, List.sum_cons]
      by_cases h4 : x = 4
      · subst x
        simp
        omega
      · by_cases h5 : x = 5
        · subst x
          simp [h4]
          omega
        · have hxlow : x ≤ 3 := by omega
          simp [h4, h5]
          omega

theorem sum_le_profile_bound (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 5) :
    xs.sum ≤ 3 * (xs.length - countEq xs 4 - countEq xs 5) +
      4 * countEq xs 4 + 5 * countEq xs 5 := by
  have he := sum_le_profile_bound_expanded xs h
  have hc := count45_le_length xs
  omega

theorem incCost_eq_profile (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 5) :
    incCost xs = 2 * xs.length + 3 * countEq xs 4 + 7 * countEq xs 5 := by
  induction xs with
  | nil => simp [incCost, countEq]
  | cons x xs ih =>
      have hx : x ≤ 5 := h x (by simp)
      have hxs : ∀ y ∈ xs, y ≤ 5 := by
        intro y hy
        exact h y (by simp [hy])
      have ih' := ih hxs
      rw [incCost, List.map_cons, List.sum_cons, countEq_cons x 4 xs, countEq_cons x 5 xs]
      rw [incCost] at ih'
      by_cases hle : x ≤ 3
      · have hne4 : ¬ x = 4 := by omega
        have hne5 : ¬ x = 5 := by omega
        simp [costOf, hle, hne4, hne5]
        omega
      · by_cases h4 : x = 4
        · subst x
          simp [costOf]
          omega
        · have hx5 : x = 5 := by omega
          subst x
          simp [costOf]
          omega

/-- Exact list length eight implies that the four/five incidence counts fit in the profile. -/
theorem count45_le_eight (xs : List Nat) (hlen : xs.length = 8) :
    countEq xs 4 + countEq xs 5 ≤ 8 := by
  have hc := count45_le_length xs
  omega

/-- Pure arithmetic soundness of the combined incidence filter.  Here `q` is the number of
cover blocks and `xs` is the eight incidences.  The support hypothesis is stated for the
actual numbers of incidence-4 and incidence-5 vertices. -/
theorem permitsCombinedArithmetic_of_profile
    (q : Nat) (xs : List Nat)
    (hlen : xs.length = 8)
    (hbnd : ∀ x ∈ xs, x ≤ 5)
    (hcost : incCost xs ≤ 23)
    (hsupport : 12 ≤ q + 24 - xs.sum +
      countEq xs 4 + 2 * countEq xs 5) :
    permitsCombinedArithmetic q (xs.sum) = true := by
  let n4 := countEq xs 4
  let n5 := countEq xs 5
  have hcostid : incCost xs = 2 * xs.length + 3 * n4 + 7 * n5 := by
    simpa [n4, n5] using incCost_eq_profile xs hbnd
  have hcextra : 3 * n4 + 7 * n5 ≤ 7 := by
    omega
  have hcases :
      (n4 = 0 ∧ n5 = 0) ∨ (n4 = 1 ∧ n5 = 0) ∨
        (n4 = 2 ∧ n5 = 0) ∨ (n4 = 0 ∧ n5 = 1) := by
    omega
  have hhighle : 4 * n4 + 5 * n5 ≤ xs.sum := by
    simpa [n4, n5] using highsum_le_sum xs
  have hsumle : xs.sum ≤ 3 * (xs.length - n4 - n5) + 4 * n4 + 5 * n5 := by
    simpa [n4, n5] using sum_le_profile_bound xs hbnd
  have hlowle : xs.sum - 4 * n4 - 5 * n5 ≤ 3 * (8 - n4 - n5) := by
    omega
  rcases hcases with ⟨hn4, hn5⟩ | ⟨hn4, hn5⟩ | ⟨hn4, hn5⟩ | ⟨hn4, hn5⟩
  all_goals
    subst n4
    subst n5
    simp [permitsCombinedArithmetic]
    omega


/-- The combined filter follows directly when the four possible size-excess cases are already
known.  Here `a` and `b` are the numbers of size-4 and size-5 geometric blocks; the lower
bound `12 ≤ x` is the exact-cover edge/incidence bound. -/
theorem permitsCombinedArithmetic_of_size_profile
    (q x a b : Nat)
    (hcases :
      (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨
        (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1))
    (hxlo : 12 ≤ x)
    (hxhi : x ≤ 24 + a + 2 * b)
    (hsupport : 12 ≤ q + 24 + a + 2 * b - x) :
    permitsCombinedArithmetic q x = true := by
  rcases hcases with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  all_goals
    subst a
    subst b
    simp [permitsCombinedArithmetic]
    omega

#print axioms permitsCombinedArithmetic_of_size_profile

#print axioms permitsCombinedArithmetic_of_profile

end E19Order8ArithmeticGlue
