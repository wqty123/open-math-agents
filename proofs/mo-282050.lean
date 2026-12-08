import OMAStatements.S_mo_282050

namespace OMA.S_mo_282050_Proof

open OMA.S_mo_282050
open scoped Matrix

/-! ### 1. Determinant brackets and cross-ratio obstruction polynomials -/

private noncomputable def coordVar (i : Labels) (k : Coord) : CoordinatePolynomial :=
  MvPolynomial.X (i, k)

/-- The `3 × 3` determinant polynomial of the three lifts `p a, p b, p c`. -/
private noncomputable def detPoly (a b c : Labels) : CoordinatePolynomial :=
  coordVar a 0 * (coordVar b 1 * coordVar c 2 - coordVar b 2 * coordVar c 1) -
  coordVar a 1 * (coordVar b 0 * coordVar c 2 - coordVar b 2 * coordVar c 0) +
  coordVar a 2 * (coordVar b 0 * coordVar c 1 - coordVar b 1 * coordVar c 0)

private def detVal (p : Lifts) (a b c : Labels) : ℂ :=
  Matrix.det (Matrix.of ![p a, p b, p c])

private lemma eval_detPoly (p : Lifts) (a b c : Labels) :
    MvPolynomial.eval (fun ij => p ij.1 ij.2) (detPoly a b c) = detVal p a b c := by
  unfold detPoly detVal coordVar
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

/-- Cross-ratio obstruction polynomial for a 5-tuple `(a, b, c, d, e)` and permutation `σ`. -/
private noncomputable def obsPoly (a b c d e : Labels) (σ : Equiv.Perm Labels) :
    CoordinatePolynomial :=
  detPoly a b c * detPoly a d e * detPoly (σ a) (σ b) (σ d) * detPoly (σ a) (σ c) (σ e) -
  detPoly a b d * detPoly a c e * detPoly (σ a) (σ b) (σ c) * detPoly (σ a) (σ d) (σ e)

private lemma eval_obsPoly (p : Lifts) (a b c d e : Labels) (σ : Equiv.Perm Labels) :
    MvPolynomial.eval (fun ij => p ij.1 ij.2) (obsPoly a b c d e σ) =
      detVal p a b c * detVal p a d e * detVal p (σ a) (σ b) (σ d) * detVal p (σ a) (σ c) (σ e) -
      detVal p a b d * detVal p a c e * detVal p (σ a) (σ b) (σ c) * detVal p (σ a) (σ d) (σ e) := by
  unfold obsPoly
  simp [eval_detPoly]

/-! ### 2. How `detVal` transforms under a linear equivalence `g` -/

private lemma detVal_comp_linearEquiv (p : Lifts) (g : CoordinateEquiv) (a b c : Labels) :
    detVal (fun i => g (p i)) a b c =
      Matrix.det (LinearMap.toMatrix' g.toLinearMap) * detVal p a b c := by
  unfold detVal
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![p a, p b, p c]
  let M : Matrix (Fin 3) (Fin 3) ℂ := LinearMap.toMatrix' g.toLinearMap
  have hmul : Matrix.of ![g (p a), g (p b), g (p c)] = A * Mᵀ := by
    ext i j
    have hg : ∀ v : Coord → ℂ, g v = M.mulVec v := fun v => by
      change g.toLinearMap v = (LinearMap.toMatrix' g.toLinearMap).mulVec v
      exact (LinearMap.toMatrix'_mulVec g.toLinearMap v).symm
    fin_cases i
    · change g (p a) j = (A * Mᵀ) 0 j
      rw [hg (p a), Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [A, Matrix.transpose_apply, mul_comm]
    · change g (p b) j = (A * Mᵀ) 1 j
      rw [hg (p b), Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [A, Matrix.transpose_apply, mul_comm]
    · change g (p c) j = (A * Mᵀ) 2 j
      rw [hg (p c), Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [A, Matrix.transpose_apply, mul_comm]
  rw [hmul, Matrix.det_mul, Matrix.det_transpose, mul_comm]

private lemma detVal_scale (p : Lifts) (l : Labels → ℂ) (σ : Equiv.Perm Labels)
    (a b c : Labels) :
    detVal (fun i => l i • p (σ i)) a b c =
      l a * l b * l c * detVal p (σ a) (σ b) (σ c) := by
  unfold detVal
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma eval_obsPoly_eq_zero_of_perm (p : Lifts) (hp : ∀ i, p i ≠ 0)
    (g : CoordinateEquiv) (σ : Equiv.Perm Labels)
    (hact : ∀ i, projectiveAction g (Projectivization.mk ℂ (p i) (hp i)) =
      Projectivization.mk ℂ (p (σ i)) (hp (σ i)))
    (a b c d e : Labels) :
    MvPolynomial.eval (fun ij => p ij.1 ij.2) (obsPoly a b c d e σ) = 0 := by
  have hex : ∀ i, ∃ c : ℂˣ, g (p i) = (c : ℂ) • p (σ i) := by
    intro i
    have hi := hact i
    unfold projectiveAction at hi
    rw [Projectivization.map_mk] at hi
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ (g (p i)) (p (σ i)) _ _).mp hi
    exact ⟨c, hc.symm⟩
  choose l hl using hex
  have hrel : ∀ x y z : Labels,
      Matrix.det (LinearMap.toMatrix' g.toLinearMap) * detVal p x y z =
        (l x : ℂ) * (l y : ℂ) * (l z : ℂ) * detVal p (σ x) (σ y) (σ z) := by
    intro x y z
    rw [← detVal_comp_linearEquiv p g x y z]
    have hfun : (fun i => g (p i)) = fun i => (l i : ℂ) • p (σ i) := funext hl
    rw [hfun, detVal_scale]
  have hdet_ne : Matrix.det (LinearMap.toMatrix' g.toLinearMap) ≠ 0 := by
    have h1 : LinearMap.toMatrix' g.toLinearMap * LinearMap.toMatrix' g.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have : g.toLinearMap.comp g.symm.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [this, LinearMap.toMatrix'_id]
    intro h0
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hmul_ne : (Matrix.det (LinearMap.toMatrix' g.toLinearMap)) ^ 2 *
      ((l a : ℂ) ^ 2 * (l b : ℂ) * (l c : ℂ) * (l d : ℂ) * (l e : ℂ)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 hdet_ne) ?_
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (l a).ne_zero)
      (l b).ne_zero) (l c).ne_zero) (l d).ne_zero) (l e).ne_zero
  rw [eval_obsPoly]
  apply mul_left_cancel₀ hmul_ne
  rw [mul_zero]
  have h1 := hrel a b c
  have h2 := hrel a d e
  have h3 := hrel a b d
  have h4 := hrel a c e
  have hL :
      (Matrix.det (LinearMap.toMatrix' g.toLinearMap) * detVal p a b c) *
      (Matrix.det (LinearMap.toMatrix' g.toLinearMap) * detVal p a d e) *
      ((l a : ℂ) * (l b : ℂ) * (l d : ℂ) * detVal p (σ a) (σ b) (σ d)) *
      ((l a : ℂ) * (l c : ℂ) * (l e : ℂ) * detVal p (σ a) (σ c) (σ e)) =
      ((l a : ℂ) * (l b : ℂ) * (l c : ℂ) * detVal p (σ a) (σ b) (σ c)) *
      ((l a : ℂ) * (l d : ℂ) * (l e : ℂ) * detVal p (σ a) (σ d) (σ e)) *
      (Matrix.det (LinearMap.toMatrix' g.toLinearMap) * detVal p a b d) *
      (Matrix.det (LinearMap.toMatrix' g.toLinearMap) * detVal p a c e) := by
    rw [h1, h2, h3, h4]
  linear_combination hL

/-! ### 3. Moment-curve specialization and dihedral reduction -/

private def tInt : Labels → ℤ := ![0, 1, 3, 10, 35, 120, 400]

private def p0 : Lifts := fun i => ![1, (tInt i : ℂ), ((tInt i : ℂ) ^ 2)]

private lemma tInt_strictMono : StrictMono tInt := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [tInt]

private lemma detVal_p0 (a b c : Labels) :
    detVal p0 a b c =
      ((tInt b - tInt a : ℤ) : ℂ) * ((tInt c - tInt a : ℤ) : ℂ) * ((tInt c - tInt b : ℤ) : ℂ) := by
  unfold detVal p0
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

private lemma detVal_p0_ne_zero {a b c : Labels} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    detVal p0 a b c ≠ 0 := by
  rw [detVal_p0]
  have h1 : tInt b - tInt a ≠ 0 := sub_ne_zero.mpr (tInt_strictMono.injective.ne hab.symm)
  have h2 : tInt c - tInt a ≠ 0 := sub_ne_zero.mpr (tInt_strictMono.injective.ne hac.symm)
  have h3 : tInt c - tInt b ≠ 0 := sub_ne_zero.mpr (tInt_strictMono.injective.ne hbc.symm)
  exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr h1) (Int.cast_ne_zero.mpr h2))
    (Int.cast_ne_zero.mpr h3)

/-- Integer cross-ratio equality for a 4-tuple `(b, c, d, e)` under `σ`. -/
private def crEq (b c d e : Labels) (σ : Equiv.Perm Labels) : Prop :=
  (tInt c - tInt b) * (tInt e - tInt d) * (tInt (σ d) - tInt (σ b)) * (tInt (σ e) - tInt (σ c)) =
  (tInt d - tInt b) * (tInt e - tInt c) * (tInt (σ c) - tInt (σ b)) * (tInt (σ e) - tInt (σ d))

private lemma crEq_of_eval_obsPoly_zero {a b c d e : Labels} {σ : Equiv.Perm Labels}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (h0 : MvPolynomial.eval (fun ij => p0 ij.1 ij.2) (obsPoly a b c d e σ) = 0) :
    crEq b c d e σ := by
  rw [eval_obsPoly] at h0
  simp only [detVal_p0] at h0
  have hne : ∀ x y : Labels, x ≠ y → ((tInt y - tInt x : ℤ) : ℂ) ≠ 0 := fun x y hxy =>
    Int.cast_ne_zero.mpr (sub_ne_zero.mpr (tInt_strictMono.injective.ne hxy.symm))
  have hfac :
      ((tInt b - tInt a : ℤ) : ℂ) * ((tInt c - tInt a : ℤ) : ℂ) *
      ((tInt d - tInt a : ℤ) : ℂ) * ((tInt e - tInt a : ℤ) : ℂ) *
      ((tInt (σ b) - tInt (σ a) : ℤ) : ℂ) * ((tInt (σ c) - tInt (σ a) : ℤ) : ℂ) *
      ((tInt (σ d) - tInt (σ a) : ℤ) : ℂ) * ((tInt (σ e) - tInt (σ a) : ℤ) : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (hne a b hab) (hne a c hac)) (hne a d had)) (hne a e hae))
      (hne (σ a) (σ b) (σ.injective.ne hab))) (hne (σ a) (σ c) (σ.injective.ne hac)))
      (hne (σ a) (σ d) (σ.injective.ne had))) (hne (σ a) (σ e) (σ.injective.ne hae))
  have hcast :
      (((tInt c - tInt b) * (tInt e - tInt d) * (tInt (σ d) - tInt (σ b)) *
          (tInt (σ e) - tInt (σ c)) : ℤ) : ℂ) =
      (((tInt d - tInt b) * (tInt e - tInt c) * (tInt (σ c) - tInt (σ b)) *
          (tInt (σ e) - tInt (σ d)) : ℤ) : ℂ) := by
    apply mul_left_cancel₀ hfac
    have hL :
        (((tInt c - tInt b) * (tInt e - tInt d) * (tInt (σ d) - tInt (σ b)) *
          (tInt (σ e) - tInt (σ c)) : ℤ) : ℂ) =
        ((tInt c - tInt b : ℤ) : ℂ) * ((tInt e - tInt d : ℤ) : ℂ) *
        ((tInt (σ d) - tInt (σ b) : ℤ) : ℂ) * ((tInt (σ e) - tInt (σ c) : ℤ) : ℂ) := by
      simp only [Int.cast_mul]
    have hR :
        (((tInt d - tInt b) * (tInt e - tInt c) * (tInt (σ c) - tInt (σ b)) *
          (tInt (σ e) - tInt (σ d)) : ℤ) : ℂ) =
        ((tInt d - tInt b : ℤ) : ℂ) * ((tInt e - tInt c : ℤ) : ℂ) *
        ((tInt (σ c) - tInt (σ b) : ℤ) : ℂ) * ((tInt (σ e) - tInt (σ d) : ℤ) : ℂ) := by
      simp only [Int.cast_mul]
    rw [hL, hR]
    linear_combination h0
  exact Int.cast_injective hcast

/-- `{b, e}` is separated by `{c, d}` in cyclic order on `Fin 7`. -/
private abbrev sep (b c d e : Labels) : Prop :=
  (tInt c - tInt b) * (tInt e - tInt d) * ((tInt d - tInt b) * (tInt e - tInt c)) < 0

private lemma sep_iff_of_crEq {b c d e : Labels} {σ : Equiv.Perm Labels}
    (hbd : b ≠ d) (hce : c ≠ e) (hcr : crEq b c d e σ) :
    sep b c d e ↔ sep (σ b) (σ c) (σ d) (σ e) := by
  unfold sep crEq at *
  set A : ℤ := (tInt c - tInt b) * (tInt e - tInt d)
  set B : ℤ := (tInt d - tInt b) * (tInt e - tInt c)
  set A' : ℤ := (tInt (σ c) - tInt (σ b)) * (tInt (σ e) - tInt (σ d))
  set B' : ℤ := (tInt (σ d) - tInt (σ b)) * (tInt (σ e) - tInt (σ c))
  have hB : B ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (tInt_strictMono.injective.ne hbd.symm))
    (sub_ne_zero.mpr (tInt_strictMono.injective.ne hce.symm))
  have hB' : B' ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (tInt_strictMono.injective.ne (σ.injective.ne hbd).symm))
    (sub_ne_zero.mpr (tInt_strictMono.injective.ne (σ.injective.ne hce).symm))
  have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hB
  have hB'2 : 0 < B' ^ 2 := sq_pos_of_ne_zero hB'
  have hmul : A * B * B' ^ 2 = A' * B' * B ^ 2 := by
    have hcr' : A * B' = B * A' := by linear_combination hcr
    linear_combination (B * B') * hcr'
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have h1 : A * B * B' ^ 2 < 0 := mul_neg_of_neg_of_pos h hB'2
    have h2 : 0 ≤ A' * B' * B ^ 2 := mul_nonneg h' (le_of_lt hB2)
    omega
  · intro h'
    by_contra h
    push Not at h
    have h1 : 0 ≤ A * B * B' ^ 2 := mul_nonneg h (le_of_lt hB'2)
    have h2 : A' * B' * B ^ 2 < 0 := mul_neg_of_neg_of_pos h' hB2
    omega

/-- Cyclic adjacency on `Fin 7`: `b` and `e` are adjacent in the 7-cycle `0-1-2-3-4-5-6-0`. -/
private abbrev cycAdj (b e : Labels) : Prop :=
  e = b + 1 ∨ b = e + 1

private abbrev ordSep (b c d e : Labels) : Prop :=
  (((b < c ∧ c < e) ∨ (e < c ∧ c < b)) ∧ ((d < b ∧ d < e) ∨ (b < d ∧ e < d))) ∨
  (((b < d ∧ d < e) ∨ (e < d ∧ d < b)) ∧ ((c < b ∧ c < e) ∨ (b < c ∧ e < c)))

private lemma sep_iff_ordSep (b c d e : Labels) : sep b c d e ↔ ordSep b c d e := by
  unfold sep ordSep
  have hprod :
      (tInt c - tInt b) * (tInt e - tInt d) * ((tInt d - tInt b) * (tInt e - tInt c)) =
      ((tInt c - tInt b) * (tInt e - tInt c)) * ((tInt d - tInt b) * (tInt e - tInt d)) := by
    ring
  rw [hprod]
  have hpos : ∀ x : Labels,
      0 < (tInt x - tInt b) * (tInt e - tInt x) ↔ (b < x ∧ x < e) ∨ (e < x ∧ x < b) := by
    intro x
    constructor
    · intro h
      rcases mul_pos_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨tInt_strictMono.lt_iff_lt.mp (by omega), tInt_strictMono.lt_iff_lt.mp (by omega)⟩
      · right
        exact ⟨tInt_strictMono.lt_iff_lt.mp (by omega), tInt_strictMono.lt_iff_lt.mp (by omega)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact mul_pos (sub_pos.mpr (tInt_strictMono h1)) (sub_pos.mpr (tInt_strictMono h2))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (tInt_strictMono h2)) (sub_neg.mpr (tInt_strictMono h1))
  have hneg : ∀ x : Labels,
      (tInt x - tInt b) * (tInt e - tInt x) < 0 ↔ (x < b ∧ x < e) ∨ (b < x ∧ e < x) := by
    intro x
    constructor
    · intro h
      rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        exact ⟨tInt_strictMono.lt_iff_lt.mp (by omega), tInt_strictMono.lt_iff_lt.mp (by omega)⟩
      · left
        exact ⟨tInt_strictMono.lt_iff_lt.mp (by omega), tInt_strictMono.lt_iff_lt.mp (by omega)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact mul_neg_of_neg_of_pos (sub_neg.mpr (tInt_strictMono h1)) (sub_pos.mpr (tInt_strictMono h2))
      · exact mul_neg_of_pos_of_neg (sub_pos.mpr (tInt_strictMono h1)) (sub_neg.mpr (tInt_strictMono h2))
  rw [mul_neg_iff, hpos c, hneg d, hneg c, hpos d]
  tauto

private lemma cycAdj_iff_no_sep (b e : Labels) (hbe : b ≠ e) :
    cycAdj b e ↔ ∀ c d : Labels, ¬ sep b c d e := by
  simp_rw [sep_iff_ordSep]
  have hdec : ∀ b e : Labels, b ≠ e → (cycAdj b e ↔ ∀ c d : Labels, ¬ ordSep b c d e) := by
    decide
  exact hdec b e hbe

private lemma exists_fifth (b c d e : Labels) :
    ∃ a : Labels, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e := by
  have hcard : ({b, c, d, e} : Finset Labels).card ≤ 4 := by
    calc ({b, c, d, e} : Finset Labels).card
        ≤ ({c, d, e} : Finset Labels).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({d, e} : Finset Labels).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({e} : Finset Labels).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  have hlt : ({b, c, d, e} : Finset Labels).card < (Finset.univ : Finset Labels).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact ⟨a, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2⟩

/-- Any permutation of `Fin 7` preserving cyclic adjacency is dihedral: `σ i = σ 0 + i` or `σ i = σ 0 - i`. -/
private lemma dihedral_of_cycAdj {σ : Equiv.Perm Labels}
    (hadj : ∀ b e : Labels, cycAdj b e → cycAdj (σ b) (σ e)) :
    (∀ i : Labels, σ i = σ 0 + i) ∨ (∀ i : Labels, σ i = σ 0 - i) := by
  have h01 : cycAdj (σ 0) (σ 1) := hadj 0 1 (by left; rfl)
  rcases h01 with hplus | hminus
  · left
    have hstrong : ∀ k : ℕ, k < 7 → σ (Fin.ofNat 7 k) = σ 0 + Fin.ofNat 7 k := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        match k with
        | 0 => simp
        | 1 => exact hplus
        | m + 2 =>
          have hm0 := ih m (by omega) (by omega)
          have hm1 := ih (m + 1) (by omega) (by omega)
          have hpre : cycAdj (Fin.ofNat 7 (m + 1)) (Fin.ofNat 7 (m + 2)) := by
            left; ext; simp [Fin.val_add]
          rcases hadj _ _ hpre with hp | hm
          · rw [hm1] at hp
            rw [hp, add_assoc]
            congr 1; ext; simp [Fin.val_add]
          · exfalso
            rw [hm1] at hm
            have h1 : σ (Fin.ofNat 7 (m + 2)) = σ 0 + Fin.ofNat 7 (m + 1) - 1 :=
              eq_sub_of_add_eq hm.symm
            have h2 : σ (Fin.ofNat 7 (m + 2)) = σ (Fin.ofNat 7 m) := by
              rw [h1, hm0, add_sub_assoc]
              congr 1
              symm
              apply eq_sub_of_add_eq
              ext; simp [Fin.val_add]
            have hv := congrArg Fin.val (σ.injective h2)
            simp at hv
            omega
    intro i
    have hi := hstrong i.val i.isLt
    have hof : Fin.ofNat 7 i.val = i := by ext; simp
    rwa [hof] at hi
  · right
    have h1eq : σ 1 = σ 0 - 1 := eq_sub_of_add_eq hminus.symm
    have hstrong : ∀ k : ℕ, k < 7 → σ (Fin.ofNat 7 k) = σ 0 - Fin.ofNat 7 k := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        match k with
        | 0 => simp
        | 1 => exact h1eq
        | m + 2 =>
          have hm0 := ih m (by omega) (by omega)
          have hm1 := ih (m + 1) (by omega) (by omega)
          have hpre : cycAdj (Fin.ofNat 7 (m + 1)) (Fin.ofNat 7 (m + 2)) := by
            left; ext; simp [Fin.val_add]
          rcases hadj _ _ hpre with hp | hm
          · exfalso
            rw [hm1] at hp
            have h2 : σ (Fin.ofNat 7 (m + 2)) = σ (Fin.ofNat 7 m) := by
              rw [hp, hm0]
              have hstep : (Fin.ofNat 7 (m + 1) : Labels) = Fin.ofNat 7 m + 1 := by
                ext; simp [Fin.val_add]
              rw [hstep]
              abel
            have hv := congrArg Fin.val (σ.injective h2)
            simp at hv
            omega
          · rw [hm1] at hm
            have h1 : σ (Fin.ofNat 7 (m + 2)) = σ 0 - Fin.ofNat 7 (m + 1) - 1 :=
              eq_sub_of_add_eq hm.symm
            rw [h1, sub_sub]
            congr 1; ext; simp [Fin.val_add]
    intro i
    have hi := hstrong i.val i.isLt
    have hof : Fin.ofNat 7 i.val = i := by ext; simp
    rwa [hof] at hi

private lemma dihedral_cr_check :
    (∀ s : Labels, s ≠ 0 →
      (tInt 1 - tInt 0) * (tInt 3 - tInt 2) * (tInt (s + 2) - tInt s) * (tInt (s + 3) - tInt (s + 1)) ≠
      (tInt 2 - tInt 0) * (tInt 3 - tInt 1) * (tInt (s + 1) - tInt s) * (tInt (s + 3) - tInt (s + 2))) ∧
    (∀ s : Labels,
      ((tInt 1 - tInt 0) * (tInt 3 - tInt 2) * (tInt (s - 2) - tInt s) * (tInt (s - 3) - tInt (s - 1)) ≠
       (tInt 2 - tInt 0) * (tInt 3 - tInt 1) * (tInt (s - 1) - tInt s) * (tInt (s - 3) - tInt (s - 2))) ∨
      ((tInt 1 - tInt 0) * (tInt 4 - tInt 2) * (tInt (s - 2) - tInt s) * (tInt (s - 4) - tInt (s - 1)) ≠
       (tInt 2 - tInt 0) * (tInt 4 - tInt 1) * (tInt (s - 1) - tInt s) * (tInt (s - 4) - tInt (s - 2)))) := by
  decide

private lemma exists_obs_ne_zero (σ : Equiv.Perm Labels) (hσ : σ ≠ 1) :
    ∃ (a b c d e : Labels), MvPolynomial.eval (fun ij => p0 ij.1 ij.2) (obsPoly a b c d e σ) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hcr : ∀ b c d e : Labels, crEq b c d e σ := by
    intro b c d e
    obtain ⟨a, hab, hac, had, hae⟩ := exists_fifth b c d e
    exact crEq_of_eval_obsPoly_zero hab hac had hae (hall a b c d e)
  have hadj : ∀ b e : Labels, cycAdj b e → cycAdj (σ b) (σ e) := by
    intro b e hbe
    have hne : b ≠ e := by
      rcases hbe with rfl | rfl <;> (intro h; have := congrArg Fin.val h; simp [Fin.val_add] at this; omega)
    rw [cycAdj_iff_no_sep _ _ (σ.injective.ne hne)]
    intro c' d' hsep'
    let c := σ.symm c'
    let d := σ.symm d'
    have hc' : σ c = c' := σ.apply_symm_apply c'
    have hd' : σ d = d' := σ.apply_symm_apply d'
    rw [← hc', ← hd'] at hsep'
    have hbd : b ≠ d := by
      intro h; subst h
      unfold sep at hsep'
      simp at hsep'
    have hce : c ≠ e := by
      intro h; subst h
      unfold sep at hsep'
      simp at hsep'
    have hsep := (sep_iff_of_crEq hbd hce (hcr b c d e)).mpr hsep'
    exact (cycAdj_iff_no_sep b e hne).mp hbe c d hsep
  rcases dihedral_of_cycAdj hadj with hpos | hneg
  · have hs0 : σ 0 ≠ 0 := by
      intro h0
      apply hσ
      ext i
      rw [hpos i, h0, zero_add]
      rfl
    have h1 := hcr 0 1 2 3
    unfold crEq at h1
    rw [hpos 0, hpos 1, hpos 2, hpos 3, add_zero] at h1
    exact dihedral_cr_check.1 (σ 0) hs0 h1
  · have h1 := hcr 0 1 2 3
    have h2 := hcr 0 1 2 4
    unfold crEq at h1 h2
    rw [hneg 0, hneg 1, hneg 2, hneg 3, sub_zero] at h1
    rw [hneg 0, hneg 1, hneg 2, hneg 4, sub_zero] at h2
    rcases dihedral_cr_check.2 (σ 0) with hc1 | hc2
    · exact hc1 h1
    · exact hc2 h2

/-! ### 4. Projective frame rigidity: fixing 4 general points forces identity -/

private lemma frame_rigidity (p : Lifts) (hp : ∀ i, p i ≠ 0)
    (hdet : ∀ a b c : Labels, a < b → b < c → detVal p a b c ≠ 0)
    (g : CoordinateEquiv)
    (hfix : ∀ i : Labels, projectiveAction g (Projectivization.mk ℂ (p i) (hp i)) =
      Projectivization.mk ℂ (p i) (hp i)) :
    ∀ x : ProjectivePlane, projectiveAction g x = x := by
  have hex : ∀ i : Labels, ∃ c : ℂˣ, g (p i) = (c : ℂ) • p i := by
    intro i
    have hi := hfix i
    unfold projectiveAction at hi
    rw [Projectivization.map_mk] at hi
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ (g (p i)) (p i) _ _).mp hi
    exact ⟨c, hc.symm⟩
  choose l hl using hex
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![p 0, p 1, p 2]
  have hBdet : B.det ≠ 0 := hdet 0 1 2 (by decide) (by decide)
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
  -- Every vector `v : Fin 3 → ℂ` is a linear combination `c 0 • p 0 + c 1 • p 1 + c 2 • p 2`
  have hspan : ∀ v : Coord → ℂ, ∃ c : Fin 3 → ℂ, v = c 0 • p 0 + c 1 • p 1 + c 2 • p 2 := by
    intro v
    let c : Fin 3 → ℂ := Bᵀ⁻¹.mulVec v
    refine ⟨c, ?_⟩
    have hmul : Bᵀ.mulVec c = v := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec]
      have hTunit : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
      rw [Matrix.mul_nonsing_inv Bᵀ hTunit, Matrix.one_mulVec]
    ext j
    have hj := congrFun hmul j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hj
    simpa [B, Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj.symm
  have hind : ∀ c : Fin 3 → ℂ, c 0 • p 0 + c 1 • p 1 + c 2 • p 2 = 0 →
      c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    intro c hc
    have hmul : Bᵀ.mulVec c = 0 := by
      ext j
      have hj := congrFun hc j
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simpa [B, Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    have hc0 : c = 0 := by
      have hTunit : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
      have := congrArg (Matrix.mulVec Bᵀ⁻¹) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Bᵀ hTunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    exact ⟨congrFun hc0 0, congrFun hc0 1, congrFun hc0 2⟩
  obtain ⟨c, hc3⟩ := hspan (p 3)
  have hc0_ne : c 0 ≠ 0 := by
    intro h0
    apply hdet 1 2 3 (by decide) (by decide)
    unfold detVal
    rw [hc3, h0, zero_smul, zero_add, Matrix.det_fin_three]
    simp [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc1_ne : c 1 ≠ 0 := by
    intro h1
    apply hdet 0 2 3 (by decide) (by decide)
    unfold detVal
    rw [hc3, h1, zero_smul, add_zero, Matrix.det_fin_three]
    simp [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc2_ne : c 2 ≠ 0 := by
    intro h2
    apply hdet 0 1 3 (by decide) (by decide)
    unfold detVal
    rw [hc3, h2, zero_smul, add_zero, Matrix.det_fin_three]
    simp [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hg3 : ((l 3 : ℂ) * c 0 - (l 0 : ℂ) * c 0) • p 0 +
      ((l 3 : ℂ) * c 1 - (l 1 : ℂ) * c 1) • p 1 +
      ((l 3 : ℂ) * c 2 - (l 2 : ℂ) * c 2) • p 2 = 0 := by
    have hL : g (p 3) = (l 3 : ℂ) • (c 0 • p 0 + c 1 • p 1 + c 2 • p 2) := by
      rw [hl 3, ← hc3]
    have hR : g (p 3) = c 0 • ((l 0 : ℂ) • p 0) + c 1 • ((l 1 : ℂ) • p 1) + c 2 • ((l 2 : ℂ) • p 2) := by
      rw [hc3, map_add, map_add, map_smul, map_smul, map_smul, hl 0, hl 1, hl 2]
    have heq : (l 3 : ℂ) • (c 0 • p 0 + c 1 • p 1 + c 2 • p 2) =
        c 0 • ((l 0 : ℂ) • p 0) + c 1 • ((l 1 : ℂ) • p 1) + c 2 • ((l 2 : ℂ) • p 2) :=
      hL.symm.trans hR
    ext j
    have hj := congrFun heq j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    linear_combination hj
  have hcoef := hind ![((l 3 : ℂ) * c 0 - (l 0 : ℂ) * c 0),
      ((l 3 : ℂ) * c 1 - (l 1 : ℂ) * c 1),
      ((l 3 : ℂ) * c 2 - (l 2 : ℂ) * c 2)] hg3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hcoef
  have hl03 : (l 0 : ℂ) = (l 3 : ℂ) := by
    have h : ((l 3 : ℂ) - (l 0 : ℂ)) * c 0 = 0 := by linear_combination hcoef.1
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hc0_ne)).symm
  have hl13 : (l 1 : ℂ) = (l 3 : ℂ) := by
    have h : ((l 3 : ℂ) - (l 1 : ℂ)) * c 1 = 0 := by linear_combination hcoef.2.1
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hc1_ne)).symm
  have hl23 : (l 2 : ℂ) = (l 3 : ℂ) := by
    have h : ((l 3 : ℂ) - (l 2 : ℂ)) * c 2 = 0 := by linear_combination hcoef.2.2
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hc2_ne)).symm
  have hg_scalar : ∀ v : Coord → ℂ, g v = (l 3 : ℂ) • v := by
    intro v
    obtain ⟨d, rfl⟩ := hspan v
    rw [map_add, map_add, map_smul, map_smul, map_smul, hl 0, hl 1, hl 2, hl03, hl13, hl23]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  intro x
  induction x using Projectivization.ind with
  | h v hv =>
    unfold projectiveAction
    rw [Projectivization.map_mk]
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨l 3, (hg_scalar v).symm⟩

/-! ### 5. Assembling the global obstruction polynomial `P` -/

private noncomputable def chosenObs (σ : Equiv.Perm Labels) : CoordinatePolynomial :=
  if h : σ = 1 then 1
  else
    let hex := exists_obs_ne_zero σ h
    let a := hex.choose
    let b := hex.choose_spec.choose
    let c := hex.choose_spec.choose_spec.choose
    let d := hex.choose_spec.choose_spec.choose_spec.choose
    let e := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
    obsPoly a b c d e σ

private lemma eval_chosenObs_p0_ne_zero (σ : Equiv.Perm Labels) :
    MvPolynomial.eval (fun ij => p0 ij.1 ij.2) (chosenObs σ) ≠ 0 := by
  unfold chosenObs
  split_ifs with h
  · simp
  · exact (exists_obs_ne_zero σ h).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

private lemma eval_chosenObs_eq_zero_of_perm (p : Lifts) (hp : ∀ i, p i ≠ 0)
    (g : CoordinateEquiv) (σ : Equiv.Perm Labels) (hσ : σ ≠ 1)
    (hact : ∀ i, projectiveAction g (Projectivization.mk ℂ (p i) (hp i)) =
      Projectivization.mk ℂ (p (σ i)) (hp (σ i))) :
    MvPolynomial.eval (fun ij => p ij.1 ij.2) (chosenObs σ) = 0 := by
  unfold chosenObs
  rw [dif_neg hσ]
  exact eval_obsPoly_eq_zero_of_perm p hp g σ hact _ _ _ _ _

private noncomputable def bigPoly : CoordinatePolynomial :=
  (∏ t ∈ (Finset.univ : Finset (Labels × Labels × Labels)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
    detPoly t.1 t.2.1 t.2.2) *
  (∏ σ : Equiv.Perm Labels, chosenObs σ)

private lemma eval_bigPoly_p0_ne_zero :
    MvPolynomial.eval (fun ij => p0 ij.1 ij.2) bigPoly ≠ 0 := by
  unfold bigPoly
  rw [map_mul, map_prod, map_prod]
  refine mul_ne_zero ?_ ?_
  · rw [Finset.prod_ne_zero_iff]
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [eval_detPoly]
    exact detVal_p0_ne_zero (ne_of_lt ht.1) (ne_of_lt (lt_trans ht.1 ht.2)) (ne_of_lt ht.2)
  · rw [Finset.prod_ne_zero_iff]
    intro σ _
    exact eval_chosenObs_p0_ne_zero σ

private theorem solution_aux : type_of% @OMA.S_mo_282050.main := by
  refine ⟨bigPoly, ?_, ⟨p0, eval_bigPoly_p0_ne_zero⟩, ?_⟩
  · intro h0
    apply eval_bigPoly_p0_ne_zero
    rw [h0, map_zero]
  · intro p hpP
    unfold bigPoly at hpP
    rw [map_mul, map_prod, map_prod] at hpP
    have hdet_prod : ∏ t ∈ (Finset.univ : Finset (Labels × Labels × Labels)).filter
        (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
        MvPolynomial.eval (fun ij => p ij.1 ij.2) (detPoly t.1 t.2.1 t.2.2) ≠ 0 :=
      left_ne_zero_of_mul hpP
    have hobs_prod : ∏ σ : Equiv.Perm Labels,
        MvPolynomial.eval (fun ij => p ij.1 ij.2) (chosenObs σ) ≠ 0 :=
      right_ne_zero_of_mul hpP
    have hdet : ∀ a b c : Labels, a < b → b < c → detVal p a b c ≠ 0 := by
      intro a b c hab hbc
      have hmem : (a, b, c) ∈ (Finset.univ : Finset (Labels × Labels × Labels)).filter
          (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2) := by
        simp [hab, hbc]
      rw [← eval_detPoly]
      exact Finset.prod_ne_zero_iff.mp hdet_prod (a, b, c) hmem
    have hp_ne : ∀ i : Labels, p i ≠ 0 := by
      intro i hi
      have hdet0 : ∀ a b c : Labels, (a = i ∨ b = i ∨ c = i) → detVal p a b c = 0 := by
        intro a b c hor
        unfold detVal
        rw [Matrix.det_fin_three]
        rcases hor with rfl | rfl | rfl <;> simp [hi, Matrix.of_apply]
      fin_cases i
      · exact hdet 0 1 2 (by decide) (by decide) (hdet0 0 1 2 (Or.inl rfl))
      · exact hdet 0 1 2 (by decide) (by decide) (hdet0 0 1 2 (Or.inr (Or.inl rfl)))
      · exact hdet 0 1 2 (by decide) (by decide) (hdet0 0 1 2 (Or.inr (Or.inr rfl)))
      · exact hdet 0 1 3 (by decide) (by decide) (hdet0 0 1 3 (Or.inr (Or.inr rfl)))
      · exact hdet 0 1 4 (by decide) (by decide) (hdet0 0 1 4 (Or.inr (Or.inr rfl)))
      · exact hdet 0 1 5 (by decide) (by decide) (hdet0 0 1 5 (Or.inr (Or.inr rfl)))
      · exact hdet 0 1 6 (by decide) (by decide) (hdet0 0 1 6 (Or.inr (Or.inr rfl)))
    refine ⟨hp_ne, ?_⟩
    intro g ⟨σ, hσ_act⟩
    have hσ1 : σ = 1 := by
      by_contra hne
      have h0 := eval_chosenObs_eq_zero_of_perm p hp_ne g σ hne hσ_act
      exact Finset.prod_ne_zero_iff.mp hobs_prod σ (Finset.mem_univ σ) h0
    subst hσ1
    exact frame_rigidity p hp_ne hdet g (fun i => by simpa using hσ_act i)

end OMA.S_mo_282050_Proof

theorem OMA.solution : type_of% @OMA.S_mo_282050.main :=
  OMA.S_mo_282050_Proof.solution_aux
