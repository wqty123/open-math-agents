import OMAStatements.S_mo_238755

-- Adapted from the Apache-2.0 open batch PR #188153 by xor2k.

open OMA.S_mo_238755
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology Matrix BigOperators

namespace Mo238755Counterexample

abbrev V := E 3

lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

@[local simp] lemma fin_zero_ne_one : (0 : Fin 3) ≠ 1 := by decide
@[local simp] lemma fin_zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
@[local simp] lemma fin_one_ne_zero : (1 : Fin 3) ≠ 0 := by decide
@[local simp] lemma fin_one_ne_two : (1 : Fin 3) ≠ 2 := by decide
@[local simp] lemma fin_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
@[local simp] lemma fin_two_ne_one : (2 : Fin 3) ≠ 1 := by decide

noncomputable def coord (i : Fin 3) : V →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

lemma coord_apply (i : Fin 3) (x : V) : coord i x = x i := rfl

lemma coord_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun x : V => coord i x) :=
  (coord i).contDiff

lemma coord_single (j i : Fin 3) (r : ℝ) :
    coord j (EuclideanSpace.single i r) = if j = i then r else 0 := by
  exact PiLp.single_apply 2 ℝ i r j

lemma dcoord (i j : Fin 3) (x : V) :
    partialDeriv i (fun y : V => coord j y) x = if j = i then 1 else 0 := by
  rw [partialDeriv, (coord j).hasFDerivAt.fderiv, coord_single]

lemma dconst (i : Fin 3) (r : ℝ) (x : V) :
    partialDeriv i (fun _ : V => r) x = 0 := by simp [partialDeriv]

lemma dadd {u v : V → ℝ} {x : V} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    partialDeriv i (fun y => u y + v y) x = partialDeriv i u x + partialDeriv i v x := by
  change partialDeriv i (u + v) x = _
  rw [partialDeriv, (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv]
  rfl

lemma dsub {u v : V → ℝ} {x : V} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    partialDeriv i (fun y => u y - v y) x = partialDeriv i u x - partialDeriv i v x := by
  change partialDeriv i (u - v) x = _
  rw [partialDeriv, (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv]
  rfl

lemma dneg {u : V → ℝ} {x : V} (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    partialDeriv i (fun y => -u y) x = -partialDeriv i u x := by
  change partialDeriv i (-u) x = _
  rw [partialDeriv, hu.hasFDerivAt.neg.fderiv]
  rfl

lemma dmul {u v : V → ℝ} {x : V} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    partialDeriv i (fun y => u y * v y) x =
      u x * partialDeriv i v x + v x * partialDeriv i u x := by
  change partialDeriv i (u * v) x = _
  rw [partialDeriv, (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  rfl

lemma deriv_smooth {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (deriv u) := by
  have h := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hu.fderiv_right (m := ∞) (by decide))
  change ContDiff ℝ ∞ (fun x => fderiv ℝ u x (1 : ℝ)) at h
  simpa only [fderiv_apply_one_eq_deriv] using h

lemma dcomp {u : ℝ → ℝ} (hu : Differentiable ℝ u) (i j : Fin 3) (x : V) :
    partialDeriv i (fun y => u (coord j y)) x =
      if j = i then deriv u (coord j x) else 0 := by
  change partialDeriv i (u ∘ coord j) x = _
  rw [partialDeriv, ((hu (coord j x)).hasDerivAt.comp_hasFDerivAt x
    (coord j).hasFDerivAt).fderiv]
  by_cases h : j = i <;> simp [coord_single, h]

noncomputable def base (t : ℝ) : ℝ := -expNegInvGlue (1 / 2 - t)

lemma base_smooth : ContDiff ℝ ∞ base := by
  exact (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).neg

lemma glue_pos_deriv (t : ℝ) (ht : 0 < t) :
    HasDerivAt expNegInvGlue (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹))
      (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    convert (((hasDerivAt_id t).inv ht.ne').neg.exp) using 1 <;> simp [div_eq_mul_inv]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with y hy
  exact if_neg (not_le.mpr (Set.mem_Ioi.mp hy))

lemma base_deriv_pos {t : ℝ} (ht : t < 1 / 2) : 0 < deriv base t := by
  have hlin : HasDerivAt ((fun _ : ℝ => (1 / 2 : ℝ)) - id) (-1) t := by
    simpa only [zero_sub] using (hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)
  have h := ((glue_pos_deriv (1 / 2 - t) (sub_pos.mpr ht)).comp t hlin).neg
  have hh : HasDerivAt base (Real.exp (-(1 / 2 - t)⁻¹) * ((1 / 2 - t) ^ 2)⁻¹) t := by
    have h' : HasDerivAt base _ t := h
    simpa only [mul_neg, mul_one, neg_neg] using h'
  rw [hh.deriv]
  positivity

lemma base_monotone : Monotone base := by
  intro s t hst
  unfold base
  apply neg_le_neg
  by_cases ht : 1 / 2 - t ≤ 0
  · rw [expNegInvGlue.zero_iff_nonpos.mpr ht]
    exact expNegInvGlue.nonneg _
  · have hs : 0 < 1 / 2 - s := by linarith
    simp only [expNegInvGlue, if_neg ht, if_neg (not_le.mpr hs), Real.exp_le_exp,
      neg_le_neg_iff]
    exact inv_anti₀ (lt_of_not_ge ht) (by linarith)

lemma base_deriv_zero {t : ℝ} (ht : 1 / 2 < t) : deriv base t = 0 := by
  have he : base =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    have hy' := Set.mem_Ioi.mp hy
    exact neg_eq_zero.mpr (expNegInvGlue.zero_iff_nonpos.mpr (by linarith : 1 / 2 - y ≤ 0))
  rw [he.deriv_eq, deriv_const]

lemma choose_profile :
    ∃ (φ : ℝ → ℝ) (m : ℝ), ContDiff ℝ ∞ φ ∧ 0 < m ∧
      (∀ t, 0 ≤ deriv φ t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 0, m ≤ deriv φ t) ∧
      (∀ t, 1 / 2 < t → deriv φ t = 0) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, |deriv (deriv φ) t / 2| < 1) := by
  have hb := deriv_smooth base_smooth
  have hbb := deriv_smooth hb
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hbb.continuous.continuousOn
  let K := |C| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let φ : ℝ → ℝ := fun t => base t / K
  have hs : ContDiff ℝ ∞ φ := by
    simpa [φ, div_eq_mul_inv] using base_smooth.mul (contDiff_const (c := K⁻¹))
  have hd (t : ℝ) : deriv φ t = deriv base t / K := by
    exact (((base_smooth.differentiable (by decide) t).hasDerivAt).div_const K).deriv
  have hdd (t : ℝ) : deriv (deriv φ) t = deriv (deriv base) t / K := by
    rw [show deriv φ = fun s => deriv base s / K from funext hd]
    exact (((hb.differentiable (by decide) t).hasDerivAt).div_const K).deriv
  obtain ⟨q, hq, hmin⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_isMinOn
    ⟨0, by norm_num⟩ (deriv_smooth hs).continuous.continuousOn
  refine ⟨φ, deriv φ q, hs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact div_pos (base_deriv_pos (by have := hq.2; linarith)) hK
  · intro t
    rw [hd]
    exact div_nonneg (base_monotone.deriv_nonneg) hK.le
  · intro t ht
    exact hmin ht
  · intro t ht
    rw [hd, base_deriv_zero ht, zero_div]
  · intro t ht
    rw [hdd, div_div, abs_div, abs_of_pos (by positivity : 0 < K * 2), div_lt_iff₀ (by positivity)]
    have hc := hC t ht
    rw [Real.norm_eq_abs] at hc
    dsimp [K]
    linarith [le_abs_self C, abs_nonneg C]

noncomputable def A (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a else 0

noncomputable def G (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = j then (if i = 2 then 1 - a ^ 2 else 1)
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -a else 0

lemma G_comm (a : ℝ) (i j : Fin 3) : G a i j = G a j i := by
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;> rfl

lemma G_det (a : ℝ) : (G a).det = (1 - a ^ 2) ^ 2 := by
  rw [Matrix.det_fin_three]
  norm_num [G] <;> ring

lemma G_mul (a : ℝ) : G a * A a = (1 - a ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;>
    norm_num [G, A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring

lemma G_flux {a : ℝ} (ha : |a| < 1) (i j : Fin 3) :
    Real.sqrt (G a).det * (G a)⁻¹ i j = A a i j := by
  have h := abs_lt.mp ha
  have hp : 0 < 1 - a ^ 2 := by nlinarith [mul_pos (sub_pos.mpr h.2) (by linarith : 0 < 1 + a)]
  have he : (G a)⁻¹ = (1 - a ^ 2)⁻¹ • A a := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, G_mul, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  rw [G_det, Real.sqrt_sq hp.le, he, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hp.ne', one_mul]

lemma G_pos {a : ℝ} (ha : |a| < 1) : (G a).PosDef := by
  have h := abs_lt.mp ha
  have hp : 0 < 1 - a ^ 2 := by nlinarith [mul_pos (sub_pos.mpr h.2) (by linarith : 0 < 1 + a)]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simpa [Matrix.conjTranspose_apply] using G_comm a j i
  · intro v hv
    have he : star v ⬝ᵥ (G a *ᵥ v) =
        (v 0 - a * v 1) ^ 2 + (1 - a ^ 2) * (v 1 ^ 2 + v 2 ^ 2) := by
      norm_num [dotProduct, Matrix.mulVec, G, Fin.sum_univ_three] <;> ring
    rw [he]
    by_cases hz : 0 < v 1 ^ 2 + v 2 ^ 2
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hp hz)
    · have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      have h0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      simpa [h1, h2] using sq_pos_of_ne_zero h0

noncomputable def coeff (φ : ℝ → ℝ) (t : ℝ) : ℝ := deriv (deriv φ) t / 2

noncomputable def metric (φ : ℝ → ℝ) (i j : Fin 3) (x : V) : ℝ :=
  G (coeff φ (coord 2 x)) i j

lemma coeff_smooth {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (coeff φ) := by
  change ContDiff ℝ ∞ (fun t => deriv (deriv φ) t / 2)
  simpa only [div_eq_mul_inv] using
    (deriv_smooth (deriv_smooth hs)).mul (contDiff_const (c := (2 : ℝ)⁻¹))

lemma metric_smooth {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (i j : Fin 3) :
    ContDiff ℝ ∞ (metric φ i j) := by
  have hc : ContDiff ℝ ∞ (fun x : V => coeff φ (coord 2 x)) :=
    (coeff_smooth hs).comp (coord_smooth 2)
  change ContDiff ℝ ∞ (fun x => G (coeff φ (coord 2 x)) i j)
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;> norm_num [G] <;> fun_prop

lemma coord_mem (x : V) (hx : x ∈ closedBall (0 : V) 1) (i : Fin 3) :
    coord i x ∈ Icc (-1 : ℝ) 1 := by
  have h : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hc := (PiLp.norm_apply_le x i).trans h
  rw [Real.norm_eq_abs, abs_le] at hc
  exact hc

lemma metric_pos {φ : ℝ → ℝ}
    (hc : ∀ t ∈ Icc (-1 : ℝ) 1, |deriv (deriv φ) t / 2| < 1)
    (x : V) (hx : x ∈ closedBall (0 : V) 1) : (metricMatrix (metric φ) x).PosDef :=
  G_pos (hc _ (coord_mem x hx 2))

noncomputable def lift (u : V → ℝ) (x : V) : V :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => if i = 0 then coord 0 x else if i = 1 then coord 1 x else u x)

lemma lift_apply (u : V → ℝ) (x : V) (i : Fin 3) :
    lift u x i = if i = 0 then coord 0 x else if i = 1 then coord 1 x else u x :=
  rfl

lemma lift_smooth {u : V → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lift u) := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  rcases fin_three_cases i with rfl | rfl | rfl <;> norm_num <;> first | exact coord_smooth _ | exact hu

lemma lift_det {u : V → ℝ} (hu : ContDiff ℝ ∞ u) (x : V) :
    LinearMap.det ((fderiv ℝ (lift u) x : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      partialDeriv 2 u x := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L : V →L[ℝ] V := fderiv ℝ (lift u) x
  have he (i j : Fin 3) :
      LinearMap.toMatrix b b (L : V →ₗ[ℝ] V) i j =
        partialDeriv j (fun y => lift u y i) x := by
    have hj : b j = EuclideanSpace.single j 1 := by simp [b]
    have hi (y : V) : b.repr y i = coord i y := by simp [b, coord_apply]
    have h := (coord i).hasFDerivAt.comp x ((lift_smooth hu).differentiable (by decide) x).hasFDerivAt
    rw [LinearMap.toMatrix_apply, hj, hi, partialDeriv, ← show fderiv ℝ (lift u) x = L from rfl]
    change coord i (fderiv ℝ (lift u) x (EuclideanSpace.single j 1)) =
      fderiv ℝ ((coord i) ∘ lift u) x (EuclideanSpace.single j 1)
    rw [h.fderiv]
    rfl
  change LinearMap.det (L : V →ₗ[ℝ] V) = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  norm_num [he, lift_apply, dcoord]

noncomputable def core (φ : ℝ → ℝ) (x : V) : ℝ :=
  -(coord 0 x * coord 1 x) + φ (coord 2 x)

noncomputable def radiusSq (x : V) : ℝ :=
  coord 0 x ^ 2 + coord 1 x ^ 2 + coord 2 x ^ 2

noncomputable def extCore (φ : ℝ → ℝ) (ε : ℝ) (x : V) : ℝ :=
  core φ x + ε * (radiusSq x - 1)

lemma core_smooth {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (core φ) :=
  ((coord_smooth 0).mul (coord_smooth 1)).neg.add (hs.comp (coord_smooth 2))

lemma radius_smooth : ContDiff ℝ ∞ radiusSq :=
  (((coord_smooth 0).pow 2).add ((coord_smooth 1).pow 2)).add ((coord_smooth 2).pow 2)

lemma extCore_smooth {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (ε : ℝ) :
    ContDiff ℝ ∞ (extCore φ ε) :=
  (core_smooth hs).add (contDiff_const.mul (radius_smooth.sub contDiff_const))

lemma radius_eq (x : V) : radiusSq x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

lemma on_sphere (φ : ℝ → ℝ) (ε : ℝ) (x : V) (hx : x ∈ sphere (0 : V) 1) :
    lift (core φ) x = lift (extCore φ ε) x := by
  have hn : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  ext i
  change lift (core φ) x i = lift (extCore φ ε) x i
  simp [lift_apply, extCore, radius_eq, hn]

lemma dcore {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (i : Fin 3) (x : V) :
    partialDeriv i (core φ) x =
      if i = 0 then -coord 1 x else if i = 1 then -coord 0 x else deriv φ (coord 2 x) := by
  have hφ := hs.differentiable (by decide)
  have hc (j : Fin 3) := (coord j).differentiableAt (x := x)
  change partialDeriv i (fun y => -(coord 0 y * coord 1 y) + φ (coord 2 y)) x = _
  rw [dadd]
  · rw [dneg, dmul (hc 0) (hc 1), dcomp hφ, dcoord, dcoord]
    · rcases fin_three_cases i with rfl | rfl | rfl <;> norm_num
    · exact (hc 0).mul (hc 1)
  · exact ((hc 0).mul (hc 1)).neg
  · exact (hφ _).comp x (hc 2)

lemma dradius (x : V) : partialDeriv 2 radiusSq x = 2 * coord 2 x := by
  have hc (j : Fin 3) := (coord j).differentiableAt (x := x)
  have h (j : Fin 3) : partialDeriv 2 (fun y : V => coord j y ^ 2) x =
      if j = 2 then 2 * coord j x else 0 := by
    simp only [pow_two]
    rw [dmul (hc j) (hc j), dcoord]
    split <;> ring
  change partialDeriv 2 (fun y => coord 0 y ^ 2 + coord 1 y ^ 2 + coord 2 y ^ 2) x = _
  have hsq (j : Fin 3) : DifferentiableAt ℝ (fun y : V => coord j y ^ 2) x := (hc j).pow 2
  have hsum : DifferentiableAt ℝ (fun y : V => coord 0 y ^ 2 + coord 1 y ^ 2) x :=
    (hsq 0).add (hsq 1)
  rw [dadd hsum (hsq 2), dadd (hsq 0) (hsq 1), h, h, h]
  norm_num

lemma dextCore {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (ε : ℝ) (x : V) :
    partialDeriv 2 (extCore φ ε) x = deriv φ (coord 2 x) + ε * (2 * coord 2 x) := by
  have hR := radius_smooth.differentiable (by decide) x
  have h1 : DifferentiableAt ℝ (fun _ : V => (1 : ℝ)) x := differentiableAt_const _
  have hε : DifferentiableAt ℝ (fun _ : V => ε) x := differentiableAt_const _
  change partialDeriv 2 (fun y => core φ y + ε * (radiusSq y - 1)) x = _
  have hsub : DifferentiableAt ℝ (fun y => radiusSq y - 1) x := hR.sub h1
  have hmul : DifferentiableAt ℝ (fun y => ε * (radiusSq y - 1)) x := hε.mul hsub
  rw [dadd ((core_smooth hs).differentiable (by decide) x) hmul,
    dmul hε hsub, dsub hR h1, dconst, dconst, dradius, dcore hs]
  norm_num

lemma ext_det_pos {φ : ℝ → ℝ} {m : ℝ} (hs : ContDiff ℝ ∞ φ) (hm : 0 < m)
    (hn : ∀ t, 0 ≤ deriv φ t) (hl : ∀ t ∈ Icc (-1 : ℝ) 0, m ≤ deriv φ t)
    (x : V) (hx : x ∈ closedBall (0 : V) 1) :
    0 < LinearMap.det ((fderiv ℝ (lift (extCore φ (m / 4))) x : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
  rw [lift_det (extCore_smooth hs _), dextCore hs]
  have hb := (coord_mem x hx 2).1
  by_cases hz : 0 < coord 2 x
  · positivity [hn (coord 2 x)]
  · have hh := hl (coord 2 x) ⟨hb, le_of_not_gt hz⟩
    nlinarith [mul_nonneg hm.le (show 0 ≤ coord 2 x + 1 by linarith)]

lemma dflux {φ : ℝ → ℝ}
    (hc : ∀ t ∈ Icc (-1 : ℝ) 1, |deriv (deriv φ) t / 2| < 1)
    (x : V) (hx : x ∈ ball (0 : V) 1) (u : V → ℝ) (i : Fin 3) :
    partialDeriv i (fun y => Real.sqrt (metricMatrix (metric φ) y).det *
        ∑ j : Fin 3, (metricMatrix (metric φ) y)⁻¹ i j * partialDeriv j u y) x =
    partialDeriv i (fun y =>
        ∑ j : Fin 3, A (coeff φ (coord 2 y)) i j * partialDeriv j u y) x := by
  unfold partialDeriv
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  change Real.sqrt (G (coeff φ (coord 2 y))).det *
      ∑ j : Fin 3, (G (coeff φ (coord 2 y)))⁻¹ i j *
        fderiv ℝ u y (EuclideanSpace.single j 1) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hh : |coeff φ (coord 2 y)| < 1 := hc _ (coord_mem y (ball_subset_closedBall hy) 2)
  rw [← mul_assoc, G_flux hh i j]

lemma flux_coord (φ : ℝ → ℝ) (k i : Fin 3) (x : V) :
    (∑ j : Fin 3, A (coeff φ (coord 2 x)) i j *
        partialDeriv j (fun y : V => coord k y) x) = A (coeff φ (coord 2 x)) i k := by
  simp [dcoord, mul_ite]

lemma flux_core {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (i : Fin 3) (x : V) :
    (∑ j : Fin 3, A (coeff φ (coord 2 x)) i j * partialDeriv j (core φ) x) =
      if i = 0 then -coord 1 x - coeff φ (coord 2 x) * coord 0 x
      else if i = 1 then -coord 0 x - coeff φ (coord 2 x) * coord 1 x
      else deriv φ (coord 2 x) := by
  rcases fin_three_cases i with rfl | rfl | rfl <;> norm_num [Fin.sum_univ_three, A, dcore hs] <;> ring

lemma dflux_core {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (x : V) (i : Fin 3)
    (hi : i = 0 ∨ i = 1) :
    partialDeriv i (fun y : V =>
      -coord (if i = 0 then 1 else 0) y - coeff φ (coord 2 y) * coord i y) x =
        -coeff φ (coord 2 x) := by
  have hC := (coeff_smooth hs).differentiable (by decide)
  have hD (j : Fin 3) := (coord j).differentiableAt (x := x)
  have hcomp : DifferentiableAt ℝ (fun y : V => coeff φ (coord 2 y)) x :=
    (hC _).comp x (hD 2)
  have hN : DifferentiableAt ℝ (fun y : V => -coord (if i = 0 then 1 else 0) y) x := (hD _).neg
  have hM : DifferentiableAt ℝ (fun y : V => coeff φ (coord 2 y) * coord i y) x :=
    hcomp.mul (hD i)
  rw [dsub hN hM, dneg (hD (if i = 0 then 1 else 0)), dmul hcomp (hD i),
    dcomp hC i 2 x, dcoord, dcoord]
  rcases hi with rfl | rfl <;> norm_num

lemma harmonic {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ)
    (hc : ∀ t ∈ Icc (-1 : ℝ) 1, |deriv (deriv φ) t / 2| < 1)
    (x : V) (hx : x ∈ ball (0 : V) 1) (k : Fin 3) :
    scaledLaplaceBeltrami (metric φ) (fun y => lift (core φ) y k) x = 0 := by
  unfold scaledLaplaceBeltrami
  simp only [dflux hc x hx]
  have hC := (coeff_smooth hs).differentiable (by decide)
  have hφ := (deriv_smooth hs).differentiable (by decide)
  rcases fin_three_cases k with rfl | rfl | rfl
  · have he : (fun y => lift (core φ) y 0) = fun y => coord 0 y := by
      funext y
      simp [lift_apply]
    rw [he]
    simp only [flux_coord]
    norm_num [Fin.sum_univ_three, A, dconst, dcomp hC]
  · have he : (fun y => lift (core φ) y 1) = fun y => coord 1 y := by
      funext y
      simp [lift_apply]
    rw [he]
    simp only [flux_coord]
    norm_num [Fin.sum_univ_three, A, dconst, dcomp hC]
  · norm_num [lift_apply, flux_core hs, Fin.sum_univ_three]
    rw [show (fun y : V => -coord 1 y - coeff φ (coord 2 y) * coord 0 y) =
      (fun y : V => -coord (if (0 : Fin 3) = 0 then 1 else 0) y -
        coeff φ (coord 2 y) * coord 0 y) by rfl, dflux_core hs x 0 (Or.inl rfl),
      show (fun y : V => -coord 0 y - coeff φ (coord 2 y) * coord 1 y) =
      (fun y : V => -coord (if (1 : Fin 3) = 0 then 1 else 0) y -
        coeff φ (coord 2 y) * coord 1 y) by rfl, dflux_core hs x 1 (Or.inr rfl),
      dcomp hφ, if_pos rfl]
    unfold coeff
    ring

lemma singular_positive {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ)
    (hz : ∀ t, 1 / 2 < t → deriv φ t = 0) :
    0 < volume {x : V | x ∈ ball (0 : V) 1 ∧
        LinearMap.det ((fderiv ℝ (lift (core φ)) x : V →L[ℝ] V) : V →ₗ[ℝ] V) = 0} := by
  let U := ball (0 : V) 1 ∩ {x : V | 1 / 2 < coord 2 x}
  have ho : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const (coord 2).continuous)
  have hn : U.Nonempty := by
    refine ⟨EuclideanSpace.single 2 (3 / 4), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
      norm_num
    · change 1 / 2 < coord 2 (EuclideanSpace.single 2 (3 / 4))
      rw [coord_single, if_pos rfl]
      norm_num
  apply (ho.measure_pos volume hn).trans_le (measure_mono ?_)
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [lift_det (core_smooth hs), dcore hs]
  norm_num
  exact hz _ hx.2

end Mo238755Counterexample

open Mo238755Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238755.main) := by
  intro H
  obtain ⟨φ, m, hs, hm, hn, hl, hz, hc⟩ := choose_profile
  have hw := lift_smooth (core_smooth hs)
  have h := H 3 (metric φ) (lift (extCore φ (m / 4))) (lift (core φ))
    (metric_smooth hs) (fun i j x => G_comm _ i j) (metric_pos hc)
    (lift_smooth (extCore_smooth hs _)) (ext_det_pos hs hm hn hl)
    hw.continuous.continuousOn ((hw.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffOn)
    (fun x hx k => harmonic hs hc x hx k) (on_sphere φ (m / 4))
  exact (ne_of_gt (singular_positive hs hz)) h
