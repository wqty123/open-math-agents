import OMAStatements.S_mo_511000

-- Problem: Forming a convex solid whose max area and max perimeter sections have their normals at a specified angle
-- Upstream: formal-conjectures statements/mo-511000.lean:0 (declaration OMA.S_mo_511000.main)
-- Credit: @catyeo18

namespace MO511000Proof

open Set MeasureTheory Real Filter
open scoped ENNReal BigOperators Topology

abbrev Space := OMA.S_mo_511000.Space
abbrev Plane := OMA.S_mo_511000.Plane
abbrev slice := OMA.S_mo_511000.slice
noncomputable abbrev sectionArea := OMA.S_mo_511000.sectionArea
noncomputable abbrev sectionPerimeter := OMA.S_mo_511000.sectionPerimeter
abbrev AtAngle := OMA.S_mo_511000.AtAngle
abbrev UniqueMax := OMA.S_mo_511000.UniqueMax

/-! ### Section 1: Planes, unit normals, and Hausdorff measure helpers -/

/-- Construct an affine plane from a unit normal `n` and signed offset `d`. -/
noncomputable def mkPlane (n : Space) (hn : ‖n‖ = 1) (d : ℝ) : Plane := by
  let S : AffineSubspace ℝ Space :=
    { carrier := {x : Space | inner ℝ n x = d}
      smul_vsub_vadd_mem' := by
        intro c p₁ p₂ p₃ hp₁ hp₂ hp₃
        change inner ℝ n (c • (p₁ - p₂) + p₃) = d
        rw [inner_add_right, inner_smul_right, inner_sub_right, hp₁, hp₂, hp₃]
        ring }
  have hne : (S : Set Space).Nonempty := by
    refine ⟨d • n, ?_⟩
    change inner ℝ n (d • n) = d
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring
  have hdir : S.direction = (ℝ ∙ n)ᗮ := by
    ext v
    rw [AffineSubspace.mem_direction_iff_eq_vsub hne]
    simp only [Submodule.mem_orthogonal_singleton_iff_inner_right]
    constructor
    · rintro ⟨p, hp, q, hq, rfl⟩
      change inner ℝ n (p - q) = 0
      rw [inner_sub_right, hp, hq, sub_self]
    · intro hv
      refine ⟨d • n + v, ?_, d • n, ?_, by simp⟩
      · change inner ℝ n (d • n + v) = d
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, hv]
        ring
      · change inner ℝ n (d • n) = d
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hn]
        ring
  have hrank : Module.finrank ℝ S.direction = 2 := by
    rw [hdir]
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    have h3 : Module.finrank ℝ Space = 3 := by
      simp [Space]
    have hn0 : n ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    have h1 : Module.finrank ℝ (ℝ ∙ n) = 1 := finrank_span_singleton hn0
    omega
  exact ⟨S, hne, hrank⟩

lemma mem_mkPlane_iff (n : Space) (hn : ‖n‖ = 1) (d : ℝ) (x : Space) :
    x ∈ (mkPlane n hn d).val ↔ inner ℝ n x = d := Iff.rfl

lemma mkPlane_direction (n : Space) (hn : ‖n‖ = 1) (d : ℝ) :
    (mkPlane n hn d).val.direction = (ℝ ∙ n)ᗮ := by
  ext v
  have hne : ((mkPlane n hn d).val : Set Space).Nonempty := (mkPlane n hn d).property.1
  rw [AffineSubspace.mem_direction_iff_eq_vsub hne]
  simp only [Submodule.mem_orthogonal_singleton_iff_inner_right]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    change inner ℝ n (p - q) = 0
    rw [inner_sub_right, (mem_mkPlane_iff n hn d p).mp hp,
      (mem_mkPlane_iff n hn d q).mp hq, sub_self]
  · intro hv
    refine ⟨d • n + v, ?_, d • n, ?_, by simp⟩
    · rw [mem_mkPlane_iff, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hn, hv]; ring
    · rw [mem_mkPlane_iff, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring

lemma plane_exists_normal (H : Plane) :
    ∃ (n : Space) (hn : ‖n‖ = 1) (d : ℝ), H = mkPlane n hn d := by
  have hsum := Submodule.finrank_add_finrank_orthogonal H.val.direction
  have h3 : Module.finrank ℝ Space = 3 := by
    simp [Space]
  have h1 : Module.finrank ℝ H.val.directionᗮ = 1 := by
    have h2 : Module.finrank ℝ H.val.direction = 2 := H.property.2
    linarith
  have hne_orth : ∃ u ∈ H.val.directionᗮ, u ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : H.val.directionᗮ = ⊥ := by
      ext x; simp only [Submodule.mem_bot]; exact ⟨h x, fun hx => by rw [hx]; exact zero_mem _⟩
    rw [hbot, finrank_bot] at h1; norm_num at h1
  obtain ⟨u, hu, hu0⟩ := hne_orth
  let n : Space := (‖u‖⁻¹) • u
  have hn : ‖n‖ = 1 := by
    simp only [n, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)
  have hn_mem : n ∈ H.val.directionᗮ := Submodule.smul_mem _ _ hu
  obtain ⟨p₀, hp₀⟩ := H.property.1
  let d : ℝ := inner ℝ n p₀
  refine ⟨n, hn, d, ?_⟩
  apply Subtype.ext
  ext x
  rw [mem_mkPlane_iff]
  have hdir_eq : H.val.direction = (ℝ ∙ n)ᗮ := by
    have hle : (ℝ ∙ n) ≤ H.val.directionᗮ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hn_mem)
    have hrank_eq : Module.finrank ℝ (ℝ ∙ n) = Module.finrank ℝ H.val.directionᗮ := by
      have hn0 : n ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; norm_num at hn
      rw [finrank_span_singleton hn0, h1]
    have hsp : (ℝ ∙ n) = H.val.directionᗮ := Submodule.eq_of_le_of_finrank_eq hle hrank_eq
    rw [hsp, Submodule.orthogonal_orthogonal]
  constructor
  · intro hx
    have hsub : x - p₀ ∈ H.val.direction := AffineSubspace.vsub_mem_direction hx hp₀
    rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_right] at hsub
    rw [inner_sub_right] at hsub
    linarith
  · intro hx
    have hsub : x - p₀ ∈ H.val.direction := by
      rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right]
      linarith
    have := AffineSubspace.vadd_mem_of_mem_direction hsub hp₀
    simpa [vadd_eq_add] using this

lemma mkPlane_eq_iff (n₁ n₂ : Space) (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (d₁ d₂ : ℝ) :
    mkPlane n₁ hn₁ d₁ = mkPlane n₂ hn₂ d₂ ↔
      (n₁ = n₂ ∧ d₁ = d₂) ∨ (n₁ = -n₂ ∧ d₁ = -d₂) := by
  constructor
  · intro h
    have hdir : (ℝ ∙ n₁)ᗮ = (ℝ ∙ n₂)ᗮ := by
      rw [← mkPlane_direction n₁ hn₁ d₁, ← mkPlane_direction n₂ hn₂ d₂, h]
    have hsp : (ℝ ∙ n₁) = (ℝ ∙ n₂) := by
      simpa [Submodule.orthogonal_orthogonal] using congrArg Submodule.orthogonal hdir
    have hmem : n₁ ∈ ℝ ∙ n₂ := hsp ▸ Submodule.mem_span_singleton_self n₁
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc_abs : |c| = 1 := by
      have := congrArg norm hc
      rw [norm_smul, Real.norm_eq_abs, hn₂, mul_one, hn₁] at this
      exact this
    have hpt : d₁ • n₁ ∈ (mkPlane n₂ hn₂ d₂).val := by
      rw [← h, mem_mkPlane_iff, inner_smul_right, real_inner_self_eq_norm_sq, hn₁]; ring
    rw [mem_mkPlane_iff] at hpt
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with rfl | rfl
    · left
      rw [one_smul] at hc
      subst hc
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hn₂] at hpt
      exact ⟨rfl, by linarith⟩
    · right
      rw [neg_one_smul] at hc
      subst hc
      rw [inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, hn₂] at hpt
      exact ⟨rfl, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Subtype.ext
      ext x
      simp only [mem_mkPlane_iff, inner_neg_left, neg_inj]

lemma atAngle_mkPlane (n₁ n₂ : Space) (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (d₁ d₂ θ : ℝ)
    (hcos : |inner ℝ n₁ n₂| = Real.cos θ) :
    AtAngle (mkPlane n₁ hn₁ d₁) (mkPlane n₂ hn₂ d₂) θ := by
  refine ⟨n₁, n₂, hn₁, hn₂, ?_, ?_, hcos⟩
  · intro w hw
    rw [mkPlane_direction, Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
    exact hw
  · intro w hw
    rw [mkPlane_direction, Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
    exact hw

lemma sectionArea_lt_iff_euclidean (K : Set Space) (P₁ P₂ : Plane) :
    sectionArea K P₁ < sectionArea K P₂ ↔
      μHE[2] (slice K P₁) < μHE[2] (slice K P₂) := by
  have : (μH[2] : Measure (EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure := by
    simpa using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin 2))
  simp only [sectionArea, Measure.euclideanHausdorffMeasure, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul, Nat.cast_ofNat]
  have hpos : (0 : ℝ≥0∞) <
      (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2))) μH[2] : ℝ≥0∞) := by
    exact ENNReal.coe_pos.mpr
      (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) μH[2])
  have htop :
      (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2))) μH[2] : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.coe_ne_top
  constructor
  · intro h
    have h' : μH[2] (slice K P₁) *
        (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2))) μH[2] : ℝ≥0∞) <
        μH[2] (slice K P₂) *
        (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2))) μH[2] : ℝ≥0∞) :=
      (ENNReal.mul_lt_mul_left hpos.ne' htop) h
    rwa [mul_comm, mul_comm (μH[2] (slice K P₂))] at h'
  · intro h
    by_contra hle
    push Not at hle
    have hmul := mul_le_mul_right hle
      (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2))) μH[2] : ℝ≥0∞)
    exact not_lt.mpr hmul h

/-! ### Section 2: Elementary 1D calculus inequalities for area and perimeter -/

/-- Rational lower bounds on `cos (k * π / 12)` for `k = 0..6`. -/
lemma cos_pi_div_twelve_ge : (193 : ℝ) / 200 ≤ Real.cos (π / 12) := by
  have h1 : Real.cos (π / 6) = √3 / 2 := Real.cos_pi_div_six
  have h2 : Real.cos (π / 6) = 2 * Real.cos (π / 12) ^ 2 - 1 := by
    have := Real.cos_two_mul (π / 12)
    rw [show 2 * (π / 12) = π / 6 by ring] at this
    exact this
  have hpos : 0 ≤ Real.cos (π / 12) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsq3 : (1732 : ℝ) / 1000 ≤ √3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq : ((193 : ℝ) / 200) ^ 2 ≤ Real.cos (π / 12) ^ 2 := by nlinarith
  nlinarith

lemma cos_pi_div_six_ge : (433 : ℝ) / 500 ≤ Real.cos (π / 6) := by
  rw [Real.cos_pi_div_six]
  have hsq3 : (1732 : ℝ) / 1000 ≤ √3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith

lemma cos_pi_div_four_ge : (707 : ℝ) / 1000 ≤ Real.cos (π / 4) := by
  rw [Real.cos_pi_div_four]
  have hsq2 : (1414 : ℝ) / 1000 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith

lemma cos_five_pi_div_twelve_ge : (129 : ℝ) / 500 ≤ Real.cos (5 * π / 12) := by
  have h1 : Real.cos (5 * π / 6) = -√3 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]; ring
  have h2 : Real.cos (5 * π / 6) = 2 * Real.cos (5 * π / 12) ^ 2 - 1 := by
    have := Real.cos_two_mul (5 * π / 12)
    rw [show 2 * (5 * π / 12) = 5 * π / 6 by ring] at this
    exact this
  have hpos : 0 ≤ Real.cos (5 * π / 12) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsq3 : √3 ≤ (17321 : ℝ) / 10000 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hsq : ((129 : ℝ) / 500) ^ 2 ≤ Real.cos (5 * π / 12) ^ 2 := by nlinarith
  nlinarith

/-- Concavity of `cos` on `[0, π / 2]`: above every secant chord. -/
lemma cos_ge_chord {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ π / 2)
    (hx : x ∈ Icc a b) :
    Real.cos a + (Real.cos b - Real.cos a) / (b - a) * (x - a) ≤ Real.cos x := by
  have hconc : ConcaveOn ℝ (Icc 0 (π / 2)) Real.cos := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 (π / 2))
      Real.continuous_cos.continuousOn ?_ ?_ ?_
    · exact Real.differentiable_cos.differentiableOn
    · intro y _
      have hd : deriv Real.cos = fun t => -Real.sin t := by
        ext t; exact Real.deriv_cos
      rw [hd]
      exact (Real.differentiable_sin.neg).differentiableAt.differentiableWithinAt
    · intro y hy
      have hd : deriv Real.cos = fun t => -Real.sin t := by
        ext t; exact Real.deriv_cos
      have hd2 : deriv^[2] Real.cos y = -Real.cos y := by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
        rw [hd]
        exact (Real.hasDerivAt_sin y).neg.deriv
      rw [hd2]
      have hy' : y ∈ Icc 0 (π / 2) := interior_subset hy
      linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy'.1, Real.pi_pos], hy'.2⟩]
  let t : ℝ := (x - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have ht1 : 0 ≤ 1 - t := by
    rw [sub_nonneg]; exact (div_le_one hba).mpr (by linarith [hx.2])
  have hsum : (1 - t) + t = 1 := by ring
  have hcomb : (1 - t) • a + t • b = x := by
    simp only [smul_eq_mul, t]; field_simp [hba.ne']; ring
  have h := hconc.2 ⟨ha, le_trans hab.le hb⟩ ⟨le_trans ha hab.le, hb⟩ ht1 ht0 hsum
  rw [hcomb] at h
  simp only [smul_eq_mul] at h
  have heq : (1 - t) * Real.cos a + t * Real.cos b =
      Real.cos a + (Real.cos b - Real.cos a) / (b - a) * (x - a) := by
    simp only [t]; field_simp [hba.ne']; ring
  linarith

/-- Integral of `1 / (1 + ρ * L(x))^2` for a linear function `L` from `y₁` to `y₂` on `[a, b]`. -/
lemma integral_inv_linear_sq {a b y₁ y₂ ρ : ℝ} (hab : a < b)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hρ : 0 ≤ ρ) :
    ∫ x in a..b, (1 + ρ * (y₁ + (y₂ - y₁) / (b - a) * (x - a)))⁻¹ ^ 2 =
      (b - a) / ((1 + ρ * y₁) * (1 + ρ * y₂)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpos : ∀ x ∈ uIcc a b, 0 < 1 + ρ * (y₁ + (y₂ - y₁) / (b - a) * (x - a)) := by
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    have hlin : 0 ≤ y₁ + (y₂ - y₁) / (b - a) * (x - a) := by
      have hcomb : y₁ + (y₂ - y₁) / (b - a) * (x - a) =
          (b - x) / (b - a) * y₁ + (x - a) / (b - a) * y₂ := by
        field_simp [hba.ne']; ring
      rw [hcomb]
      exact add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hba.le) hy₁)
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hba.le) hy₂)
    linarith [mul_nonneg hρ hlin]
  by_cases hm : ρ * (y₂ - y₁) = 0
  · have hconst : ∀ x, ρ * (y₁ + (y₂ - y₁) / (b - a) * (x - a)) = ρ * y₁ := by
      intro x
      have : ρ * ((y₂ - y₁) / (b - a) * (x - a)) = ρ * (y₂ - y₁) * ((x - a) / (b - a)) := by ring
      rw [mul_add, this, hm, zero_mul, add_zero]
    have hpy : 1 + ρ * y₂ = 1 + ρ * y₁ := by linarith [hm]
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, smul_eq_mul, hpy]
    have h1 : 0 < 1 + ρ * y₁ := by positivity
    field_simp [h1.ne']
  · let m : ℝ := ρ * (y₂ - y₁) / (b - a)
    have hm0 : m ≠ 0 := div_ne_zero hm hba.ne'
    let F : ℝ → ℝ := fun x => -(1 / m) * (1 + ρ * (y₁ + (y₂ - y₁) / (b - a) * (x - a)))⁻¹
    have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt F ((1 + ρ * (y₁ + (y₂ - y₁) / (b - a) * (x - a)))⁻¹ ^ 2) x := by
      intro x hx
      have hd1 : HasDerivAt (fun t => 1 + ρ * (y₁ + (y₂ - y₁) / (b - a) * (t - a))) m x := by
        have hlin : HasDerivAt (fun t => t - a) 1 x := (hasDerivAt_id x).sub_const a
        have h2 := ((hlin.const_mul ((y₂ - y₁) / (b - a))).const_add y₁).const_mul ρ
        have h3 := h2.const_add 1
        exact h3.congr_deriv (by simp only [m]; ring)
      have hd2 := (hd1.inv (hpos x hx).ne').const_mul (-(1 / m))
      exact hd2.congr_deriv (by field_simp [hm0, (hpos x hx).ne'])
    have hint : IntervalIntegrable
        (fun x => (1 + ρ * (y₁ + (y₂ - y₁) / (b - a) * (x - a)))⁻¹ ^ 2) volume a b := by
      apply ContinuousOn.intervalIntegrable
      intro x hx
      have hcont : ContinuousOn
          (fun t => 1 + ρ * (y₁ + (y₂ - y₁) / (b - a) * (t - a))) (uIcc a b) := by
        fun_prop
      exact ((hcont.inv₀ (fun t ht => (hpos t ht).ne')).pow 2) x hx
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hFa : F a = -(1 / m) * (1 + ρ * y₁)⁻¹ := by
      simp only [F, sub_self, mul_zero, add_zero]
    have hFb : F b = -(1 / m) * (1 + ρ * y₂)⁻¹ := by
      simp only [F]
      have harg : y₁ + (y₂ - y₁) / (b - a) * (b - a) = y₂ := by
        rw [div_mul_cancel₀ _ hba.ne']; ring
      rw [harg]
    rw [hFb, hFa]
    have h1 : 0 < 1 + ρ * y₁ := by positivity
    have h2 : 0 < 1 + ρ * y₂ := by positivity
    have h12 : (1 + ρ * y₁) * (1 + ρ * y₂) ≠ 0 := mul_ne_zero h1.ne' h2.ne'
    have hcalc : -(1 / m) * (1 + ρ * y₂)⁻¹ - -(1 / m) * (1 + ρ * y₁)⁻¹ =
        (b - a) / ((1 + ρ * y₁) * (1 + ρ * y₂)) := by
      have hm_eq : m * (b - a) = ρ * (y₂ - y₁) := div_mul_cancel₀ _ hba.ne'
      rw [eq_div_iff h12]
      have hstep : (-(1 / m) * (1 + ρ * y₂)⁻¹ - -(1 / m) * (1 + ρ * y₁)⁻¹) *
          ((1 + ρ * y₁) * (1 + ρ * y₂)) = (ρ * (y₂ - y₁)) / m := by
        field_simp [hm0, h1.ne', h2.ne']
        ring
      rw [hstep, ← hm_eq, mul_div_cancel_left₀ _ hm0]
    exact hcalc

/-- Segment chord bound for `∫_a^b (1 + ρ cos x)^{-2} dx`. -/
lemma integral_cos_piece_le {a b y₁ y₂ ρ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ π / 2)
    (hy₁0 : 0 ≤ y₁) (hy₂0 : 0 ≤ y₂) (hy₁ : y₁ ≤ Real.cos a) (hy₂ : y₂ ≤ Real.cos b)
    (hρ : 0 ≤ ρ) :
    ∫ x in a..b, (1 + ρ * Real.cos x)⁻¹ ^ 2 ≤ (b - a) / ((1 + ρ * y₁) * (1 + ρ * y₂)) := by
  rw [← integral_inv_linear_sq hab hy₁0 hy₂0 hρ]
  have hba : 0 < b - a := sub_pos.mpr hab
  refine intervalIntegral.integral_mono_on hab.le ?_ ?_ ?_
  · apply ContinuousOn.intervalIntegrable
    have hpos : ∀ x ∈ uIcc a b, 0 < 1 + ρ * Real.cos x := by
      intro x hx
      rw [uIcc_of_le hab.le] at hx
      have hc : 0 ≤ Real.cos x :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, ha, Real.pi_pos], le_trans hx.2 hb⟩
      linarith [mul_nonneg hρ hc]
    exact (ContinuousOn.inv₀ (by fun_prop) (fun x hx => (hpos x hx).ne')).pow 2
  · apply ContinuousOn.intervalIntegrable
    have hpos : ∀ x ∈ uIcc a b, 0 < 1 + ρ * (y₁ + (y₂ - y₁) / (b - a) * (x - a)) := by
      intro x hx
      rw [uIcc_of_le hab.le] at hx
      have hcomb : y₁ + (y₂ - y₁) / (b - a) * (x - a) =
          (b - x) / (b - a) * y₁ + (x - a) / (b - a) * y₂ := by
        field_simp [hba.ne']; ring
      have hlin : 0 ≤ y₁ + (y₂ - y₁) / (b - a) * (x - a) := by
        rw [hcomb]
        exact add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hba.le) hy₁0)
          (mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hba.le) hy₂0)
      linarith [mul_nonneg hρ hlin]
    exact (ContinuousOn.inv₀ (by fun_prop) (fun x hx => (hpos x hx).ne')).pow 2
  · intro x hx
    have hcomb : y₁ + (y₂ - y₁) / (b - a) * (x - a) =
        (b - x) / (b - a) * y₁ + (x - a) / (b - a) * y₂ := by
      field_simp [hba.ne']; ring
    have hcomb2 : Real.cos a + (Real.cos b - Real.cos a) / (b - a) * (x - a) =
        (b - x) / (b - a) * Real.cos a + (x - a) / (b - a) * Real.cos b := by
      field_simp [hba.ne']; ring
    have hle_chord : y₁ + (y₂ - y₁) / (b - a) * (x - a) ≤ Real.cos x := by
      calc y₁ + (y₂ - y₁) / (b - a) * (x - a)
          = (b - x) / (b - a) * y₁ + (x - a) / (b - a) * y₂ := hcomb
        _ ≤ (b - x) / (b - a) * Real.cos a + (x - a) / (b - a) * Real.cos b := by
            gcongr
            · exact div_nonneg (sub_nonneg.mpr hx.2) hba.le
            · exact div_nonneg (sub_nonneg.mpr hx.1) hba.le
        _ = Real.cos a + (Real.cos b - Real.cos a) / (b - a) * (x - a) := hcomb2.symm
        _ ≤ Real.cos x := cos_ge_chord ha hab hb hx
    have hlin0 : 0 ≤ y₁ + (y₂ - y₁) / (b - a) * (x - a) := by
      rw [hcomb]
      exact add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hba.le) hy₁0)
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hba.le) hy₂0)
    have hpos1 : 0 < 1 + ρ * (y₁ + (y₂ - y₁) / (b - a) * (x - a)) := by
      linarith [mul_nonneg hρ hlin0]
    have hden : 1 + ρ * (y₁ + (y₂ - y₁) / (b - a) * (x - a)) ≤ 1 + ρ * Real.cos x := by
      nlinarith
    have hinv : (1 + ρ * Real.cos x)⁻¹ ≤ (1 + ρ * (y₁ + (y₂ - y₁) / (b - a) * (x - a)))⁻¹ :=
      inv_anti₀ hpos1 hden
    have hinv0 : 0 ≤ (1 + ρ * Real.cos x)⁻¹ := inv_nonneg.mpr (le_trans hpos1.le hden)
    exact pow_le_pow_left₀ hinv0 hinv 2

/-- Pure rational inequality backing our 6-piece cosine bound. -/
lemma six_piece_rational_bound {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (1 / ((1 + ρ) * (1 + 193 / 200 * ρ)) +
     1 / ((1 + 193 / 200 * ρ) * (1 + 433 / 500 * ρ)) +
     1 / ((1 + 433 / 500 * ρ) * (1 + 707 / 1000 * ρ)) +
     1 / ((1 + 707 / 1000 * ρ) * (1 + 1 / 2 * ρ)) +
     1 / ((1 + 1 / 2 * ρ) * (1 + 129 / 500 * ρ)) +
     1 / (1 + 129 / 500 * ρ)) / 6 ≤ 1 / (1 + 158 / 125 * ρ) := by
  have p0 : 0 < 1 + ρ := by positivity
  have p1 : 0 < 1 + 193 / 200 * ρ := by positivity
  have p2 : 0 < 1 + 433 / 500 * ρ := by positivity
  have p3 : 0 < 1 + 707 / 1000 * ρ := by positivity
  have p4 : 0 < 1 + 1 / 2 * ρ := by positivity
  have p5 : 0 < 1 + 129 / 500 * ρ := by positivity
  have pc : 0 < 1 + 158 / 125 * ρ := by positivity
  rw [div_le_div_iff₀ (by norm_num) pc]
  have hmul : (1 / ((1 + ρ) * (1 + 193 / 200 * ρ)) +
      1 / ((1 + 193 / 200 * ρ) * (1 + 433 / 500 * ρ)) +
      1 / ((1 + 433 / 500 * ρ) * (1 + 707 / 1000 * ρ)) +
      1 / ((1 + 707 / 1000 * ρ) * (1 + 1 / 2 * ρ)) +
      1 / ((1 + 1 / 2 * ρ) * (1 + 129 / 500 * ρ)) +
      1 / (1 + 129 / 500 * ρ)) * (1 + 158 / 125 * ρ) ≤ 6 := by
    have hD : 0 < (1 + ρ) * (1 + 193 / 200 * ρ) * (1 + 433 / 500 * ρ) *
        (1 + 707 / 1000 * ρ) * (1 + 1 / 2 * ρ) * (1 + 129 / 500 * ρ) := by positivity
    rw [← mul_le_mul_iff_left₀ hD]
    have hdiff :
        (1 + ρ) * (1 + 193 / 200 * ρ) * (1 + 433 / 500 * ρ) *
          (1 + 707 / 1000 * ρ) * (1 + 1 / 2 * ρ) * (1 + 129 / 500 * ρ) * 6 -
        (1 + ρ) * (1 + 193 / 200 * ρ) * (1 + 433 / 500 * ρ) *
          (1 + 707 / 1000 * ρ) * (1 + 1 / 2 * ρ) * (1 + 129 / 500 * ρ) *
        ((1 / ((1 + ρ) * (1 + 193 / 200 * ρ)) +
          1 / ((1 + 193 / 200 * ρ) * (1 + 433 / 500 * ρ)) +
          1 / ((1 + 433 / 500 * ρ) * (1 + 707 / 1000 * ρ)) +
          1 / ((1 + 707 / 1000 * ρ) * (1 + 1 / 2 * ρ)) +
          1 / ((1 + 1 / 2 * ρ) * (1 + 129 / 500 * ρ)) +
          1 / (1 + 129 / 500 * ρ)) * (1 + 158 / 125 * ρ)) =
        (1 / 125) * ρ + (46251 / 62500) * ρ ^ 2 +
        (231845813 / 125000000) * ρ ^ 3 +
        (52567503593 / 31250000000) * ρ ^ 4 +
        (159865598877 / 250000000000) * ρ ^ 5 +
        (4194913093 / 50000000000) * ρ ^ 6 := by
      field_simp [p0.ne', p1.ne', p2.ne', p3.ne', p4.ne', p5.ne']
      ring
    linarith [show 0 ≤ (1 / 125) * ρ + (46251 / 62500) * ρ ^ 2 +
        (231845813 / 125000000) * ρ ^ 3 +
        (52567503593 / 31250000000) * ρ ^ 4 +
        (159865598877 / 250000000000) * ρ ^ 5 +
        (4194913093 / 50000000000) * ρ ^ 6 by positivity]
  linarith

/-- Key polar area integral upper bound: `2 ∫_0^{π/2} (1 + ρ cos φ)^{-2} dφ ≤ π / (1 + 158/125 ρ)`. -/
lemma F_polar_bound {ρ : ℝ} (hρ : 0 ≤ ρ) :
    2 * ∫ φ in (0 : ℝ)..(π / 2), (1 + ρ * Real.cos φ)⁻¹ ^ 2 ≤ π / (1 + 158 / 125 * ρ) := by
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π / 2 →
      IntervalIntegrable (fun φ => (1 + ρ * Real.cos φ)⁻¹ ^ 2) volume a b := by
    intro a b ha hab hb
    apply ContinuousOn.intervalIntegrable
    have hpos : ∀ x ∈ uIcc a b, 0 < 1 + ρ * Real.cos x := by
      intro x hx
      rw [uIcc_of_le hab] at hx
      have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, ha, Real.pi_pos], le_trans hx.2 hb⟩
      linarith [mul_nonneg hρ hc]
    exact (ContinuousOn.inv₀ (by fun_prop) (fun x hx => (hpos x hx).ne')).pow 2
  have hsplit : ∫ φ in (0 : ℝ)..(π / 2), (1 + ρ * Real.cos φ)⁻¹ ^ 2 =
      (∫ φ in (0 : ℝ)..(π / 12), (1 + ρ * Real.cos φ)⁻¹ ^ 2) +
      (∫ φ in (π / 12)..(π / 6), (1 + ρ * Real.cos φ)⁻¹ ^ 2) +
      (∫ φ in (π / 6)..(π / 4), (1 + ρ * Real.cos φ)⁻¹ ^ 2) +
      (∫ φ in (π / 4)..(π / 3), (1 + ρ * Real.cos φ)⁻¹ ^ 2) +
      (∫ φ in (π / 3)..(5 * π / 12), (1 + ρ * Real.cos φ)⁻¹ ^ 2) +
      (∫ φ in (5 * π / 12)..(π / 2), (1 + ρ * Real.cos φ)⁻¹ ^ 2) := by
    have hpi := Real.pi_pos
    have s1 := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (π / 12) (by linarith) (by linarith) (by linarith))
      (hint (π / 12) (π / 6) (by linarith) (by linarith) (by linarith))
    have s2 := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (π / 6) (by linarith) (by linarith) (by linarith))
      (hint (π / 6) (π / 4) (by linarith) (by linarith) (by linarith))
    have s3 := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (π / 4) (by linarith) (by linarith) (by linarith))
      (hint (π / 4) (π / 3) (by linarith) (by linarith) (by linarith))
    have s4 := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (π / 3) (by linarith) (by linarith) (by linarith))
      (hint (π / 3) (5 * π / 12) (by linarith) (by linarith) (by linarith))
    have s5 := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (5 * π / 12) (by linarith) (by linarith) (by linarith))
      (hint (5 * π / 12) (π / 2) (by linarith) (by linarith) (by linarith))
    linarith
  have hpi := Real.pi_pos
  have b0 := integral_cos_piece_le (a := 0) (b := π / 12) (y₁ := 1) (y₂ := 193 / 200)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by simp) cos_pi_div_twelve_ge hρ
  have b1 := integral_cos_piece_le (a := π / 12) (b := π / 6) (y₁ := 193 / 200) (y₂ := 433 / 500)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    cos_pi_div_twelve_ge cos_pi_div_six_ge hρ
  have b2 := integral_cos_piece_le (a := π / 6) (b := π / 4) (y₁ := 433 / 500) (y₂ := 707 / 1000)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    cos_pi_div_six_ge cos_pi_div_four_ge hρ
  have b3 := integral_cos_piece_le (a := π / 4) (b := π / 3) (y₁ := 707 / 1000) (y₂ := 1 / 2)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    cos_pi_div_four_ge (by rw [Real.cos_pi_div_three]) hρ
  have b4 := integral_cos_piece_le (a := π / 3) (b := 5 * π / 12) (y₁ := 1 / 2) (y₂ := 129 / 500)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by rw [Real.cos_pi_div_three]) cos_five_pi_div_twelve_ge hρ
  have b5 := integral_cos_piece_le (a := 5 * π / 12) (b := π / 2) (y₁ := 129 / 500) (y₂ := 0)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    cos_five_pi_div_twelve_ge (by simp) hρ
  have hrat := six_piece_rational_bound hρ
  have hsum : 2 * ∫ φ in (0 : ℝ)..(π / 2), (1 + ρ * Real.cos φ)⁻¹ ^ 2 ≤
      π * ((1 / ((1 + ρ) * (1 + 193 / 200 * ρ)) +
        1 / ((1 + 193 / 200 * ρ) * (1 + 433 / 500 * ρ)) +
        1 / ((1 + 433 / 500 * ρ) * (1 + 707 / 1000 * ρ)) +
        1 / ((1 + 707 / 1000 * ρ) * (1 + 1 / 2 * ρ)) +
        1 / ((1 + 1 / 2 * ρ) * (1 + 129 / 500 * ρ)) +
        1 / (1 + 129 / 500 * ρ)) / 6) := by
    rw [hsplit]
    have h0' : (π / 12 - 0) / ((1 + ρ * 1) * (1 + ρ * (193 / 200))) =
        (π / 12) * (1 / ((1 + ρ) * (1 + 193 / 200 * ρ))) := by ring
    have h1' : (π / 6 - π / 12) / ((1 + ρ * (193 / 200)) * (1 + ρ * (433 / 500))) =
        (π / 12) * (1 / ((1 + 193 / 200 * ρ) * (1 + 433 / 500 * ρ))) := by ring
    have h2' : (π / 4 - π / 6) / ((1 + ρ * (433 / 500)) * (1 + ρ * (707 / 1000))) =
        (π / 12) * (1 / ((1 + 433 / 500 * ρ) * (1 + 707 / 1000 * ρ))) := by ring
    have h3' : (π / 3 - π / 4) / ((1 + ρ * (707 / 1000)) * (1 + ρ * (1 / 2))) =
        (π / 12) * (1 / ((1 + 707 / 1000 * ρ) * (1 + 1 / 2 * ρ))) := by ring
    have h4' : (5 * π / 12 - π / 3) / ((1 + ρ * (1 / 2)) * (1 + ρ * (129 / 500))) =
        (π / 12) * (1 / ((1 + 1 / 2 * ρ) * (1 + 129 / 500 * ρ))) := by ring
    have h5' : (π / 2 - 5 * π / 12) / ((1 + ρ * (129 / 500)) * (1 + ρ * 0)) =
        (π / 12) * (1 / (1 + 129 / 500 * ρ)) := by ring
    linarith [b0, b1, b2, b3, b4, b5, h0', h1', h2', h3', h4', h5']
  calc 2 * ∫ φ in (0 : ℝ)..(π / 2), (1 + ρ * Real.cos φ)⁻¹ ^ 2
      ≤ π * ((1 / ((1 + ρ) * (1 + 193 / 200 * ρ)) +
        1 / ((1 + 193 / 200 * ρ) * (1 + 433 / 500 * ρ)) +
        1 / ((1 + 433 / 500 * ρ) * (1 + 707 / 1000 * ρ)) +
        1 / ((1 + 707 / 1000 * ρ) * (1 + 1 / 2 * ρ)) +
        1 / ((1 + 1 / 2 * ρ) * (1 + 129 / 500 * ρ)) +
        1 / (1 + 129 / 500 * ρ)) / 6) := hsum
    _ ≤ π * (1 / (1 + 158 / 125 * ρ)) := mul_le_mul_of_nonneg_left hrat hpi.le
    _ = π / (1 + 158 / 125 * ρ) := by ring

/-- Key trigonometric inequality for area uniqueness: for `θ ∈ (0, π/2]`, `H = 63/50 < c = 158/125`,
and any unit vector `(nx, ny, nz)` with `(nx, ny) ≠ (0, 0)`,
`H * sin θ < H * |ny * cos θ - nz * sin θ| + c * √(nx^2 + ny^2)`. -/
lemma area_trig_ineq {θ nx ny nz : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    (hunit : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) (hr_pos : 0 < nx ^ 2 + ny ^ 2) :
    (63 / 50 : ℝ) * Real.sin θ <
      (63 / 50 : ℝ) * |ny * Real.cos θ - nz * Real.sin θ| +
      (158 / 125 : ℝ) * √(nx ^ 2 + ny ^ 2) := by
  set r := √(nx ^ 2 + ny ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hr_pos
  have hr_sq : r ^ 2 = nx ^ 2 + ny ^ 2 := Real.sq_sqrt hr_pos.le
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
  have hny_le : |ny| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  by_cases hrs : Real.sin θ ≤ r
  · have h1 : (63 / 50 : ℝ) * Real.sin θ < (158 / 125 : ℝ) * r := by nlinarith
    have h2 : 0 ≤ (63 / 50 : ℝ) * |ny * Real.cos θ - nz * Real.sin θ| := by positivity
    linarith
  · push Not at hrs
    have hnz_sq : nz ^ 2 = 1 - r ^ 2 := by linarith
    have hnz_abs : |nz| = √(1 - r ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, hnz_sq]
    have h1mr : 0 ≤ 1 - r ^ 2 := by nlinarith [Real.sin_le_one θ]
    have htri : |nz| * Real.sin θ - |ny| * Real.cos θ ≤ |ny * Real.cos θ - nz * Real.sin θ| := by
      have hsub := abs_sub_abs_le_abs_sub (nz * Real.sin θ) (ny * Real.cos θ)
      rw [abs_mul, abs_mul, abs_of_pos hsin, abs_of_nonneg hcos, abs_sub_comm] at hsub
      exact hsub
    -- On 0 < r < sin θ, show (63/50) * √(1 - r^2) * sin θ + (158/125 - 63/50 * cos θ) * r > 63/50 * sin θ
    -- Equivalently: (158/125 - 63/50 * cos θ) * r > 63/50 * sin θ * (1 - √(1 - r^2))
    -- Note 1 - √(1 - r^2) = r^2 / (1 + √(1 - r^2)) ≤ r^2 / (1 + cos θ) since r < sin θ ⇒ √(1-r^2) > cos θ!
    have hrt_gt : Real.cos θ < √(1 - r ^ 2) := by
      have hsq : Real.cos θ ^ 2 < 1 - r ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_lt_sq' (by linarith) hrs]
      exact (Real.lt_sqrt hcos).mpr hsq
    have h1_sub : 1 - √(1 - r ^ 2) < r ^ 2 / (1 + Real.cos θ) := by
      have hden1 : 0 < 1 + √(1 - r ^ 2) := by positivity
      have hden2 : 0 < 1 + Real.cos θ := by linarith
      have hid : 1 - √(1 - r ^ 2) = r ^ 2 / (1 + √(1 - r ^ 2)) := by
        rw [eq_div_iff hden1.ne']
        have hsq := Real.sq_sqrt h1mr
        nlinarith
      rw [hid]
      exact div_lt_div_of_pos_left (by positivity) hden2 (by linarith)
    have hstep : (63 / 50 : ℝ) * Real.sin θ * (1 - √(1 - r ^ 2)) <
        (63 / 50 : ℝ) * Real.sin θ * (r ^ 2 / (1 + Real.cos θ)) := by
      exact mul_lt_mul_of_pos_left h1_sub (by positivity)
    have hstep2 : (63 / 50 : ℝ) * Real.sin θ * (r ^ 2 / (1 + Real.cos θ)) ≤
        (63 / 50 : ℝ) * (1 - Real.cos θ) * r := by
      have hden2 : 0 < 1 + Real.cos θ := by linarith
      have hsin_sq : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
        have := Real.sin_sq_add_cos_sq θ; nlinarith
      have hrr : Real.sin θ * r ^ 2 ≤ Real.sin θ ^ 2 * r := by
        nlinarith [mul_pos hsin hr]
      calc (63 / 50 : ℝ) * Real.sin θ * (r ^ 2 / (1 + Real.cos θ))
          = (63 / 50 : ℝ) * (Real.sin θ * r ^ 2) / (1 + Real.cos θ) := by ring
        _ ≤ (63 / 50 : ℝ) * (Real.sin θ ^ 2 * r) / (1 + Real.cos θ) := by
            gcongr
        _ = (63 / 50 : ℝ) * (1 - Real.cos θ) * r := by
            rw [hsin_sq]; field_simp [hden2.ne']
    have hcomb : (63 / 50 : ℝ) * Real.sin θ <
        (63 / 50 : ℝ) * (√(1 - r ^ 2) * Real.sin θ - r * Real.cos θ) + (158 / 125 : ℝ) * r := by
      nlinarith
    have hmono : √(1 - r ^ 2) * Real.sin θ - r * Real.cos θ ≤
        |ny * Real.cos θ - nz * Real.sin θ| := by
      rw [← hnz_abs]
      nlinarith
    nlinarith

/-- Derivative of `s(u) = u * √(2*t - (2*t - 1) * u^2)`. -/
noncomputable def sDeriv (t u : ℝ) : ℝ :=
  (2 * t - 2 * (2 * t - 1) * u ^ 2) / √(2 * t - (2 * t - 1) * u ^ 2)

lemma sRad_pos {t u : ℝ} (ht0 : 0 < t) (_ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < 2 * t - (2 * t - 1) * u ^ 2 := by
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu2_0 : 0 ≤ u ^ 2 := sq_nonneg u
  have hid : 2 * t - (2 * t - 1) * u ^ 2 = u ^ 2 + 2 * t * (1 - u ^ 2) := by ring
  rw [hid]
  by_cases h : u = 0
  · subst h; linarith
  · have hpos : 0 < u ^ 2 := sq_pos_of_ne_zero h
    linarith [mul_nonneg (by linarith : 0 ≤ 2 * t) (sub_nonneg.mpr hu2)]

lemma sDeriv_nonneg {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ sDeriv t u := by
  unfold sDeriv
  have hnum : 0 ≤ 2 * t - 2 * (2 * t - 1) * u ^ 2 := by
    have hid : 2 * t - 2 * (2 * t - 1) * u ^ 2 = 2 * t * (1 - u ^ 2) + 2 * (1 - t) * u ^ 2 := by ring
    rw [hid]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    positivity
  exact div_nonneg hnum (Real.sqrt_nonneg _)

lemma hasDerivAt_sCurve {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasDerivAt (fun x => x * √(2 * t - (2 * t - 1) * x ^ 2)) (sDeriv t u) u := by
  have hrad := sRad_pos ht0 ht1 hu0 hu1
  have h1 : HasDerivAt (fun x : ℝ => 2 * t - (2 * t - 1) * x ^ 2) (-(2 * (2 * t - 1) * u)) u := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have h2 := (hp.const_mul (2 * t - 1)).const_sub (2 * t)
    exact h2.congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun x : ℝ => √(2 * t - (2 * t - 1) * x ^ 2))
      (-(2 * (2 * t - 1) * u) / (2 * √(2 * t - (2 * t - 1) * u ^ 2))) u :=
    h1.sqrt hrad.ne'
  have hmul := (hasDerivAt_id u).mul hsqrt
  refine hmul.congr_deriv ?_
  unfold sDeriv
  have hsq : √(2 * t - (2 * t - 1) * u ^ 2) ^ 2 = 2 * t - (2 * t - 1) * u ^ 2 :=
    Real.sq_sqrt hrad.le
  have hrt0 : √(2 * t - (2 * t - 1) * u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  simp only [id_eq]
  field_simp [hrt0]
  nlinarith

noncomputable def sFn (t u : ℝ) : ℝ := u * √(2 * t - (2 * t - 1) * u ^ 2)

lemma hasDerivAt_sFn {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasDerivAt (sFn t) (sDeriv t u) u := hasDerivAt_sCurve ht0 ht1 hu0 hu1

lemma integral_sDeriv {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ u in (0 : ℝ)..1, sDeriv t u = 1 := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => x * √(2 * t - (2 * t - 1) * x ^ 2)) (sDeriv t u) u := by
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    exact hasDerivAt_sCurve ht0 ht1 hu.1 hu.2
  have hint : IntervalIntegrable (sDeriv t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    unfold sDeriv
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    exact (Real.sqrt_pos.mpr (sRad_pos ht0 ht1 hu.1 hu.2)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : 2 * t - (2 * t - 1) * (1 : ℝ) ^ 2 = 1 := by ring
  rw [h1]
  simp

/-- Key rationalized harmonic-mean integral identity:
`∫_0^1 4*u*sDeriv t u / (sDeriv t u + 2*u) du = 2 - ∫_0^1 2 / (1 + 2*y + (1 - 2*t)*y^2) dy`. -/
lemma harmonic_mean_integral_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ u in (0 : ℝ)..1, (4 * u * sDeriv t u) / (sDeriv t u + 2 * u) =
      1 - 4 * t * ∫ w in (0 : ℝ)..(1 / 2), w ^ 2 / (1 - 2 * t * w ^ 2) := by
  set c : ℝ := 1 - 2 * t
  -- Step 1: Change of variables u = √(2*t) * y / √(1 - c*y^2) for y ∈ [0, 1]
  let φ : ℝ → ℝ := fun y => √(2 * t) * y / √(1 - c * y ^ 2)
  let φ' : ℝ → ℝ := fun y => √(2 * t) / (√(1 - c * y ^ 2)) ^ 3
  have hQpos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < 1 - c * y ^ 2 := by
    intro y hy
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hy2_0 : 0 ≤ y ^ 2 := sq_nonneg y
    have hid : 1 - c * y ^ 2 = (1 - y ^ 2) + 2 * t * y ^ 2 := by simp [c]; ring
    rw [hid]
    by_cases h : y = 0
    · subst h; norm_num
    · have : 0 < y ^ 2 := sq_pos_of_ne_zero h; linarith [mul_pos (by linarith : 0 < 2 * t) this]
  have hPpos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < 1 + 2 * y + c * y ^ 2 := by
    intro y hy
    have hid : 1 + 2 * y + c * y ^ 2 = (1 + y) ^ 2 - 2 * t * y ^ 2 := by simp [c]; ring
    rw [hid]
    nlinarith [hy.1, hy.2]
  have hφ_deriv : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' y) y := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    have hq := hQpos y hy
    have hq_rt := (Real.sqrt_pos.mpr hq).ne'
    have hnum : HasDerivAt (fun x => √(2 * t) * x) (√(2 * t)) y := by
      simpa using (hasDerivAt_id y).const_mul (√(2 * t))
    have hden_in : HasDerivAt (fun x : ℝ => 1 - c * x ^ 2) (-(2 * c * y)) y := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      exact ((hp.const_mul c).const_sub 1).congr_deriv (by ring)
    have hden := hden_in.sqrt hq.ne'
    have hdiv := hnum.div hden hq_rt
    refine hdiv.congr_deriv ?_
    simp only [φ']
    have hsq : √(1 - c * y ^ 2) ^ 2 = 1 - c * y ^ 2 := Real.sq_sqrt hq.le
    field_simp [hq_rt]
    nlinarith
  have hφ_0 : φ 0 = 0 := by simp [φ]
  have hφ_1 : φ 1 = 1 := by
    simp only [φ, one_pow, mul_one]
    have h1c : 1 - c = 2 * t := by simp [c]
    rw [h1c, div_self (Real.sqrt_pos.mpr (by linarith)).ne']
  have hφ_mem : ∀ y ∈ Icc (0 : ℝ) 1, φ y ∈ Icc (0 : ℝ) 1 := by
    intro y hy
    have hq := hQpos y hy
    constructor
    · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hy.1) (Real.sqrt_nonneg _)
    · rw [div_le_one (Real.sqrt_pos.mpr hq)]
      rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hy.1)]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have : 1 - c * y ^ 2 - 2 * t * y ^ 2 = 1 - y ^ 2 := by simp [c]; ring
      nlinarith [hy.1, hy.2]
  have hf_cont : ContinuousOn (fun u => (4 * u * sDeriv t u) / (sDeriv t u + 2 * u)) (Icc 0 1) := by
    have hsd : ContinuousOn (sDeriv t) (Icc 0 1) := by
      unfold sDeriv
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      intro u hu; exact (Real.sqrt_pos.mpr (sRad_pos ht0 ht1 hu.1 hu.2)).ne'
    refine ContinuousOn.div (by fun_prop) (hsd.add (by fun_prop)) ?_
    intro u hu
    have h1 := sDeriv_nonneg ht0 ht1 hu.1 hu.2
    by_cases hu0 : u = 0
    · subst hu0
      have hs0 : 0 < sDeriv t 0 := by
        unfold sDeriv; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, sub_zero]
        exact div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
      linarith
    · have : 0 < 2 * u := by linarith [lt_of_le_of_ne hu.1 (Ne.symm hu0)]
      linarith
  have hφ'_cont : ContinuousOn φ' (uIcc 0 1) := by
    rw [uIcc_of_le (by norm_num)]
    refine ContinuousOn.div continuousOn_const ((ContinuousOn.sqrt (by fun_prop)).pow 3) ?_
    intro y hy; exact pow_ne_zero 3 (Real.sqrt_pos.mpr (hQpos y hy)).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (g := fun u => (4 * u * sDeriv t u) / (sDeriv t u + 2 * u))
    (f := φ) (f' := φ') hφ_deriv hφ'_cont
    (by
      rw [uIcc_of_le (by norm_num)]
      have himg : φ '' Icc 0 1 ⊆ Icc 0 1 := by
        rintro _ ⟨y, hy, rfl⟩; exact hφ_mem y hy
      exact hf_cont.mono himg)
  rw [hφ_0, hφ_1] at hsub
  simp only [Function.comp_apply] at hsub
  rw [← hsub]
  -- Simplify integrand at u = φ y!
  have hpoint : ∀ y ∈ Icc (0 : ℝ) 1,
      (4 * φ y * sDeriv t (φ y)) / (sDeriv t (φ y) + 2 * φ y) * φ' y =
      (8 * t * y) / (1 - c * y ^ 2) ^ 2 -
      (2 / (1 + 2 * y + c * y ^ 2) + 2 / (1 - c * y ^ 2) + (4 * y - 4) / (1 - c * y ^ 2) ^ 2) := by
    intro y hy
    have hq := hQpos y hy
    have hp := hPpos y hy
    have hq_rt := Real.sqrt_pos.mpr hq
    have h2t_rt := Real.sqrt_pos.mpr (show 0 < 2 * t by linarith)
    have hsq_q : √(1 - c * y ^ 2) ^ 2 = 1 - c * y ^ 2 := Real.sq_sqrt hq.le
    have hsq_2t : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
    -- Compute rad(φ y) = √(2*t) / √(1 - c*y^2)
    have hrad_val : 2 * t - (2 * t - 1) * (φ y) ^ 2 = (2 * t) / (1 - c * y ^ 2) := by
      simp only [φ, div_pow, mul_pow, hsq_2t, hsq_q]
      have hcc : 2 * t - 1 = -c := by simp [c]
      rw [hcc]; field_simp [hq.ne']; ring
    have hrad_rt : √(2 * t - (2 * t - 1) * (φ y) ^ 2) = √(2 * t) / √(1 - c * y ^ 2) := by
      rw [hrad_val, Real.sqrt_div (by linarith)]
    have hsd_val : sDeriv t (φ y) = √(2 * t) * (1 + c * y ^ 2) / √(1 - c * y ^ 2) := by
      unfold sDeriv
      rw [hrad_rt]
      simp only [φ, div_pow, mul_pow, hsq_2t, hsq_q]
      have hcc : 2 * t - 1 = -c := by simp [c]
      rw [hcc]
      field_simp [hq.ne', hq_rt.ne', h2t_rt.ne']
      rw [hsq_2t, hsq_q]; ring
    have hsum_val : sDeriv t (φ y) + 2 * φ y =
        √(2 * t) * (1 + 2 * y + c * y ^ 2) / √(1 - c * y ^ 2) := by
      rw [hsd_val]; simp only [φ]; ring
    have hsum_ne : sDeriv t (φ y) + 2 * φ y ≠ 0 := by
      rw [hsum_val]; positivity
    rw [hsum_val, hsd_val]
    simp only [φ, φ']
    have h1c : 1 - c = 2 * t := by simp [c]
    have hq4 : √(1 - c * y ^ 2) ^ 4 = (1 - c * y ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq_q]
    have hlhs : 4 * (√(2 * t) * y / √(1 - c * y ^ 2)) *
        (√(2 * t) * (1 + c * y ^ 2) / √(1 - c * y ^ 2)) /
        (√(2 * t) * (1 + 2 * y + c * y ^ 2) / √(1 - c * y ^ 2)) *
        (√(2 * t) / √(1 - c * y ^ 2) ^ 3) =
        8 * t * y * (1 + c * y ^ 2) / ((1 + 2 * y + c * y ^ 2) * (1 - c * y ^ 2) ^ 2) := by
      have : 4 * (√(2 * t) * y / √(1 - c * y ^ 2)) *
          (√(2 * t) * (1 + c * y ^ 2) / √(1 - c * y ^ 2)) /
          (√(2 * t) * (1 + 2 * y + c * y ^ 2) / √(1 - c * y ^ 2)) *
          (√(2 * t) / √(1 - c * y ^ 2) ^ 3) =
          4 * √(2 * t) ^ 2 * y * (1 + c * y ^ 2) /
            ((1 + 2 * y + c * y ^ 2) * √(1 - c * y ^ 2) ^ 4) := by
        field_simp [hq_rt.ne', h2t_rt.ne', hp.ne']
      rw [this, hsq_2t, hq4]; ring
    rw [hlhs]
    set P : ℝ := 1 + 2 * y + c * y ^ 2
    set Q : ℝ := 1 - c * y ^ 2
    have hP0 : P ≠ 0 := hp.ne'
    have hQ0 : Q ≠ 0 := hq.ne'
    have hQ2 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ0
    have hden : P * Q ^ 2 ≠ 0 := mul_ne_zero hP0 hQ2
    apply mul_right_cancel₀ hden
    have hL : 8 * t * y * (1 + c * y ^ 2) / (P * Q ^ 2) * (P * Q ^ 2) = 8 * t * y * (1 + c * y ^ 2) :=
      div_mul_cancel₀ _ hden
    have hR : (8 * t * y / Q ^ 2 - (2 / P + 2 / Q + (4 * y - 4) / Q ^ 2)) * (P * Q ^ 2) =
        8 * t * y * P - (2 * Q ^ 2 + 2 * P * Q + (4 * y - 4) * P) := by
      have e1 : 8 * t * y / Q ^ 2 * (P * Q ^ 2) = 8 * t * y * P := by
        rw [show P * Q ^ 2 = Q ^ 2 * P by ring, ← mul_assoc, div_mul_cancel₀ _ hQ2]
      have e2 : 2 / P * (P * Q ^ 2) = 2 * Q ^ 2 := by
        rw [← mul_assoc, div_mul_cancel₀ _ hP0]
      have e3 : 2 / Q * (P * Q ^ 2) = 2 * P * Q := by
        rw [show P * Q ^ 2 = Q * (P * Q) by ring, ← mul_assoc, div_mul_cancel₀ _ hQ0]; ring
      have e4 : (4 * y - 4) / Q ^ 2 * (P * Q ^ 2) = (4 * y - 4) * P := by
        rw [show P * Q ^ 2 = Q ^ 2 * P by ring, ← mul_assoc, div_mul_cancel₀ _ hQ2]
      have hdist : (8 * t * y / Q ^ 2 - (2 / P + 2 / Q + (4 * y - 4) / Q ^ 2)) * (P * Q ^ 2) =
          8 * t * y / Q ^ 2 * (P * Q ^ 2) -
          (2 / P * (P * Q ^ 2) + 2 / Q * (P * Q ^ 2) + (4 * y - 4) / Q ^ 2 * (P * Q ^ 2)) := by
        ring
      rw [hdist, e1, e2, e3, e4]
    rw [hL, hR]
    simp only [P, Q, c]; ring
  have hint_all : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → IntervalIntegrable f volume 0 1 := by
    intro f hf; apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le (by norm_num)]
  have hcongr : ∫ y in (0 : ℝ)..1, (4 * φ y * sDeriv t (φ y)) / (sDeriv t (φ y) + 2 * φ y) * φ' y =
      ∫ y in (0 : ℝ)..1, ((8 * t * y) / (1 - c * y ^ 2) ^ 2 -
        (2 / (1 + 2 * y + c * y ^ 2) + (2 / (1 - c * y ^ 2) + (4 * y - 4) / (1 - c * y ^ 2) ^ 2))) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by norm_num)] at hy
    linarith [hpoint y hy]
  rw [hcongr]
  -- Evaluate the two exact antiderivatives!
  have hI1 : ∫ y in (0 : ℝ)..1, (8 * t * y) / (1 - c * y ^ 2) ^ 2 = 2 := by
    by_cases hc0 : c = 0
    · have ht_half : t = 1 / 2 := by simp [c] at hc0; linarith
      simp only [hc0, zero_mul, sub_zero, one_pow, div_one, ht_half]
      have hlin : (fun y : ℝ => 8 * (1 / 2) * y) = fun y => 4 * y := by ext y; ring
      rw [hlin, intervalIntegral.integral_const_mul]
      norm_num
    · let G1 : ℝ → ℝ := fun y => (4 * t / c) * (1 - c * y ^ 2)⁻¹
      have hd1 : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt G1 ((8 * t * y) / (1 - c * y ^ 2) ^ 2) y := by
        intro y hy
        rw [uIcc_of_le (by norm_num)] at hy
        have hq := hQpos y hy
        have h_in : HasDerivAt (fun x : ℝ => 1 - c * x ^ 2) (-(2 * c * y)) y := by
          have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
          exact ((hp.const_mul c).const_sub 1).congr_deriv (by ring)
        have h2 := (h_in.inv hq.ne').const_mul (4 * t / c)
        refine h2.congr_deriv ?_
        field_simp [hc0, hq.ne']; ring
      have hi1 : IntervalIntegrable (fun y => (8 * t * y) / (1 - c * y ^ 2) ^ 2) volume 0 1 :=
        hint_all _ (ContinuousOn.div (by fun_prop) ((by fun_prop : ContinuousOn (fun y => 1 - c * y ^ 2) _).pow 2)
          (fun y hy => pow_ne_zero 2 (hQpos y hy).ne'))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hi1]
      simp only [G1, one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, inv_one]
      have h1c : 1 - c = 2 * t := by simp [c]
      rw [h1c]; field_simp [hc0, ht0.ne']; simp [c]; ring
  have hI2 : ∫ y in (0 : ℝ)..1, (2 / (1 - c * y ^ 2) + (4 * y - 4) / (1 - c * y ^ 2) ^ 2) = 0 := by
    let G2 : ℝ → ℝ := fun y => (2 * y ^ 2 - 2 * y) / (1 - c * y ^ 2)
    have hd2 : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt G2 (2 / (1 - c * y ^ 2) + (4 * y - 4) / (1 - c * y ^ 2) ^ 2) y := by
      intro y hy
      rw [uIcc_of_le (by norm_num)] at hy
      have hq := hQpos y hy
      have hnum : HasDerivAt (fun x : ℝ => 2 * x ^ 2 - 2 * x) (4 * y - 2) y := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        exact ((hp.const_mul 2).sub ((hasDerivAt_id y).const_mul 2)).congr_deriv (by ring)
      have hden : HasDerivAt (fun x : ℝ => 1 - c * x ^ 2) (-(2 * c * y)) y := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        exact ((hp.const_mul c).const_sub 1).congr_deriv (by ring)
      have hdiv := hnum.div hden hq.ne'
      refine hdiv.congr_deriv ?_
      field_simp [hq.ne']; ring
    have hi2 : IntervalIntegrable
        (fun y => 2 / (1 - c * y ^ 2) + (4 * y - 4) / (1 - c * y ^ 2) ^ 2) volume 0 1 := by
      refine (hint_all _ (ContinuousOn.div continuousOn_const (by fun_prop)
        (fun y hy => (hQpos y hy).ne'))).add ?_
      exact hint_all _ (ContinuousOn.div (by fun_prop)
        ((by fun_prop : ContinuousOn (fun y => 1 - c * y ^ 2) _).pow 2)
        (fun y hy => pow_ne_zero 2 (hQpos y hy).ne'))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hi2]
    simp [G2]
  have hi_1 : IntervalIntegrable (fun y => (8 * t * y) / (1 - c * y ^ 2) ^ 2) volume 0 1 :=
    hint_all _ (ContinuousOn.div (by fun_prop)
      ((by fun_prop : ContinuousOn (fun y => 1 - c * y ^ 2) _).pow 2)
      (fun y hy => pow_ne_zero 2 (hQpos y hy).ne'))
  have hi_P : IntervalIntegrable (fun y => 2 / (1 + 2 * y + c * y ^ 2)) volume 0 1 :=
    hint_all _ (ContinuousOn.div continuousOn_const (by fun_prop) (fun y hy => (hPpos y hy).ne'))
  have hi_2 : IntervalIntegrable
      (fun y => 2 / (1 - c * y ^ 2) + (4 * y - 4) / (1 - c * y ^ 2) ^ 2) volume 0 1 :=
    (hint_all _ (ContinuousOn.div continuousOn_const (by fun_prop) (fun y hy => (hQpos y hy).ne'))).add
      (hint_all _ (ContinuousOn.div (by fun_prop)
        ((by fun_prop : ContinuousOn (fun y => 1 - c * y ^ 2) _).pow 2)
        (fun y hy => pow_ne_zero 2 (hQpos y hy).ne')))
  rw [intervalIntegral.integral_sub hi_1 (hi_P.add hi_2),
      intervalIntegral.integral_add hi_P hi_2, hI1, hI2, add_zero]
  -- Now relate 2 - ∫_0^1 2/(1 + 2y + c y^2) dy to 1 - 4*t*∫_0^{1/2} w^2 / (1 - 2*t*w^2) dw!
  -- Substitute w = y / (1 + y), dw = dy / (1 + y)^2!
  have hbase : ∫ y in (0 : ℝ)..1, 2 / (1 + y) ^ 2 = 1 := by
    let Gb : ℝ → ℝ := fun y => -2 / (1 + y)
    have hdb : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt Gb (2 / (1 + y) ^ 2) y := by
      intro y hy
      rw [uIcc_of_le (by norm_num)] at hy
      have hpos : (1 + y) ≠ 0 := by linarith [hy.1]
      have h := ((hasDerivAt_id y).const_add 1).inv hpos
      have h2 := h.const_mul (-2)
      refine h2.congr_deriv ?_
      simp only [id_eq]; field_simp [hpos]
    have hib : IntervalIntegrable (fun y => 2 / (1 + y) ^ 2) volume 0 1 :=
      hint_all _ (ContinuousOn.div continuousOn_const (by fun_prop)
        (fun y hy => pow_ne_zero 2 (by linarith [hy.1])))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdb hib]
    norm_num [Gb]
  have hib : IntervalIntegrable (fun y => 2 / (1 + y) ^ 2) volume 0 1 :=
    hint_all _ (ContinuousOn.div continuousOn_const (by fun_prop)
      (fun y hy => pow_ne_zero 2 (by linarith [hy.1])))
  have hsub2 : 2 - ∫ y in (0 : ℝ)..1, 2 / (1 + 2 * y + c * y ^ 2) =
      1 - ∫ y in (0 : ℝ)..1, (2 / (1 + 2 * y + c * y ^ 2) - 2 / (1 + y) ^ 2) := by
    rw [intervalIntegral.integral_sub hi_P hib, hbase]; ring
  rw [hsub2]
  congr 1
  -- Change of variable ψ(y) = y / (1 + y) on [0, 1] -> [0, 1/2]
  let ψ : ℝ → ℝ := fun y => y / (1 + y)
  let ψ' : ℝ → ℝ := fun y => 1 / (1 + y) ^ 2
  have hψ_deriv : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' y) y := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    have h1y : 1 + y ≠ 0 := by linarith [hy.1]
    have h := (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) h1y
    refine h.congr_deriv ?_
    simp only [ψ', id_eq]; field_simp [h1y]; ring
  have hψ'_cont : ContinuousOn ψ' (uIcc 0 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact ContinuousOn.div continuousOn_const (by fun_prop)
      (fun y hy => pow_ne_zero 2 (by linarith [hy.1]))
  have hw_cont : ContinuousOn (fun w => w ^ 2 / (1 - 2 * t * w ^ 2)) (Icc 0 (1 / 2)) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro w hw
    have hw2 : w ^ 2 ≤ 1 / 4 := by nlinarith [hw.1, hw.2]
    linarith [mul_le_mul_of_nonneg_left hw2 (show 0 ≤ 2 * t by linarith)]
  have hsubw := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (g := fun w => w ^ 2 / (1 - 2 * t * w ^ 2)) (f := ψ) (f' := ψ')
    hψ_deriv hψ'_cont (by
      rw [uIcc_of_le (by norm_num)]
      refine hw_cont.mono ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨div_nonneg hy.1 (by linarith [hy.1]), by
        rw [div_le_div_iff₀ (by linarith [hy.1]) (by norm_num)]; linarith [hy.2]⟩)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = 1 / 2 := by norm_num [ψ]
  rw [hψ0, hψ1] at hsubw
  simp only [Function.comp_apply] at hsubw
  rw [← hsubw, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le (by norm_num)] at hy
  have h1y : (1 + y) ≠ 0 := by linarith [hy.1]
  have hp := hPpos y hy
  have h12_eq : 1 - 2 * t * (y / (1 + y)) ^ 2 = (1 + 2 * y + c * y ^ 2) / (1 + y) ^ 2 := by
    simp only [c]; field_simp [h1y]; ring
  simp only [ψ, ψ']
  rw [h12_eq]
  have hden : (1 + 2 * y + c * y ^ 2) * (1 + y) ^ 2 ≠ 0 :=
    mul_ne_zero hp.ne' (pow_ne_zero 2 h1y)
  apply mul_right_cancel₀ hden
  have hL : (2 / (1 + 2 * y + c * y ^ 2) - 2 / (1 + y) ^ 2) *
      ((1 + 2 * y + c * y ^ 2) * (1 + y) ^ 2) =
      2 * (1 + y) ^ 2 - 2 * (1 + 2 * y + c * y ^ 2) := by
    set P : ℝ := 1 + 2 * y + c * y ^ 2
    set S : ℝ := (1 + y) ^ 2
    have hP0 : P ≠ 0 := hp.ne'
    have hS0 : S ≠ 0 := pow_ne_zero 2 h1y
    have hdist : (2 / P - 2 / S) * (P * S) = 2 / P * (P * S) - 2 / S * (P * S) := by ring
    rw [hdist, ← mul_assoc, div_mul_cancel₀ _ hP0,
      show P * S = S * P by ring, ← mul_assoc, div_mul_cancel₀ _ hS0]
  have hR : 4 * t * ((y / (1 + y)) ^ 2 / ((1 + 2 * y + c * y ^ 2) / (1 + y) ^ 2) * (1 / (1 + y) ^ 2)) *
      ((1 + 2 * y + c * y ^ 2) * (1 + y) ^ 2) = 4 * t * y ^ 2 := by
    set P : ℝ := 1 + 2 * y + c * y ^ 2
    set S : ℝ := (1 + y) ^ 2
    have hP0 : P ≠ 0 := hp.ne'
    have hS0 : S ≠ 0 := pow_ne_zero 2 h1y
    have hdiv : (y / (1 + y)) ^ 2 / (P / S) = y ^ 2 / P := by
      rw [div_pow, div_div_div_cancel_right₀ hS0]
    rw [hdiv]
    have hmul : 4 * t * (y ^ 2 / P * (1 / S)) * (P * S) =
        4 * t * ((y ^ 2 / P * P) * (1 / S * S)) := by ring
    rw [hmul, div_mul_cancel₀ _ hP0, div_mul_cancel₀ _ hS0, mul_one]
  rw [hL, hR]
  simp only [c]; ring

/-- Key 1D perimeter integral upper bound for all `t ∈ (0, 1]`. -/
lemma perim_integral_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ u in (0 : ℝ)..1,
      √(sDeriv t u ^ 2 * (1001 / 1000 : ℝ) ^ 2 +
        (2 * u) ^ 2 * (t * (1001 / 1000) + (1 - t) * (63 / 50)) ^ 2) <
      √((1001 / 1000 : ℝ) ^ 2 + (63 / 50 : ℝ) ^ 2) := by
  set a : ℝ := 1001 / 1000
  set H : ℝ := 63 / 50
  set q : ℝ := t * a + (1 - t) * H
  have ha0 : 0 < a := by norm_num [a]
  have hH0 : 0 < H := by norm_num [H]
  have hq0 : 0 < q := by
    have : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    positivity
  -- Step 1: Bound 4 * ∫_0^{1/2} w^2 / (1 - 2*t*w^2) dw ≤ 249 / 1000!
  have hW_bound : 4 * ∫ w in (0 : ℝ)..(1 / 2), w ^ 2 / (1 - 2 * t * w ^ 2) ≤ 249 / 1000 := by
    have hmono : ∫ w in (0 : ℝ)..(1 / 2), w ^ 2 / (1 - 2 * t * w ^ 2) ≤
        ∫ w in (0 : ℝ)..(1 / 2), (w ^ 2 + 2 * w ^ 4 + 4 * w ^ 6 + 16 * w ^ 8) := by
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (by norm_num)]
        refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
        intro w hw; have hw2 : w ^ 2 ≤ 1 / 4 := by nlinarith [hw.1, hw.2]
        linarith [mul_le_mul_of_nonneg_left hw2 (show 0 ≤ 2 * t by linarith)]
      · apply ContinuousOn.intervalIntegrable; fun_prop
      · intro w hw
        have hw2 : w ^ 2 ≤ 1 / 4 := by nlinarith [hw.1, hw.2]
        have hden1 : 0 < 1 - 2 * w ^ 2 := by linarith
        have hden2 : 0 < 1 - 2 * t * w ^ 2 := by
          have : 2 * t * w ^ 2 ≤ 2 * w ^ 2 := by nlinarith [sq_nonneg w]
          linarith
        have hle1 : w ^ 2 / (1 - 2 * t * w ^ 2) ≤ w ^ 2 / (1 - 2 * w ^ 2) := by
          apply div_le_div_of_nonneg_left (sq_nonneg w) hden1
          nlinarith [sq_nonneg w]
        have hle2 : w ^ 2 / (1 - 2 * w ^ 2) ≤ w ^ 2 + 2 * w ^ 4 + 4 * w ^ 6 + 16 * w ^ 8 := by
          rw [div_le_iff₀ hden1]
          have hdiff : (w ^ 2 + 2 * w ^ 4 + 4 * w ^ 6 + 16 * w ^ 8) * (1 - 2 * w ^ 2) - w ^ 2 =
              8 * w ^ 8 * (1 - 4 * w ^ 2) := by ring
          nlinarith [sq_nonneg (w ^ 4), hdiff]
        exact le_trans hle1 hle2
    have hpoly : ∫ w in (0 : ℝ)..(1 / 2), (w ^ 2 + 2 * w ^ 4 + 4 * w ^ 6 + 16 * w ^ 8) =
        (1 / 2 : ℝ) ^ 3 / 3 + 2 * (1 / 2 : ℝ) ^ 5 / 5 +
        4 * (1 / 2 : ℝ) ^ 7 / 7 + 16 * (1 / 2 : ℝ) ^ 9 / 9 := by
      let P : ℝ → ℝ := fun w => w ^ 3 / 3 + 2 * w ^ 5 / 5 + 4 * w ^ 7 / 7 + 16 * w ^ 9 / 9
      have hdP : ∀ w ∈ uIcc (0 : ℝ) (1 / 2),
          HasDerivAt P (w ^ 2 + 2 * w ^ 4 + 4 * w ^ 6 + 16 * w ^ 8) w := by
        intro w _
        have h3 := (hasDerivAt_pow 3 w).div_const 3
        have h5 := ((hasDerivAt_pow 5 w).const_mul 2).div_const 5
        have h7 := ((hasDerivAt_pow 7 w).const_mul 4).div_const 7
        have h9 := ((hasDerivAt_pow 9 w).const_mul 16).div_const 9
        exact (((h3.add h5).add h7).add h9).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdP
        (ContinuousOn.intervalIntegrable (by fun_prop))]
      simp [P]
    linarith [hmono, hpoly, show 4 * ((1 / 2 : ℝ) ^ 3 / 3 + 2 * (1 / 2 : ℝ) ^ 5 / 5 +
        4 * (1 / 2 : ℝ) ^ 7 / 7 + 16 * (1 / 2 : ℝ) ^ 9 / 9) ≤ 249 / 1000 by norm_num]
  -- Step 2: Weighted AM-GM / Cauchy-Schwarz with w(u) = (sDeriv t u + 2*u) / 2!
  -- Pointwise: √(A^2 + B^2) ≤ (A^2 + B^2) / (2 * M * w) + (M * w) / 2, where M = √(a^2 + H^2)!
  -- Even simpler: integrate (sDeriv^2 * a^2 + (2u)^2 * q^2) / ((sDeriv + 2u)/2) < a^2 + H^2!
  set M := √(a ^ 2 + H ^ 2)
  have hM0 : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_sq : M ^ 2 = a ^ 2 + H ^ 2 := Real.sq_sqrt (by positivity)
  have hpoint : ∀ u ∈ Icc (0 : ℝ) 1,
      √(sDeriv t u ^ 2 * a ^ 2 + (2 * u) ^ 2 * q ^ 2) ≤
        ((sDeriv t u ^ 2 * a ^ 2 + (2 * u) ^ 2 * q ^ 2) / (sDeriv t u + 2 * u)) / M +
        M * ((sDeriv t u + 2 * u) / 4) := by
    intro u hu
    have hw_pos : 0 < sDeriv t u + 2 * u := by
      have h1 := sDeriv_nonneg ht0 ht1 hu.1 hu.2
      by_cases hu0 : u = 0
      · subst hu0
        have : 0 < sDeriv t 0 := by
          unfold sDeriv; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, sub_zero]
          exact div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
        linarith
      · have : 0 < 2 * u := by linarith [lt_of_le_of_ne hu.1 (Ne.symm hu0)]
        linarith
    set X : ℝ := sDeriv t u ^ 2 * a ^ 2 + (2 * u) ^ 2 * q ^ 2
    set Y : ℝ := M * ((sDeriv t u + 2 * u) / 2)
    have hX : 0 ≤ X := by positivity
    have hY : 0 < Y := by positivity
    have hsq : 0 ≤ (√X - Y) ^ 2 := sq_nonneg _
    have hr : √X ^ 2 = X := Real.sq_sqrt hX
    have heq : (X / (sDeriv t u + 2 * u)) / M + M * ((sDeriv t u + 2 * u) / 4) =
        (X + Y ^ 2) / (2 * Y) := by
      simp only [Y]; field_simp [hw_pos.ne', hM0.ne']; ring
    rw [heq, le_div_iff₀ (by positivity)]
    nlinarith [hsq, hr]
  -- Algebraic identity: (x^2 a^2 + y^2 q^2) / (x + y) = a^2 x + q^2 y - (a^2 + q^2) * x*y / (x + y)
  have halg : ∀ u ∈ Icc (0 : ℝ) 1,
      (sDeriv t u ^ 2 * a ^ 2 + (2 * u) ^ 2 * q ^ 2) / (sDeriv t u + 2 * u) =
      a ^ 2 * sDeriv t u + q ^ 2 * (2 * u) -
      ((a ^ 2 + q ^ 2) / 2) * ((4 * u * sDeriv t u) / (sDeriv t u + 2 * u)) := by
    intro u hu
    have hw_pos : 0 < sDeriv t u + 2 * u := by
      have h1 := sDeriv_nonneg ht0 ht1 hu.1 hu.2
      by_cases hu0 : u = 0
      · subst hu0
        have : 0 < sDeriv t 0 := by
          unfold sDeriv; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, sub_zero]
          exact div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
        linarith
      · have : 0 < 2 * u := by linarith [lt_of_le_of_ne hu.1 (Ne.symm hu0)]
        linarith
    field_simp [hw_pos.ne']; ring
  -- Integrate hpoint over [0, 1]!
  have hsd_cont : ContinuousOn (sDeriv t) (Icc 0 1) := by
    unfold sDeriv
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro u hu; exact (Real.sqrt_pos.mpr (sRad_pos ht0 ht1 hu.1 hu.2)).ne'
  have hden_ne : ∀ u ∈ Icc (0 : ℝ) 1, sDeriv t u + 2 * u ≠ 0 := by
    intro u hu
    have h1 := sDeriv_nonneg ht0 ht1 hu.1 hu.2
    by_cases hu0 : u = 0
    · subst hu0
      have : 0 < sDeriv t 0 := by
        unfold sDeriv; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, sub_zero]
        exact div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
      linarith
    · have : 0 < 2 * u := by linarith [lt_of_le_of_ne hu.1 (Ne.symm hu0)]
      linarith
  have hint_lhs : IntervalIntegrable
      (fun u => √(sDeriv t u ^ 2 * a ^ 2 + (2 * u) ^ 2 * q ^ 2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
    exact ContinuousOn.sqrt ((hsd_cont.pow 2 |>.mul continuousOn_const).add (by fun_prop))
  have hint_hm : IntervalIntegrable
      (fun u => (4 * u * sDeriv t u) / (sDeriv t u + 2 * u)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
    exact ContinuousOn.div ((by fun_prop : ContinuousOn (fun u : ℝ => 4 * u) (Icc 0 1)).mul hsd_cont)
      (hsd_cont.add (by fun_prop)) hden_ne
  have hint_sd : IntervalIntegrable (sDeriv t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]; exact hsd_cont
  have hint_2u : IntervalIntegrable (fun u : ℝ => 2 * u) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; fun_prop
  have hint_frac : IntervalIntegrable
      (fun u => (sDeriv t u ^ 2 * a ^ 2 + (2 * u) ^ 2 * q ^ 2) / (sDeriv t u + 2 * u)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
    exact ContinuousOn.div ((hsd_cont.pow 2 |>.mul continuousOn_const).add (by fun_prop))
      (hsd_cont.add (by fun_prop)) hden_ne
  have hint_rhs : IntervalIntegrable
      (fun u => ((sDeriv t u ^ 2 * a ^ 2 + (2 * u) ^ 2 * q ^ 2) / (sDeriv t u + 2 * u)) / M +
        M * ((sDeriv t u + 2 * u) / 4)) volume 0 1 :=
    (hint_frac.div_const M).add (((hint_sd.add hint_2u).div_const 4).const_mul M)
  have hle_int := intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs hpoint
  have h2u_int : ∫ u in (0 : ℝ)..1, (2 * u) = 1 := by
    rw [intervalIntegral.integral_const_mul]; norm_num
  have hfrac_eval : ∫ u in (0 : ℝ)..1,
      (sDeriv t u ^ 2 * a ^ 2 + (2 * u) ^ 2 * q ^ 2) / (sDeriv t u + 2 * u) =
      a ^ 2 + q ^ 2 - ((a ^ 2 + q ^ 2) / 2) *
        (1 - 4 * t * ∫ w in (0 : ℝ)..(1 / 2), w ^ 2 / (1 - 2 * t * w ^ 2)) := by
    have hcg : ∫ u in (0 : ℝ)..1,
        (sDeriv t u ^ 2 * a ^ 2 + (2 * u) ^ 2 * q ^ 2) / (sDeriv t u + 2 * u) =
        ∫ u in (0 : ℝ)..1, (a ^ 2 * sDeriv t u + q ^ 2 * (2 * u) -
          ((a ^ 2 + q ^ 2) / 2) * ((4 * u * sDeriv t u) / (sDeriv t u + 2 * u))) :=
      intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; exact halg u hu
    rw [hcg, intervalIntegral.integral_sub ((hint_sd.const_mul _).add (hint_2u.const_mul _)) (hint_hm.const_mul _),
        intervalIntegral.integral_add (hint_sd.const_mul _) (hint_2u.const_mul _),
        intervalIntegral.integral_const_mul (a ^ 2),
        intervalIntegral.integral_const_mul (q ^ 2),
        intervalIntegral.integral_const_mul ((a ^ 2 + q ^ 2) / 2),
        integral_sDeriv ht0 ht1, h2u_int,
        harmonic_mean_integral_eq ht0 ht1]
    ring
  have hrhs_eval : ∫ u in (0 : ℝ)..1,
      (((sDeriv t u ^ 2 * a ^ 2 + (2 * u) ^ 2 * q ^ 2) / (sDeriv t u + 2 * u)) / M +
        M * ((sDeriv t u + 2 * u) / 4)) =
      (a ^ 2 + q ^ 2 - ((a ^ 2 + q ^ 2) / 2) *
        (1 - 4 * t * ∫ w in (0 : ℝ)..(1 / 2), w ^ 2 / (1 - 2 * t * w ^ 2))) / M + M / 2 := by
    rw [intervalIntegral.integral_add (hint_frac.div_const M) (((hint_sd.add hint_2u).div_const 4).const_mul M),
        intervalIntegral.integral_div, hfrac_eval,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
        intervalIntegral.integral_add hint_sd hint_2u, integral_sDeriv ht0 ht1, h2u_int]
    ring
  rw [hrhs_eval] at hle_int
  -- Finally show (a^2 + q^2 - ((a^2 + q^2)/2)*(1 - 4*t*W)) / M + M / 2 < M!
  -- Equivalently: (a^2 + q^2) * (1 + 4*t*W) < M^2 = a^2 + H^2!
  set W := ∫ w in (0 : ℝ)..(1 / 2), w ^ 2 / (1 - 2 * t * w ^ 2)
  have hstrict : (a ^ 2 + q ^ 2) * (1 + 4 * t * W) < a ^ 2 + H ^ 2 := by
    have h1 : (a ^ 2 + q ^ 2) * (1 + 4 * t * W) ≤
        (a ^ 2 + q ^ 2) * (1 + (249 / 1000 : ℝ) * t) := by
      have hmul : 4 * t * W ≤ (249 / 1000 : ℝ) * t := by
        have := mul_le_mul_of_nonneg_right hW_bound ht0.le
        linarith
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (a ^ 2 + q ^ 2) * (1 + (249 / 1000 : ℝ) * t) < a ^ 2 + H ^ 2 := by
      have hdiff : (a ^ 2 + H ^ 2) - (a ^ 2 + q ^ 2) * (1 + (249 / 1000 : ℝ) * t) =
          t * ((H - a) * (H + q) - (249 / 1000 : ℝ) * (a ^ 2 + q ^ 2)) := by
        simp only [q]; ring
      have hqa : a ≤ q := by simp only [q, a, H]; nlinarith
      have hqH : q ≤ H := by simp only [q, a, H]; nlinarith
      have hquad : 0 < (H - a) * (H + q) - (249 / 1000 : ℝ) * (a ^ 2 + q ^ 2) := by
        have hid : (H - a) * (H + q) - (249 / 1000 : ℝ) * (a ^ 2 + q ^ 2) =
            (249 / 1000 : ℝ) * (q - a) * (H - q) +
            ((249 / 1000 : ℝ) * (H + a) - (H - a)) * (H - q) +
            ((H - a) * (2 * H) - (249 / 1000 : ℝ) * (a ^ 2 + H ^ 2)) := by ring
        rw [hid]
        have h1' : (0 : ℝ) < (H - a) * (2 * H) - (249 / 1000) * (a ^ 2 + H ^ 2) := by
          simp only [a, H]; norm_num
        have h2' : (0 : ℝ) < (249 / 1000) * (H + a) - (H - a) := by
          simp only [a, H]; norm_num
        have hqa0 : 0 ≤ q - a := sub_nonneg.mpr hqa
        have hqH0 : 0 ≤ H - q := sub_nonneg.mpr hqH
        have hp1 : 0 ≤ (249 / 1000 : ℝ) * (q - a) * (H - q) := by positivity
        have hp2 : 0 ≤ ((249 / 1000 : ℝ) * (H + a) - (H - a)) * (H - q) := mul_nonneg h2'.le hqH0
        linarith
      have hpos_t := mul_pos ht0 hquad
      linarith
    exact lt_of_le_of_lt h1 h2
  have hfin : (a ^ 2 + q ^ 2 - ((a ^ 2 + q ^ 2) / 2) * (1 - 4 * t * W)) / M + M / 2 < M := by
    have hnum : a ^ 2 + q ^ 2 - ((a ^ 2 + q ^ 2) / 2) * (1 - 4 * t * W) =
        (a ^ 2 + q ^ 2) * (1 + 4 * t * W) / 2 := by ring
    rw [hnum]
    have hlt2 : (a ^ 2 + q ^ 2) * (1 + 4 * t * W) / 2 / M < M / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (a ^ 2 + q ^ 2) * (1 + 4 * t * W) / 2 * 2 = (a ^ 2 + q ^ 2) * (1 + 4 * t * W) := by ring
      rw [this, show M * M = M ^ 2 by ring, hM_sq]
      exact hstrict
    linarith
  exact lt_of_le_of_lt hle_int hfin

/-! ### Section 3: The double cone over an ellipse `KCone θ` -/

abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

noncomputable def aParam : ℝ := 1001 / 1000
noncomputable def HParam : ℝ := 63 / 50

lemma aParam_pos : 0 < aParam := by norm_num [aParam]
lemma HParam_pos : 0 < HParam := by norm_num [HParam]

/-- Helper to construct vectors in `Space = EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def vec3 (x y z : ℝ) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp] lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

lemma inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial]
  ring

lemma norm_sq_vec3 (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3]; ring

lemma norm_vec3 (x y z : ℝ) : ‖vec3 x y z‖ = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec3 x y z)), norm_sq_vec3]

lemma inner_space_eq (u v : Space) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma norm_sq_space (u : Space) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_space_eq]; ring

/-- Standard right unit double cone `C₀ = {(u, v, w) : √(u^2 + v^2) + |w| ≤ 1}`. -/
def C0 : Set Space :=
  {p : Space | √(p 0 ^ 2 + p 1 ^ 2) + |p 2| ≤ 1}

lemma C0_neg_mem {p : Space} (hp : p ∈ C0) : -p ∈ C0 := by
  simp only [C0, mem_setOf_eq, PiLp.neg_apply, neg_sq, abs_neg]
  exact hp

lemma C0_convex : Convex ℝ C0 := by
  intro x hx y hy a b ha hb hab
  simp only [C0, mem_setOf_eq] at hx hy ⊢
  have h1 : √((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) ≤
      a * √(x 0 ^ 2 + x 1 ^ 2) + b * √(y 0 ^ 2 + y 1 ^ 2) := by
    have hsq : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 ≤
        (a * √(x 0 ^ 2 + x 1 ^ 2) + b * √(y 0 ^ 2 + y 1 ^ 2)) ^ 2 := by
      have hcs : x 0 * y 0 + x 1 * y 1 ≤ √(x 0 ^ 2 + x 1 ^ 2) * √(y 0 ^ 2 + y 1 ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        refine le_trans (le_abs_self _) ?_
        rw [← Real.sqrt_sq_eq_abs]
        apply Real.sqrt_le_sqrt
        nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0)]
      have hx2 := Real.sq_sqrt (show 0 ≤ x 0 ^ 2 + x 1 ^ 2 by positivity)
      have hy2 := Real.sq_sqrt (show 0 ≤ y 0 ^ 2 + y 1 ^ 2 by positivity)
      have hab0 : 0 ≤ 2 * a * b := by positivity
      have hmul : 2 * a * b * (x 0 * y 0 + x 1 * y 1) ≤
          2 * a * b * (√(x 0 ^ 2 + x 1 ^ 2) * √(y 0 ^ 2 + y 1 ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hab0
      have hL : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
          a ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + b ^ 2 * (y 0 ^ 2 + y 1 ^ 2) +
          2 * a * b * (x 0 * y 0 + x 1 * y 1) := by ring
      have hR : (a * √(x 0 ^ 2 + x 1 ^ 2) + b * √(y 0 ^ 2 + y 1 ^ 2)) ^ 2 =
          a ^ 2 * √(x 0 ^ 2 + x 1 ^ 2) ^ 2 + b ^ 2 * √(y 0 ^ 2 + y 1 ^ 2) ^ 2 +
          2 * a * b * (√(x 0 ^ 2 + x 1 ^ 2) * √(y 0 ^ 2 + y 1 ^ 2)) := by ring
      rw [hL, hR, hx2, hy2]
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have h2 : |a * x 2 + b * y 2| ≤ a * |x 2| + b * |y 2| := by
    calc |a * x 2 + b * y 2| ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
      _ = a * |x 2| + b * |y 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith

lemma C0_compact : IsCompact C0 := by
  have hcl : IsClosed C0 := by
    have hc : Continuous (fun p : Space => √(p 0 ^ 2 + p 1 ^ 2) + |p 2|) := by
      have h0 : Continuous (fun p : Space => p 0) := PiLp.continuous_apply 2 _ 0
      have h1 : Continuous (fun p : Space => p 1) := PiLp.continuous_apply 2 _ 1
      have h2 : Continuous (fun p : Space => p 2) := PiLp.continuous_apply 2 _ 2
      exact (Continuous.sqrt ((h0.pow 2).add (h1.pow 2))).add h2.abs
    exact isClosed_le hc continuous_const
  have hbd : Bornology.IsBounded C0 := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun p hp => ?_⟩
    simp only [C0, mem_setOf_eq] at hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_space]
      have hr : 0 ≤ √(p 0 ^ 2 + p 1 ^ 2) := Real.sqrt_nonneg _
      have ha : 0 ≤ |p 2| := abs_nonneg _
      have hr2 : √(p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
      have ha2 : |p 2| ^ 2 = p 2 ^ 2 := sq_abs _
      nlinarith [mul_nonneg hr ha]
    nlinarith [norm_nonneg p]
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

lemma C0_interior_nonempty : (interior C0).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 2), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro p hp
  rw [Metric.mem_ball, dist_zero_right] at hp
  simp only [C0, mem_setOf_eq]
  have h1 : √(p 0 ^ 2 + p 1 ^ 2) ≤ ‖p‖ := by
    rw [← Real.sqrt_sq (norm_nonneg p), norm_sq_space]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p 2)])
  have h2 : |p 2| ≤ ‖p‖ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg p), norm_sq_space]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)])
  linarith

/-- Linear map `T_θ(u, v, w) = (a * u, v + H * cos θ * w, -H * sin θ * w)`. -/
noncomputable def coneMap (θ : ℝ) : Space →ₗ[ℝ] Space where
  toFun p := vec3 (aParam * p 0) (p 1 + HParam * Real.cos θ * p 2) (-(HParam * Real.sin θ * p 2))
  map_add' p q := by
    ext i; fin_cases i <;> simp [vec3, PiLp.add_apply] <;> ring
  map_smul' c p := by
    ext i; fin_cases i <;> simp [vec3, PiLp.smul_apply] <;> ring

lemma coneMap_apply (θ : ℝ) (p : Space) :
    coneMap θ p = vec3 (aParam * p 0) (p 1 + HParam * Real.cos θ * p 2) (-(HParam * Real.sin θ * p 2)) := rfl

/-- Inverse of `coneMap θ` when `sin θ ≠ 0`. -/
noncomputable def coneMapInv (θ : ℝ) : Space →ₗ[ℝ] Space where
  toFun x :=
    let w := -x 2 / (HParam * Real.sin θ)
    vec3 (x 0 / aParam) (x 1 - HParam * Real.cos θ * w) w
  map_add' x y := by
    ext i; fin_cases i <;> simp [vec3, PiLp.add_apply] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [vec3, PiLp.smul_apply] <;> ring

noncomputable def coneEquiv (θ : ℝ) (hsin : Real.sin θ ≠ 0) : Space ≃ₗ[ℝ] Space :=
  LinearEquiv.ofLinear (coneMap θ) (coneMapInv θ)
    (by
      ext x i
      have hH : HParam * Real.sin θ ≠ 0 := mul_ne_zero HParam_pos.ne' hsin
      change (coneMap θ (coneMapInv θ x)) i = x i
      fin_cases i
      · simp [coneMap, coneMapInv, mul_div_cancel₀ _ aParam_pos.ne']
      · simp [coneMap, coneMapInv]
      · simp [coneMap, coneMapInv, mul_div_cancel₀ _ hH])
    (by
      ext p i
      have hH : HParam * Real.sin θ ≠ 0 := mul_ne_zero HParam_pos.ne' hsin
      change (coneMapInv θ (coneMap θ p)) i = p i
      fin_cases i
      · simp [coneMap, coneMapInv, mul_div_cancel_left₀ _ aParam_pos.ne']
      · simp only [coneMapInv, coneMap, LinearMap.coe_mk, AddHom.coe_mk]
        change (vec3 _ _ _) 1 = p 1
        rw [vec3_one, vec3_one, vec3_two]
        have hw : -(-(HParam * Real.sin θ * p 2)) / (HParam * Real.sin θ) = p 2 := by
          rw [neg_neg, mul_div_cancel_left₀ _ hH]
        rw [hw]; ring
      · simp only [coneMapInv, coneMap, LinearMap.coe_mk, AddHom.coe_mk]
        change (vec3 _ _ _) 2 = p 2
        rw [vec3_two, vec3_two, neg_neg, mul_div_cancel_left₀ _ hH])

/-- The convex solid `K_θ = T_θ(C₀)` for `θ ∈ (0, π / 2]`. -/
def KCone (θ : ℝ) : Set Space := coneMap θ '' C0

lemma KCone_compact (θ : ℝ) : IsCompact (KCone θ) :=
  C0_compact.image (coneMap θ).continuous_of_finiteDimensional

lemma KCone_convex (θ : ℝ) : Convex ℝ (KCone θ) :=
  C0_convex.linear_image (coneMap θ)

lemma KCone_interior_nonempty {θ : ℝ} (hsin : Real.sin θ ≠ 0) : (interior (KCone θ)).Nonempty := by
  let e := (coneEquiv θ hsin).toContinuousLinearEquiv.toHomeomorph
  have heq : KCone θ = e '' C0 := by
    ext x; simp [KCone, e, coneEquiv]
  rw [heq, ← e.image_interior]
  exact C0_interior_nonempty.image _

lemma KCone_neg_mem {θ : ℝ} {x : Space} (hx : x ∈ KCone θ) : -x ∈ KCone θ := by
  rcases hx with ⟨p, hp, rfl⟩
  exact ⟨-p, C0_neg_mem hp, by simp⟩

/-- Unit normal `e₃ = (0, 0, 1)` for plane `P = {z = 0}`. -/
noncomputable def normalP : Space := vec3 0 0 1

lemma norm_normalP : ‖normalP‖ = 1 := by
  rw [normalP, norm_vec3]; norm_num

noncomputable def planeP : Plane := mkPlane normalP norm_normalP 0

/-- Unit normal `(0, sin θ, cos θ)` for plane `Q_θ = {y sin θ + z cos θ = 0}`. -/
noncomputable def normalQ (θ : ℝ) : Space := vec3 0 (Real.sin θ) (Real.cos θ)

lemma norm_normalQ (θ : ℝ) : ‖normalQ θ‖ = 1 := by
  rw [normalQ, norm_vec3]
  have := Real.sin_sq_add_cos_sq θ
  have h1 : (0 : ℝ) ^ 2 + Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := by linarith
  rw [h1, Real.sqrt_one]

noncomputable def planeQ (θ : ℝ) : Plane := mkPlane (normalQ θ) (norm_normalQ θ) 0

lemma atAngle_planeP_planeQ {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π / 2) :
    AtAngle planeP (planeQ θ) θ := by
  apply atAngle_mkPlane
  rw [normalP, normalQ, inner_vec3]
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
  simp [abs_of_nonneg hcos]

/-! ### Section 4: Exact area uniqueness for `KCone θ` (`θ ∈ (0, π / 2]`) -/

/-- Linear map `Plane2 → Space` sending `(s, t) ↦ s • v₁ + t • v₂`. -/
noncomputable def span2Map (v₁ v₂ : Space) : Plane2 →ₗ[ℝ] Space where
  toFun p := p 0 • v₁ + p 1 • v₂
  map_add' p q := by simp [PiLp.add_apply, add_smul]; abel
  map_smul' c p := by simp [PiLp.smul_apply, smul_add, mul_smul]

lemma normDet_span2Map (v₁ v₂ : Space) :
    (span2Map v₁ v₂).normDet = √(‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - inner ℝ v₁ v₂ ^ 2) := by
  have hnonneg : 0 ≤ (span2Map v₁ v₂).normDet := LinearMap.normDet_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  congr 1
  have hgram := LinearMap.normDet_sq_eq_det_gram (span2Map v₁ v₂) (EuclideanSpace.basisFun (Fin 2) ℝ)
  have h0 : span2Map v₁ v₂ (EuclideanSpace.basisFun (Fin 2) ℝ 0) = v₁ := by
    simp [span2Map, EuclideanSpace.basisFun_apply]
  have h1 : span2Map v₁ v₂ (EuclideanSpace.basisFun (Fin 2) ℝ 1) = v₂ := by
    simp [span2Map, EuclideanSpace.basisFun_apply]
  rw [Matrix.det_fin_two] at hgram
  simp only [Matrix.gram_apply, h0, h1, real_inner_self_eq_norm_sq, RCLike.ofReal_real_eq_id, id_eq] at hgram
  rw [← real_inner_comm v₂ v₁] at hgram
  linarith [show inner ℝ v₁ v₂ * inner ℝ v₁ v₂ = inner ℝ v₁ v₂ ^ 2 by ring]

/-- Euclidean 2D Hausdorff measure of an affine image of a planar set `s ⊆ Plane2`. -/
lemma euclideanHausdorffMeasure_two_affine_image (v₀ : Space) (f : Plane2 →ₗ[ℝ] Space)
    (s : Set Plane2) :
    μHE[2] ((fun p => v₀ + f p) '' s) = ENNReal.ofReal f.normDet * volume s := by
  have heq : (fun p => v₀ + f p) '' s = (IsometryEquiv.vaddConst v₀) '' (f '' s) := by
    ext x
    simp only [mem_image, IsometryEquiv.vaddConst_apply, vadd_eq_add]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨f p, ⟨p, hp, rfl⟩, add_comm _ _⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, add_comm _ _⟩
  rw [heq, (IsometryEquiv.vaddConst v₀).isometry.euclideanHausdorffMeasure_image]
  have hrank : Module.finrank ℝ Plane2 = 2 := by simp [Plane2]
  have h := LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume f s
  rwa [hrank] at h

/-- Measure-preserving bridge between `Plane2` and `ℝ × ℝ`. -/
noncomputable def plane2EquivProd : Plane2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

lemma volume_preserving_plane2EquivProd :
    MeasurePreserving plane2EquivProd volume volume := by
  unfold plane2EquivProd
  exact (PiLp.volume_preserving_toLp (Fin 2)).symm.trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

lemma volume_plane2_preimage (s : Set (ℝ × ℝ)) :
    volume (plane2EquivProd ⁻¹' s) = volume s :=
  volume_preserving_plane2EquivProd.measure_preimage_equiv s

/-- Volume of the unit closed disk in `Plane2` is `π`. -/
lemma volume_unitDisk_plane2 :
    volume {p : Plane2 | ‖p‖ ≤ 1} = ENNReal.ofReal π := by
  have hset : {p : Plane2 | ‖p‖ ≤ 1} = Metric.closedBall (0 : Plane2) 1 := by
    ext p; simp [Metric.mem_closedBall, dist_zero_right]
  rw [hset, EuclideanSpace.volume_closedBall_fin_two]
  simp

/-- Fubini reduction from offset `t₀` to `0`: shifting the absolute-value center can only shrink area! -/
lemma volume_slice_shift_le (ρ t₀ : ℝ) (hρ : 0 ≤ ρ) :
    volume {p : ℝ × ℝ | √(p.1 ^ 2 + p.2 ^ 2) + ρ * |p.1 - t₀| ≤ 1} ≤
      volume {p : ℝ × ℝ | √(p.1 ^ 2 + p.2 ^ 2) + ρ * |p.1| ≤ 1} := by
  let S₁ : Set (ℝ × ℝ) := {p | √(p.1 ^ 2 + p.2 ^ 2) + ρ * |p.1 - t₀| ≤ 1}
  let S₀ : Set (ℝ × ℝ) := {p | √(p.1 ^ 2 + p.2 ^ 2) + ρ * |p.1| ≤ 1}
  have hcl₁ : IsClosed S₁ :=
    isClosed_le ((Continuous.sqrt ((continuous_fst.pow 2).add (continuous_snd.pow 2))).add
      (continuous_const.mul (continuous_fst.sub continuous_const).abs)) continuous_const
  have hcl₀ : IsClosed S₀ :=
    isClosed_le ((Continuous.sqrt ((continuous_fst.pow 2).add (continuous_snd.pow 2))).add
      (continuous_const.mul continuous_fst.abs)) continuous_const
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hcl₁.measurableSet,
      Measure.prod_apply_symm hcl₀.measurableSet]
  refine lintegral_mono fun v => ?_
  let A : Set ℝ := {u | √(u ^ 2 + v ^ 2) + ρ * |u - t₀| ≤ 1}
  let B : Set ℝ := {u | √(u ^ 2 + v ^ 2) + ρ * |u| ≤ 1}
  change volume A ≤ volume B
  by_cases hA : A.Nonempty
  · have hAbdd : BddAbove A ∧ BddBelow A := by
      constructor
      · refine ⟨1, fun u hu => ?_⟩
        have hu' : √(u ^ 2 + v ^ 2) + ρ * |u - t₀| ≤ 1 := hu
        have h1 : |u| ≤ √(u ^ 2 + v ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
        have h2 : 0 ≤ ρ * |u - t₀| := by positivity
        linarith [le_abs_self u]
      · refine ⟨-1, fun u hu => ?_⟩
        have hu' : √(u ^ 2 + v ^ 2) + ρ * |u - t₀| ≤ 1 := hu
        have h1 : |u| ≤ √(u ^ 2 + v ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
        have h2 : 0 ≤ ρ * |u - t₀| := by positivity
        linarith [neg_le_abs u]
    have hAcl : IsClosed A :=
      isClosed_le ((Continuous.sqrt ((continuous_id.pow 2).add continuous_const)).add
        (continuous_const.mul (continuous_id.sub continuous_const).abs)) continuous_const
    let u₁ : ℝ := sInf A
    let u₂ : ℝ := sSup A
    have hu₁ : u₁ ∈ A := hAcl.csInf_mem hA hAbdd.2
    have hu₂ : u₂ ∈ A := hAcl.csSup_mem hA hAbdd.1
    have hA_sub : A ⊆ Icc u₁ u₂ := fun u hu => ⟨csInf_le hAbdd.2 hu, le_csSup hAbdd.1 hu⟩
    have hmid_in : ∀ x ∈ Icc (-(u₂ - u₁) / 2) ((u₂ - u₁) / 2), x ∈ B := by
      intro x hx
      have hlen : 0 ≤ (u₂ - u₁) / 2 := by
        have : u₁ ≤ u₂ := csInf_le hAbdd.2 hu₂
        linarith
      -- Show |x| ≤ (u₂ - u₁) / 2, and (u₂ - u₁) / 2 ∈ B!
      have hx_abs : |x| ≤ (u₂ - u₁) / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hhalf_B : (u₂ - u₁) / 2 ∈ B := by
        simp only [B, mem_setOf_eq]
        simp only [A, mem_setOf_eq] at hu₁ hu₂
        have htri1 : √(((u₂ - u₁) / 2) ^ 2 + v ^ 2) ≤
            (√(u₂ ^ 2 + v ^ 2) + √(u₁ ^ 2 + v ^ 2)) / 2 := by
          have hcs : (-u₁) * u₂ + v * v ≤ √(u₁ ^ 2 + v ^ 2) * √(u₂ ^ 2 + v ^ 2) := by
            rw [← Real.sqrt_mul (by positivity)]
            refine le_trans (le_abs_self _) ?_
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((-u₁) * v - v * u₂)])
          have hsq1 := Real.sq_sqrt (show 0 ≤ u₁ ^ 2 + v ^ 2 by positivity)
          have hsq2 := Real.sq_sqrt (show 0 ≤ u₂ ^ 2 + v ^ 2 by positivity)
          exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        have htri2 : |(u₂ - u₁) / 2| ≤ (|u₂ - t₀| + |u₁ - t₀|) / 2 := by
          have hsub : (u₂ - u₁) / 2 = ((u₂ - t₀) - (u₁ - t₀)) / 2 := by ring
          rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_sub (u₂ - t₀) (u₁ - t₀)]
        nlinarith
      simp only [B, mem_setOf_eq] at hhalf_B ⊢
      have hsq_le : x ^ 2 ≤ ((u₂ - u₁) / 2) ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
      have hrt_le : √(x ^ 2 + v ^ 2) ≤ √(((u₂ - u₁) / 2) ^ 2 + v ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have habs_le : |x| ≤ |(u₂ - u₁) / 2| := by rwa [abs_of_nonneg hlen]
      nlinarith
    calc volume A ≤ volume (Icc u₁ u₂) := measure_mono hA_sub
      _ = ENNReal.ofReal (u₂ - u₁) := Real.volume_Icc
      _ = volume (Icc (-(u₂ - u₁) / 2) ((u₂ - u₁) / 2)) := by
          rw [Real.volume_Icc]; congr 1; ring
      _ ≤ volume B := measure_mono hmid_in
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, measure_empty]
    exact bot_le

/-- Polar integral upper bound on `volume {(u, v) : √(u^2 + v^2) + ρ * |u| ≤ 1}`. -/
lemma volume_polar_slice_le (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume {p : ℝ × ℝ | √(p.1 ^ 2 + p.2 ^ 2) + ρ * |p.1| ≤ 1} ≤
      ENNReal.ofReal (π / (1 + 158 / 125 * ρ)) := by
  let S : Set (ℝ × ℝ) := {p | √(p.1 ^ 2 + p.2 ^ 2) + ρ * |p.1| ≤ 1}
  have hS_meas : MeasurableSet S :=
    (isClosed_le ((Continuous.sqrt ((continuous_fst.pow 2).add (continuous_snd.pow 2))).add
      (continuous_const.mul continuous_fst.abs)) continuous_const).measurableSet
  -- Express volume S via polar coordinates!
  have hpol : volume S = ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 * S.indicator 1 (polarCoord.symm p) := by
    rw [← lintegral_indicator_one hS_meas, ← lintegral_comp_polarCoord_symm]
    rfl
  rw [hpol]
  -- Evaluate the polar integral over r ∈ (0, ∞), φ ∈ (-π, π)!
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod, setLIntegral_prod_symm]
  · -- For each φ ∈ (-π, π), the inner r-integral is ENNReal.ofReal ((1 + ρ * |cos φ|)⁻¹ ^ 2 / 2)!
    have hinner : ∀ φ ∈ Ioo (-π) π,
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S.indicator 1 (polarCoord.symm (r, φ)) =
        ENNReal.ofReal ((1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2) := by
      intro φ _
      set Rφ : ℝ := (1 + ρ * |Real.cos φ|)⁻¹
      have hRφ_pos : 0 < Rφ := inv_pos.mpr (by positivity)
      have hcond : ∀ r ∈ Ioi (0 : ℝ),
          polarCoord.symm (r, φ) ∈ S ↔ r ≤ Rφ := by
        intro r hr
        have hr0 : 0 < r := hr
        simp only [S, mem_setOf_eq, polarCoord_symm_apply]
        have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
          have := Real.sin_sq_add_cos_sq φ; nlinarith
        rw [hsq, Real.sqrt_sq hr0.le, abs_mul, abs_of_pos hr0]
        have hfac : r + ρ * (r * |Real.cos φ|) = r * (1 + ρ * |Real.cos φ|) := by ring
        rw [hfac, show Rφ = (1 + ρ * |Real.cos φ|)⁻¹ from rfl,
          le_inv_comm₀ hr0 (by positivity), inv_eq_one_div, le_div_iff₀ hr0]
        constructor <;> intro h <;> linarith
      have hcongr : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S.indicator 1 (polarCoord.symm (r, φ)) =
          ∫⁻ r in Ioc (0 : ℝ) Rφ, ENNReal.ofReal r := by
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun r => ?_
        by_cases hr0 : 0 < r
        · have hIoi : r ∈ Ioi (0 : ℝ) := hr0
          rw [indicator_of_mem hIoi]
          by_cases hr1 : r ≤ Rφ
          · have hmem : polarCoord.symm (r, φ) ∈ S := (hcond r hr0).mpr hr1
            have hIoc : r ∈ Ioc (0 : ℝ) Rφ := ⟨hr0, hr1⟩
            rw [indicator_of_mem hmem, indicator_of_mem hIoc]; simp
          · have hnmem : polarCoord.symm (r, φ) ∉ S := fun h => hr1 ((hcond r hr0).mp h)
            have hnIoc : r ∉ Ioc (0 : ℝ) Rφ := fun h => hr1 h.2
            rw [indicator_of_notMem hnmem, indicator_of_notMem hnIoc]; simp
        · have hnIoi : r ∉ Ioi (0 : ℝ) := hr0
          have hnIoc : r ∉ Ioc (0 : ℝ) Rφ := fun h => hr0 h.1
          rw [indicator_of_notMem hnIoi, indicator_of_notMem hnIoc]
      have hlint : ∫⁻ r in Ioc (0 : ℝ) Rφ, ENNReal.ofReal r = ENNReal.ofReal (∫ r in Ioc (0 : ℝ) Rφ, r) :=
        (ofReal_integral_eq_lintegral_ofReal
          (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hr.1.le)).symm
      rw [hcongr, hlint]
      congr 1
      rw [← intervalIntegral.integral_of_le hRφ_pos.le]
      simp [sq]
    have hstep : ∫⁻ φ in Ioo (-π) π,
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S.indicator 1 (polarCoord.symm (r, φ)) =
        ∫⁻ φ in Ioo (-π) π, ENNReal.ofReal ((1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2) :=
      setLIntegral_congr_fun measurableSet_Ioo hinner
    rw [hstep]
    have hcont : Continuous (fun φ : ℝ => (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2) := by
      refine (Continuous.inv₀ (by fun_prop) (fun φ => (show 0 < 1 + ρ * |Real.cos φ| by positivity).ne')).pow 2 |>.div_const 2
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun φ => by positivity)]
    have heq_int : ∫ φ in Ioo (-π) π, (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2 =
        2 * ∫ φ in (0 : ℝ)..(π / 2), (1 + ρ * Real.cos φ)⁻¹ ^ 2 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      -- Split [-π, π] into [-π, -π/2], [-π/2, 0], [0, π/2], [π/2, π], each equal to ∫_0^{π/2}!
      have hint_all : ∀ a b : ℝ, IntervalIntegrable (fun φ => (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2) volume a b :=
        fun a b => hcont.intervalIntegrable a b
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_all (-π) (-π / 2)) (hint_all (-π / 2) 0)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_all (-π) 0) (hint_all 0 (π / 2))
      have h3 := intervalIntegral.integral_add_adjacent_intervals (hint_all (-π) (π / 2)) (hint_all (π / 2) π)
      have hq1 : ∫ φ in (0 : ℝ)..(π / 2), (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2 =
          (∫ φ in (0 : ℝ)..(π / 2), (1 + ρ * Real.cos φ)⁻¹ ^ 2) / 2 := by
        rw [intervalIntegral.integral_div]
        congr 1
        refine intervalIntegral.integral_congr fun φ hφ => ?_
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
        rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)]
      have hq2 : ∫ φ in (-π / 2)..(0 : ℝ), (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2 =
          ∫ φ in (0 : ℝ)..(π / 2), (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2 := by
        have := intervalIntegral.integral_comp_neg (a := 0) (b := π / 2)
          (f := fun φ => (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2)
        simp only [neg_zero, Real.cos_neg] at this
        rw [show -(π / 2) = -π / 2 by ring] at this
        exact this.symm
      have hq3 : ∫ φ in (π / 2)..π, (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2 =
          ∫ φ in (0 : ℝ)..(π / 2), (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2 := by
        have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) (d := π)
          (f := fun φ => (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2)
        simp only [sub_zero, Real.cos_pi_sub, abs_neg] at this
        rw [show π - π / 2 = π / 2 by ring] at this
        exact this.symm
      have hq4 : ∫ φ in (-π)..(-π / 2), (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2 =
          ∫ φ in (π / 2)..π, (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2 := by
        have := intervalIntegral.integral_comp_neg (a := π / 2) (b := π)
          (f := fun φ => (1 + ρ * |Real.cos φ|)⁻¹ ^ 2 / 2)
        simp only [Real.cos_neg] at this
        rw [show -(π / 2) = -π / 2 by ring] at this
        exact this.symm
      linarith
    rw [heq_int]
    exact ENNReal.ofReal_le_ofReal (F_polar_bound hρ)
  · refine Measurable.aemeasurable ?_
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((measurable_const.indicator hS_meas).comp continuous_polarCoord_symm.measurable)

/-- Volume of the unit diamond `{(s, w) : |s| + |w| ≤ 1}` in `ℝ × ℝ` is `2`. -/
lemma volume_diamond_le :
    volume {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1} ≤ ENNReal.ofReal 2 := by
  let D : Set (ℝ × ℝ) := {p | |p.1| + |p.2| ≤ 1}
  have hDcl : IsClosed D := isClosed_le (continuous_fst.abs.add continuous_snd.abs) continuous_const
  rw [Measure.volume_eq_prod, Measure.prod_apply hDcl.measurableSet]
  have hinner : ∀ s : ℝ, volume (Prod.mk s ⁻¹' D) =
      if |s| ≤ 1 then ENNReal.ofReal (2 * (1 - |s|)) else 0 := by
    intro s
    by_cases hs : |s| ≤ 1
    · rw [if_pos hs]
      have hset : Prod.mk s ⁻¹' D = Icc (-(1 - |s|)) (1 - |s|) := by
        ext w; simp only [mem_preimage, D, mem_setOf_eq, mem_Icc]
        constructor
        · intro h; exact ⟨by linarith [neg_le_abs w], by linarith [le_abs_self w]⟩
        · intro h; linarith [abs_le.mpr h]
      rw [hset, Real.volume_Icc]; congr 1; ring
    · rw [if_neg hs]
      have hemp : Prod.mk s ⁻¹' D = ∅ := by
        ext w; simp only [mem_preimage, D, mem_setOf_eq, mem_empty_iff_false, iff_false]
        linarith [abs_nonneg w]
      rw [hemp, measure_empty]
  simp_rw [hinner]
  have hsplit : ∫⁻ s, (if |s| ≤ 1 then ENNReal.ofReal (2 * (1 - |s|)) else 0) =
      ∫⁻ s in Icc (-1 : ℝ) 1, ENNReal.ofReal (2 * (1 - |s|)) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : |s| ≤ 1
    · have hmem : s ∈ Icc (-1 : ℝ) 1 := abs_le.mp hs
      simp [hs, hmem]
    · have hnmem : s ∉ Icc (-1 : ℝ) 1 := fun h => hs (abs_le.mpr h)
      simp [hs, hnmem]
  rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal
    (by exact (continuous_const.mul (continuous_const.sub continuous_abs)).integrableOn_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
      change 0 ≤ 2 * (1 - |s|)
      have : |s| ≤ 1 := abs_le.mpr hs; linarith)]
  have hint : ∫ s in Icc (-1 : ℝ) 1, (2 * (1 - |s|)) = 2 := by
    have h1 : ∫ s in Ioc (-1 : ℝ) 1, (2 * (1 - |s|)) = ∫ s in (-1 : ℝ)..1, (2 * (1 - |s|)) :=
      (intervalIntegral.integral_of_le (μ := volume) (by norm_num)).symm
    rw [setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm, h1]
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (f := fun s : ℝ => 2 * (1 - |s|))
      ((continuous_const.mul (continuous_const.sub continuous_abs)).intervalIntegrable (-1) 0)
      ((continuous_const.mul (continuous_const.sub continuous_abs)).intervalIntegrable 0 1)
    rw [← hsp]
    have hL : ∫ s in (-1 : ℝ)..0, 2 * (1 - |s|) = 1 := by
      have hcg : ∫ s in (-1 : ℝ)..0, 2 * (1 - |s|) = ∫ s in (-1 : ℝ)..0, (2 + 2 * s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by norm_num)] at hs
        rw [abs_of_nonpos hs.2]; ring
      rw [hcg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => 2 * s + s ^ 2)
        (f' := fun s : ℝ => 2 + 2 * s) (a := -1) (b := 0)
        (fun s _ => by
          have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
          have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
          exact h1.add h2)
        ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      rw [hftc]; norm_num
    have hR : ∫ s in (0 : ℝ)..1, 2 * (1 - |s|) = 1 := by
      have hcg : ∫ s in (0 : ℝ)..1, 2 * (1 - |s|) = ∫ s in (0 : ℝ)..1, (2 - 2 * s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by norm_num)] at hs
        rw [abs_of_nonneg hs.1]; ring
      rw [hcg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => 2 * s - s ^ 2)
        (f' := fun s : ℝ => 2 - 2 * s) (a := 0) (b := 1)
        (fun s _ => by
          have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
          have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
          exact h1.sub h2)
        ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      rw [hftc]; norm_num
    linarith
  rw [hint]

/-- Exact Euclidean area of the horizontal slice `KCone θ ∩ planeP` is `aParam * π`. -/
lemma area_KCone_planeP {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    μHE[2] (slice (KCone θ) planeP) = ENNReal.ofReal (aParam * π) := by
  let f : Plane2 →ₗ[ℝ] Space := span2Map (vec3 aParam 0 0) (vec3 0 1 0)
  have hslice : slice (KCone θ) planeP = (fun p => (0 : Space) + f p) '' {p : Plane2 | ‖p‖ ≤ 1} := by
    ext x
    simp only [slice, KCone, mem_inter_iff, mem_image, SetLike.mem_coe, planeP, mem_mkPlane_iff,
      normalP, inner_space_eq, vec3_zero, vec3_one, vec3_two, zero_mul, one_mul, zero_add,
      zero_add, mem_setOf_eq]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      change inner ℝ normalP (coneMap θ p) = 0 at hz
      rw [normalP, inner_space_eq] at hz
      simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk, vec3_zero, vec3_one, vec3_two,
        zero_mul, one_mul, zero_add] at hz
      have hp2 : p 2 = 0 := by
        have hH : HParam * Real.sin θ ≠ 0 := mul_ne_zero HParam_pos.ne' hsin
        have hmul : HParam * Real.sin θ * p 2 = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hH
      refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1], ?_, ?_⟩
      · simp only [C0, mem_setOf_eq, hp2, abs_zero, add_zero] at hp
        have hnorm : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1]‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        rwa [hnorm]
      · ext i; fin_cases i
        · simp [f, span2Map, coneMap, vec3, hp2]; ring
        · simp [f, span2Map, coneMap, vec3, hp2]
        · simp [f, span2Map, coneMap, vec3, hp2]
    · rintro ⟨q, hq, rfl⟩
      have hnorm : √(q 0 ^ 2 + q 1 ^ 2) = ‖q‖ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      refine ⟨⟨vec3 (q 0) (q 1) 0, ?_, ?_⟩, ?_⟩
      · simp only [C0, mem_setOf_eq, vec3_zero, vec3_one, vec3_two, abs_zero, add_zero, hnorm]
        exact hq
      · ext i; fin_cases i
        · simp [f, span2Map, coneMap, vec3]; ring
        · simp [f, span2Map, coneMap, vec3]
        · simp [f, span2Map, coneMap, vec3]
      · change inner ℝ (vec3 0 0 1) (f q) = 0
        rw [inner_space_eq]; simp [f, span2Map, vec3]
  rw [hslice, euclideanHausdorffMeasure_two_affine_image, volume_unitDisk_plane2, normDet_span2Map]
  rw [norm_sq_vec3, norm_sq_vec3, inner_vec3]
  have hdet : √((aParam ^ 2 + 0 ^ 2 + 0 ^ 2) * (0 ^ 2 + 1 ^ 2 + 0 ^ 2) -
      (aParam * 0 + 0 * 1 + 0 * 0) ^ 2) = aParam := by
    have : (aParam ^ 2 + 0 ^ 2 + 0 ^ 2) * (0 ^ 2 + 1 ^ 2 + 0 ^ 2) -
        (aParam * 0 + 0 * 1 + 0 * 0) ^ 2 = aParam ^ 2 := by ring
    rw [this, Real.sqrt_sq aParam_pos.le]
  rw [hdet, ← ENNReal.ofReal_mul aParam_pos.le]

private lemma area_case_horiz {θ : ℝ} (hsin_pos : 0 < Real.sin θ)
    (n : Space) (hn : ‖n‖ = 1) (d : ℝ) (hHP : mkPlane n hn d ≠ planeP)
    (hn0 : n 0 = 0) (hn1 : n 1 = 0) (hn2_sq : n 2 ^ 2 = 1) :
    μHE[2] (slice (KCone θ) (mkPlane n hn d)) < ENNReal.ofReal (aParam * π) := by
  have hd0 : d ≠ 0 := by
    intro hd
    apply hHP
    rw [planeP, mkPlane_eq_iff]
    rcases sq_eq_one_iff.mp hn2_sq with h2 | h2
    · left; refine ⟨?_, hd⟩; ext i; fin_cases i <;> simp [normalP, vec3, hn0, hn1, h2]
    · right; refine ⟨?_, by linarith⟩; ext i; fin_cases i <;> simp [normalP, vec3, hn0, hn1, h2]
  have hn2 : n 2 ≠ 0 := by intro h; rw [h] at hn2_sq; norm_num at hn2_sq
  set C : ℝ := -(HParam * Real.sin θ * n 2)
  have hC0 : C ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero HParam_pos.ne' hsin_pos.ne') hn2)
  have hplane_eq : ∀ p : Space, inner ℝ n (coneMap θ p) = C * p 2 := by
    intro p; rw [inner_space_eq]; simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk,
      vec3_zero, vec3_one, vec3_two, hn0, hn1, zero_mul, zero_add, C]; ring
  set w₀ : ℝ := d / C
  have hw₀_ne : w₀ ≠ 0 := div_ne_zero hd0 hC0
  have hw₀_abs_pos : 0 < |w₀| := abs_pos.mpr hw₀_ne
  by_cases hw1 : 1 ≤ |w₀|
  · have hsub : slice (KCone θ) (mkPlane n hn d) ⊆ {coneMap θ (vec3 0 0 w₀)} := by
      rintro x ⟨⟨p, hp, rfl⟩, hx⟩
      rw [SetLike.mem_coe, mem_mkPlane_iff, hplane_eq] at hx
      have hp2 : p 2 = w₀ := eq_div_of_mul_eq hC0 (by linarith)
      simp only [C0, mem_ofPred_eq, hp2] at hp
      have hr0 : √(p 0 ^ 2 + p 1 ^ 2) = 0 := by linarith [Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2)]
      have hp01 : p 0 ^ 2 + p 1 ^ 2 = 0 := by
        have := Real.sq_sqrt (show 0 ≤ p 0 ^ 2 + p 1 ^ 2 by positivity); rw [hr0] at this; linarith
      have hp0 : p 0 = 0 := by nlinarith
      have hp1 : p 1 = 0 := by nlinarith
      simp only [mem_singleton_iff]
      congr 1; ext i; fin_cases i <;> simp [vec3, hp0, hp1, hp2]
    haveI : MeasurableSingletonClass Space := inferInstance
    have hsing : μH[2] ({coneMap θ (vec3 0 0 w₀)} : Set Space) = 0 := by
      haveI := Measure.nullSingletonClass_hausdorff Space (by norm_num : (0 : ℝ) < 2)
      exact measure_singleton _
    calc μHE[2] (slice (KCone θ) (mkPlane n hn d))
        ≤ μHE[2] {coneMap θ (vec3 0 0 w₀)} := measure_mono hsub
      _ = 0 := by
          simp only [Measure.euclideanHausdorffMeasure, Measure.smul_apply, Nat.cast_ofNat, hsing,
            smul_zero]
      _ < ENNReal.ofReal (aParam * π) := ENNReal.ofReal_pos.mpr (mul_pos aParam_pos Real.pi_pos)
  · push Not at hw1
    set s : ℝ := 1 - |w₀|
    have hs0 : 0 < s := by linarith
    have hs1 : s < 1 := by linarith
    let v₀ : Space := coneMap θ (vec3 0 0 w₀)
    let f : Plane2 →ₗ[ℝ] Space := span2Map (vec3 aParam 0 0) (vec3 0 1 0)
    have hsub : slice (KCone θ) (mkPlane n hn d) ⊆
        (fun q => v₀ + f q) '' Metric.closedBall (0 : Plane2) s := by
      rintro x ⟨⟨p, hp, rfl⟩, hx⟩
      rw [SetLike.mem_coe, mem_mkPlane_iff, hplane_eq] at hx
      have hp2 : p 2 = w₀ := eq_div_of_mul_eq hC0 (by linarith)
      simp only [C0, mem_ofPred_eq, hp2] at hp
      refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1], ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have hq0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1]) 0 = p 0 := rfl
        have hq1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1]) 1 = p 1 := rfl
        rw [hq0, hq1]; simp only [Real.norm_eq_abs, sq_abs]; linarith
      · ext i; fin_cases i
        · simp [v₀, f, span2Map, coneMap, vec3, hp2]; ring
        · simp [v₀, f, span2Map, coneMap, vec3, hp2]; ring
        · simp [v₀, f, span2Map, coneMap, vec3, hp2]
    have hdet : f.normDet = aParam := by
      rw [normDet_span2Map, norm_sq_vec3, norm_sq_vec3, inner_vec3]
      have : (aParam ^ 2 + 0 ^ 2 + 0 ^ 2) * (0 ^ 2 + 1 ^ 2 + 0 ^ 2) -
          (aParam * 0 + 0 * 1 + 0 * 0) ^ 2 = aParam ^ 2 := by ring
      rw [this, Real.sqrt_sq aParam_pos.le]
    calc μHE[2] (slice (KCone θ) (mkPlane n hn d))
        ≤ μHE[2] ((fun q => v₀ + f q) '' Metric.closedBall (0 : Plane2) s) := measure_mono hsub
      _ = ENNReal.ofReal aParam * (ENNReal.ofReal s ^ 2 * ENNReal.ofReal π) := by
          rw [euclideanHausdorffMeasure_two_affine_image, hdet, EuclideanSpace.volume_closedBall_fin_two]
      _ = ENNReal.ofReal (aParam * s ^ 2 * π) := by
          rw [← ENNReal.ofReal_pow hs0.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul aParam_pos.le]; congr 1; ring
      _ < ENNReal.ofReal (aParam * π) := by
          apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos aParam_pos Real.pi_pos)).mpr
          have hs2 : s ^ 2 < 1 := by nlinarith
          nlinarith [mul_pos aParam_pos Real.pi_pos]

private lemma gram_C_zero_aux {a H s c n0 n1 n2 R : ℝ}
    (hunit : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1) (hsc : s ^ 2 + c ^ 2 = 1)
    (hsin_eq : n1 * c = n2 * s) (hR_sq : R ^ 2 = (a * n0) ^ 2 + n1 ^ 2) (hR0 : R ≠ 0) :
    ((a * (-n1 / R)) ^ 2 + (a * n0 / R) ^ 2 + 0 ^ 2) *
      (0 ^ 2 + (H * c) ^ 2 + (-(H * s)) ^ 2) -
      (a * (-n1 / R) * 0 + (a * n0 / R) * (H * c) + 0 * (-(H * s))) ^ 2 =
      (a * H * s / R) ^ 2 := by
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR0
  apply mul_right_cancel₀ hR2
  have hL : (((a * (-n1 / R)) ^ 2 + (a * n0 / R) ^ 2 + 0 ^ 2) *
      (0 ^ 2 + (H * c) ^ 2 + (-(H * s)) ^ 2) -
      (a * (-n1 / R) * 0 + (a * n0 / R) * (H * c) + 0 * (-(H * s))) ^ 2) * R ^ 2 =
      a ^ 2 * H ^ 2 * (n1 ^ 2 * (c ^ 2 + s ^ 2) + n0 ^ 2 * s ^ 2) := by
    have e1 : ((a * (-n1 / R)) ^ 2 + (a * n0 / R) ^ 2 + 0 ^ 2) * R ^ 2 =
        a ^ 2 * n1 ^ 2 + a ^ 2 * n0 ^ 2 := by
      have : (a * (-n1 / R)) ^ 2 + (a * n0 / R) ^ 2 + 0 ^ 2 =
          (a ^ 2 * n1 ^ 2 + a ^ 2 * n0 ^ 2) / R ^ 2 := by ring
      rw [this, div_mul_cancel₀ _ hR2]
    have e2 : (a * (-n1 / R) * 0 + (a * n0 / R) * (H * c) + 0 * (-(H * s))) ^ 2 * R ^ 2 =
        a ^ 2 * n0 ^ 2 * H ^ 2 * c ^ 2 := by
      have : (a * (-n1 / R) * 0 + (a * n0 / R) * (H * c) + 0 * (-(H * s))) ^ 2 =
          (a ^ 2 * n0 ^ 2 * H ^ 2 * c ^ 2) / R ^ 2 := by ring
      rw [this, div_mul_cancel₀ _ hR2]
    have hdist : (((a * (-n1 / R)) ^ 2 + (a * n0 / R) ^ 2 + 0 ^ 2) *
        (0 ^ 2 + (H * c) ^ 2 + (-(H * s)) ^ 2) -
        (a * (-n1 / R) * 0 + (a * n0 / R) * (H * c) + 0 * (-(H * s))) ^ 2) * R ^ 2 =
        (((a * (-n1 / R)) ^ 2 + (a * n0 / R) ^ 2 + 0 ^ 2) * R ^ 2) *
        (0 ^ 2 + (H * c) ^ 2 + (-(H * s)) ^ 2) -
        (a * (-n1 / R) * 0 + (a * n0 / R) * (H * c) + 0 * (-(H * s))) ^ 2 * R ^ 2 := by ring
    rw [hdist, e1, e2]; ring
  have hR' : (a * H * s / R) ^ 2 * R ^ 2 = (a * H * s) ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ hR2]
  rw [hL, hR']
  have hbc : n1 ^ 2 * c ^ 2 = n2 ^ 2 * s ^ 2 := by
    have := congrArg (· ^ 2) hsin_eq; nlinarith
  have hsum : n1 ^ 2 * (c ^ 2 + s ^ 2) + n0 ^ 2 * s ^ 2 = s ^ 2 := by
    nlinarith [hbc, hunit]
  rw [hsum]; ring

private lemma area_case_C_zero {θ : ℝ} (hsin_pos : 0 < Real.sin θ)
    (n : Space) (hn : ‖n‖ = 1) (d : ℝ)
    (hunit : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hr_pos : 0 < n 0 ^ 2 + n 1 ^ 2)
    (hC0 : HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ) = 0) :
    μHE[2] (slice (KCone θ) (mkPlane n hn d)) < ENNReal.ofReal (aParam * π) := by
  set A : ℝ := aParam * n 0
  set B : ℝ := n 1
  set R : ℝ := √(A ^ 2 + B ^ 2)
  have hR_ge : √(n 0 ^ 2 + n 1 ^ 2) ≤ R := by
    apply Real.sqrt_le_sqrt; simp only [A, B, aParam]; nlinarith [sq_nonneg (n 0)]
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.sqrt_pos.mpr hr_pos) hR_ge
  have hR_sq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  have hsin_eq : n 1 * Real.cos θ = n 2 * Real.sin θ := by
    have := (mul_eq_zero.mp hC0).resolve_left HParam_pos.ne'; linarith
  have hplane_eq : ∀ p : Space, inner ℝ n (coneMap θ p) = A * p 0 + B * p 1 := by
    intro p; rw [inner_space_eq]
    simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk, vec3_zero, vec3_one, vec3_two, A, B]
    have hterm : n 0 * (aParam * p 0) + n 1 * (p 1 + HParam * Real.cos θ * p 2) +
        n 2 * -(HParam * Real.sin θ * p 2) =
        aParam * n 0 * p 0 + n 1 * p 1 + HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ) * p 2 := by
      ring
    rw [hterm, hC0, zero_mul, add_zero]
  let v₀ : Space := coneMap θ (vec3 (d * A / R ^ 2) (d * B / R ^ 2) 0)
  let p_eq : Space := coneMap θ (vec3 (-B / R) (A / R) 0)
  let v_ap : Space := coneMap θ (vec3 0 0 1)
  let f : Plane2 →ₗ[ℝ] Space := span2Map p_eq v_ap
  have hsub : slice (KCone θ) (mkPlane n hn d) ⊆
      (fun q => v₀ + f q) '' (plane2EquivProd ⁻¹' {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1}) := by
    rintro x ⟨⟨p, hp, rfl⟩, hx⟩
    rw [SetLike.mem_coe, mem_mkPlane_iff, hplane_eq] at hx
    let s : ℝ := (-B * p 0 + A * p 1) / R
    let q : Plane2 := plane2EquivProd.symm (s, p 2)
    refine ⟨q, ?_, ?_⟩
    · simp only [mem_preimage, MeasurableEquiv.apply_symm_apply, mem_ofPred_eq, q]
      simp only [C0, mem_ofPred_eq] at hp
      have hrot : s ^ 2 + (d / R) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        simp only [s]; rw [← hx]
        have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR_pos.ne'
        apply mul_right_cancel₀ hR2
        have hL : ((-B * p 0 + A * p 1) / R) ^ 2 * R ^ 2 + ((A * p 0 + B * p 1) / R) ^ 2 * R ^ 2 =
            (-B * p 0 + A * p 1) ^ 2 + (A * p 0 + B * p 1) ^ 2 := by
          rw [div_pow, div_pow, div_mul_cancel₀ _ hR2, div_mul_cancel₀ _ hR2]
        rw [add_mul, hL, hR_sq]; ring
      have hs_le : |s| ≤ √(p 0 ^ 2 + p 1 ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (d / R)])
      linarith
    · have hq0 : q 0 = s := rfl
      have hq1 : q 1 = p 2 := rfl
      have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR_pos.ne'
      have hu : d * A / R ^ 2 + s * (-B / R) = p 0 := by
        simp only [s]; rw [← hx]
        apply mul_right_cancel₀ hR2
        have h1 : (A * p 0 + B * p 1) * A / R ^ 2 * R ^ 2 = (A * p 0 + B * p 1) * A :=
          div_mul_cancel₀ _ hR2
        have h2 : (-B * p 0 + A * p 1) / R * (-B / R) * R ^ 2 = (-B * p 0 + A * p 1) * (-B) := by
          rw [div_mul_div_comm, ← sq, div_mul_cancel₀ _ hR2]
        rw [add_mul, h1, h2, hR_sq]; ring
      have hv : d * B / R ^ 2 + s * (A / R) = p 1 := by
        simp only [s]; rw [← hx]
        apply mul_right_cancel₀ hR2
        have h1 : (A * p 0 + B * p 1) * B / R ^ 2 * R ^ 2 = (A * p 0 + B * p 1) * B :=
          div_mul_cancel₀ _ hR2
        have h2 : (-B * p 0 + A * p 1) / R * (A / R) * R ^ 2 = (-B * p 0 + A * p 1) * A := by
          rw [div_mul_div_comm, ← sq, div_mul_cancel₀ _ hR2]
        rw [add_mul, h1, h2, hR_sq]; ring
      ext i; fin_cases i
      · simp [v₀, f, span2Map, p_eq, v_ap, coneMap, vec3, hq0, hq1]
        have := congrArg (aParam * ·) hu; linarith
      · simp [v₀, f, span2Map, p_eq, v_ap, coneMap, vec3, hq0, hq1]; linarith
      · simp [v₀, f, span2Map, p_eq, v_ap, coneMap, vec3, hq0, hq1]; ring
  have hdet : f.normDet = aParam * HParam * Real.sin θ / R := by
    rw [normDet_span2Map]
    simp only [p_eq, v_ap, coneMap, LinearMap.coe_mk, AddHom.coe_mk, vec3_zero, vec3_one,
      vec3_two, mul_zero, add_zero, zero_add, mul_one, neg_zero, norm_sq_vec3, inner_vec3]
    have hgram := gram_C_zero_aux (a := aParam) (H := HParam) (s := Real.sin θ) (c := Real.cos θ)
      (n0 := n 0) (n1 := n 1) (n2 := n 2) (R := R) hunit (Real.sin_sq_add_cos_sq θ) hsin_eq hR_sq hR_pos.ne'
    simp only [A, B, mul_zero, zero_add] at hgram ⊢
    rw [hgram, Real.sqrt_sq (div_nonneg (mul_nonneg (mul_nonneg aParam_pos.le HParam_pos.le) hsin_pos.le) hR_pos.le)]
  have hsin_le_R : Real.sin θ ≤ R := by
    have hsc := Real.sin_sq_add_cos_sq θ
    have hsq : Real.sin θ ^ 2 ≤ n 0 ^ 2 + n 1 ^ 2 := by
      have h1 : n 1 ^ 2 * Real.cos θ ^ 2 = n 2 ^ 2 * Real.sin θ ^ 2 := by
        have := congrArg (· ^ 2) hsin_eq; nlinarith
      nlinarith [sq_nonneg (n 0), sq_nonneg (Real.cos θ)]
    exact le_trans (by rw [← Real.sqrt_sq hsin_pos.le]; exact Real.sqrt_le_sqrt hsq) hR_ge
  calc μHE[2] (slice (KCone θ) (mkPlane n hn d))
      ≤ μHE[2] ((fun q => v₀ + f q) '' (plane2EquivProd ⁻¹' {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1})) :=
        measure_mono hsub
    _ = ENNReal.ofReal (aParam * HParam * Real.sin θ / R) *
          volume {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1} := by
        rw [euclideanHausdorffMeasure_two_affine_image, hdet, volume_plane2_preimage]
    _ ≤ ENNReal.ofReal (aParam * HParam * Real.sin θ / R) * ENNReal.ofReal 2 :=
        mul_le_mul_right volume_diamond_le _
    _ = ENNReal.ofReal (aParam * (2 * HParam * (Real.sin θ / R))) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (mul_nonneg aParam_pos.le HParam_pos.le) hsin_pos.le) hR_pos.le)]
        congr 1; ring
    _ < ENNReal.ofReal (aParam * π) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos aParam_pos Real.pi_pos)).mpr
        have hdiv : Real.sin θ / R ≤ 1 := (div_le_one hR_pos).mpr hsin_le_R
        have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
        have h2H : 2 * HParam < 3 := by norm_num [HParam]
        have hlt : 2 * HParam * (Real.sin θ / R) < π := by nlinarith [HParam_pos]
        exact mul_lt_mul_of_pos_left hlt aParam_pos

private lemma area_case_C_ne_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    (hsin_pos : 0 < Real.sin θ) (n : Space) (hn : ‖n‖ = 1) (d : ℝ)
    (hunit : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hr_pos : 0 < n 0 ^ 2 + n 1 ^ 2)
    (hC0 : HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ) ≠ 0) :
    μHE[2] (slice (KCone θ) (mkPlane n hn d)) < ENNReal.ofReal (aParam * π) := by
  set A : ℝ := aParam * n 0
  set B : ℝ := n 1
  set C : ℝ := HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ)
  set R : ℝ := √(A ^ 2 + B ^ 2)
  have hR_ge : √(n 0 ^ 2 + n 1 ^ 2) ≤ R := by
    apply Real.sqrt_le_sqrt; simp only [A, B, aParam]; nlinarith [sq_nonneg (n 0)]
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.sqrt_pos.mpr hr_pos) hR_ge
  have hR_sq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR_pos.ne'
  have hplane_eq : ∀ p : Space, inner ℝ n (coneMap θ p) = A * p 0 + B * p 1 + C * p 2 := by
    intro p; rw [inner_space_eq]
    simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk, vec3_zero, vec3_one, vec3_two, A, B, C]; ring
  set ρ : ℝ := R / |C|
  have hρ_pos : 0 < ρ := div_pos hR_pos (abs_pos.mpr hC0)
  set t₀ : ℝ := d / R
  let v₀ : Space := coneMap θ (vec3 0 0 (d / C))
  let e₁ : Space := coneMap θ (vec3 (A / R) (B / R) (-(R / C)))
  let e₂ : Space := coneMap θ (vec3 (-B / R) (A / R) 0)
  let f : Plane2 →ₗ[ℝ] Space := span2Map e₁ e₂
  have hsub : slice (KCone θ) (mkPlane n hn d) ⊆
      (fun q => v₀ + f q) ''
        (plane2EquivProd ⁻¹' {p : ℝ × ℝ | √(p.1 ^ 2 + p.2 ^ 2) + ρ * |p.1 - t₀| ≤ 1}) := by
    rintro x ⟨⟨p, hp, rfl⟩, hx⟩
    rw [SetLike.mem_coe, mem_mkPlane_iff, hplane_eq] at hx
    let t : ℝ := (A * p 0 + B * p 1) / R
    let s : ℝ := (-B * p 0 + A * p 1) / R
    let q : Plane2 := plane2EquivProd.symm (t, s)
    refine ⟨q, ?_, ?_⟩
    · simp only [mem_preimage, MeasurableEquiv.apply_symm_apply, mem_ofPred_eq, q]
      simp only [C0, mem_ofPred_eq] at hp
      have hrot : t ^ 2 + s ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        simp only [t, s]
        apply mul_right_cancel₀ hR2
        rw [add_mul, div_pow, div_pow, div_mul_cancel₀ _ hR2, div_mul_cancel₀ _ hR2, hR_sq]; ring
      have hw_eq : |p 2| = ρ * |t - t₀| := by
        have hRt : R * t = A * p 0 + B * p 1 := by simp only [t]; exact mul_div_cancel₀ _ hR_pos.ne'
        have hp2 : p 2 = (d - R * t) / C := eq_div_of_mul_eq hC0 (by linarith)
        rw [hp2, abs_div]
        have hnum : d - R * t = -R * (t - t₀) := by
          simp only [t₀]; rw [neg_mul, mul_sub, mul_div_cancel₀ d hR_pos.ne']; ring
        rw [hnum, abs_mul, abs_neg, abs_of_pos hR_pos]
        simp only [ρ]; ring
      rw [hrot, ← hw_eq]; exact hp
    · have hq0 : q 0 = t := rfl
      have hq1 : q 1 = s := rfl
      have hu : t * (A / R) + s * (-B / R) = p 0 := by
        simp only [t, s]
        apply mul_right_cancel₀ hR2
        rw [add_mul, div_mul_div_comm, div_mul_div_comm, ← sq, div_mul_cancel₀ _ hR2,
          div_mul_cancel₀ _ hR2, hR_sq]; ring
      have hv : t * (B / R) + s * (A / R) = p 1 := by
        simp only [t, s]
        apply mul_right_cancel₀ hR2
        rw [add_mul, div_mul_div_comm, div_mul_div_comm, ← sq, div_mul_cancel₀ _ hR2,
          div_mul_cancel₀ _ hR2, hR_sq]; ring
      have hw : d / C + t * (-(R / C)) = p 2 := by
        have hRt : R * t = A * p 0 + B * p 1 := by simp only [t]; exact mul_div_cancel₀ _ hR_pos.ne'
        apply mul_right_cancel₀ hC0
        have h1 : t * -(R / C) * C = -(R * t) := by
          rw [show t * -(R / C) * C = -(t * (R / C * C)) by ring, div_mul_cancel₀ _ hC0]; ring
        rw [add_mul, div_mul_cancel₀ _ hC0, h1]; linarith
      ext i; fin_cases i
      · simp [v₀, f, span2Map, e₁, e₂, coneMap, vec3, hq0, hq1]
        have := congrArg (aParam * ·) hu; linarith
      · simp [v₀, f, span2Map, e₁, e₂, coneMap, vec3, hq0, hq1]
        have := congrArg (HParam * Real.cos θ * ·) hw; linarith
      · simp [v₀, f, span2Map, e₁, e₂, coneMap, vec3, hq0, hq1]
        have := congrArg (HParam * Real.sin θ * ·) hw; linarith
  have hdet : f.normDet = aParam * HParam * Real.sin θ / |C| := by
    rw [normDet_span2Map]
    simp only [e₁, e₂, coneMap, LinearMap.coe_mk, AddHom.coe_mk, vec3_zero, vec3_one,
      vec3_two, mul_zero, add_zero, neg_zero, norm_sq_vec3, inner_vec3]
    have hgram : ((aParam * (A / R)) ^ 2 + (B / R + HParam * Real.cos θ * -(R / C)) ^ 2 +
        (-(HParam * Real.sin θ * -(R / C))) ^ 2) *
        ((aParam * (-B / R)) ^ 2 + (A / R) ^ 2 + 0 ^ 2) -
        (aParam * (A / R) * (aParam * (-B / R)) +
          (B / R + HParam * Real.cos θ * -(R / C)) * (A / R) +
          -(HParam * Real.sin θ * -(R / C)) * 0) ^ 2 =
        (aParam * HParam * Real.sin θ / |C|) ^ 2 := by
      have hC2 : |C| ^ 2 = C ^ 2 := sq_abs C
      rw [div_pow (aParam * HParam * Real.sin θ) |C|, hC2]
      set x₁ : ℝ := aParam * (A / R)
      set y₁ : ℝ := B / R + HParam * Real.cos θ * -(R / C)
      set z₁ : ℝ := -(HParam * Real.sin θ * -(R / C))
      set x₂ : ℝ := aParam * (-B / R)
      set y₂ : ℝ := A / R
      set z₂ : ℝ := 0
      have hlag : (x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2) -
          (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) ^ 2 =
          (y₁ * z₂ - z₁ * y₂) ^ 2 + (z₁ * x₂ - x₁ * z₂) ^ 2 + (x₁ * y₂ - y₁ * x₂) ^ 2 := by ring
      rw [hlag]
      have hcx : y₁ * z₂ - z₁ * y₂ = -(aParam * HParam * Real.sin θ / C) * n 0 := by
        simp only [y₁, z₁, y₂, z₂, A]
        have : -(HParam * Real.sin θ * -(R / C)) * (aParam * n 0 / R) =
            (aParam * HParam * Real.sin θ / C) * n 0 * (R / R) := by ring
        rw [mul_zero, zero_sub, this, div_self hR_pos.ne', mul_one]; ring
      have hcy : z₁ * x₂ - x₁ * z₂ = -(aParam * HParam * Real.sin θ / C) * n 1 := by
        simp only [x₁, z₁, x₂, z₂, B]
        have : -(HParam * Real.sin θ * -(R / C)) * (aParam * (-n 1 / R)) =
            -(aParam * HParam * Real.sin θ / C) * n 1 * (R / R) := by ring
        rw [mul_zero, sub_zero, this, div_self hR_pos.ne', mul_one]
      have hcz : x₁ * y₂ - y₁ * x₂ = -(aParam * HParam * Real.sin θ / C) * n 2 := by
        simp only [x₁, y₁, x₂, y₂]
        have h1 : aParam * (A / R) * (A / R) - (B / R) * (aParam * (-B / R)) = aParam := by
          have : aParam * (A / R) * (A / R) - (B / R) * (aParam * (-B / R)) =
              aParam * ((A ^ 2 + B ^ 2) / R ^ 2) := by ring
          rw [this, ← hR_sq, div_self hR2, mul_one]
        have h2 : HParam * Real.cos θ * -(R / C) * (aParam * (-B / R)) =
            aParam * B * HParam * Real.cos θ / C := by
          have : HParam * Real.cos θ * -(R / C) * (aParam * (-B / R)) =
              (aParam * B * HParam * Real.cos θ / C) * (R / R) := by ring
          rw [this, div_self hR_pos.ne', mul_one]
        have hcomb : aParam * (A / R) * (A / R) -
            (B / R + HParam * Real.cos θ * -(R / C)) * (aParam * (-B / R)) =
            aParam - aParam * B * HParam * Real.cos θ / C := by
          linarith [h1, h2, show aParam * (A / R) * (A / R) -
              (B / R + HParam * Real.cos θ * -(R / C)) * (aParam * (-B / R)) =
              (aParam * (A / R) * (A / R) - (B / R) * (aParam * (-B / R))) -
              HParam * Real.cos θ * -(R / C) * (aParam * (-B / R)) by ring]
        rw [hcomb]
        apply mul_right_cancel₀ hC0
        rw [sub_mul, div_mul_cancel₀ _ hC0,
          show -(aParam * HParam * Real.sin θ / C) * n 2 * C =
            -(aParam * HParam * Real.sin θ / C * C) * n 2 by ring, div_mul_cancel₀ _ hC0]
        simp only [C, B]; ring
      rw [hcx, hcy, hcz]
      have hfac : (-(aParam * HParam * Real.sin θ / C) * n 0) ^ 2 +
          (-(aParam * HParam * Real.sin θ / C) * n 1) ^ 2 +
          (-(aParam * HParam * Real.sin θ / C) * n 2) ^ 2 =
          (aParam * HParam * Real.sin θ / C) ^ 2 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) := by ring
      rw [hfac, hunit, mul_one, div_pow]
    simp only [mul_zero, add_zero] at hgram
    rw [hgram, Real.sqrt_sq (div_nonneg (mul_nonneg (mul_nonneg aParam_pos.le HParam_pos.le) hsin_pos.le) (abs_nonneg C))]
  have htrig := area_trig_ineq hθ0 hθ1 hunit hr_pos
  have hden_lt : HParam * Real.sin θ < |C| + (158 / 125 : ℝ) * R := by
    have hCabs : |C| = HParam * |n 1 * Real.cos θ - n 2 * Real.sin θ| := by
      simp only [C, abs_mul, abs_of_pos HParam_pos]
    rw [hCabs]; simp only [HParam] at htrig ⊢; nlinarith [hR_ge]
  calc μHE[2] (slice (KCone θ) (mkPlane n hn d))
      ≤ μHE[2] ((fun q => v₀ + f q) ''
          (plane2EquivProd ⁻¹' {p : ℝ × ℝ | √(p.1 ^ 2 + p.2 ^ 2) + ρ * |p.1 - t₀| ≤ 1})) :=
        measure_mono hsub
    _ = ENNReal.ofReal (aParam * HParam * Real.sin θ / |C|) *
          volume {p : ℝ × ℝ | √(p.1 ^ 2 + p.2 ^ 2) + ρ * |p.1 - t₀| ≤ 1} := by
        rw [euclideanHausdorffMeasure_two_affine_image, hdet, volume_plane2_preimage]
    _ ≤ ENNReal.ofReal (aParam * HParam * Real.sin θ / |C|) *
          volume {p : ℝ × ℝ | √(p.1 ^ 2 + p.2 ^ 2) + ρ * |p.1| ≤ 1} :=
        mul_le_mul_right (volume_slice_shift_le ρ t₀ hρ_pos.le) _
    _ ≤ ENNReal.ofReal (aParam * HParam * Real.sin θ / |C|) *
          ENNReal.ofReal (π / (1 + 158 / 125 * ρ)) :=
        mul_le_mul_right (volume_polar_slice_le ρ hρ_pos.le) _
    _ = ENNReal.ofReal (aParam * π * (HParam * Real.sin θ / (|C| + 158 / 125 * R))) := by
        have hCpos : 0 < |C| := abs_pos.mpr hC0
        have haH : 0 ≤ aParam * HParam * Real.sin θ / |C| := by
          have := aParam_pos; have := HParam_pos; positivity
        rw [← ENNReal.ofReal_mul haH]
        congr 1
        have hden : 0 < |C| + 158 / 125 * R := by positivity
        simp only [ρ]
        have h1 : 1 + 158 / 125 * (R / |C|) = (|C| + 158 / 125 * R) / |C| := by
          rw [add_div, div_self hCpos.ne']; ring
        rw [h1, div_div_eq_mul_div,
          show aParam * HParam * Real.sin θ / |C| * (π * |C| / (|C| + 158 / 125 * R)) =
            aParam * π * (HParam * Real.sin θ / (|C| + 158 / 125 * R)) * (|C| / |C|) by ring,
          div_self hCpos.ne', mul_one]
    _ < ENNReal.ofReal (aParam * π) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos aParam_pos Real.pi_pos)).mpr
        have hden : 0 < |C| + 158 / 125 * R := by positivity
        have hfrac : HParam * Real.sin θ / (|C| + 158 / 125 * R) < 1 :=
          (div_lt_one hden).mpr hden_lt
        nlinarith [mul_pos aParam_pos Real.pi_pos]

/-- `planeP` is the UNIQUE area-maximizing plane section of `KCone θ` for every `θ ∈ (0, π / 2]`. -/
theorem KCone_uniqueMax_area {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    UniqueMax (sectionArea (KCone θ)) planeP := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  intro H hHP
  rw [sectionArea_lt_iff_euclidean, area_KCone_planeP hsin_pos.ne']
  obtain ⟨n, hn, d, rfl⟩ := plane_exists_normal H
  have hunit : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have := norm_sq_space n; rw [hn] at this; linarith
  by_cases hR0 : n 0 ^ 2 + n 1 ^ 2 = 0
  · exact area_case_horiz hsin_pos n hn d hHP (by nlinarith) (by nlinarith) (by nlinarith)
  · have hr_pos : 0 < n 0 ^ 2 + n 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hR0)
    by_cases hC0 : HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ) = 0
    · exact area_case_C_zero hsin_pos n hn d hunit hr_pos hC0
    · exact area_case_C_ne_zero hθ0 hθ1 hsin_pos n hn d hunit hr_pos hC0

/-! ### Section 5A: General 1D Hausdorff arc-length and 2D convex perimeter bounds -/

/-- Helper to construct vectors in `Plane2 = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (x y : ℝ) : Plane2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp] lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (vec2 x₁ y₁) (vec2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [vec2_zero, vec2_one, RCLike.inner_apply, conj_trivial]; ring

lemma norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec2 x y)), ← real_inner_self_eq_norm_sq, inner_vec2]; ring_nf

lemma inner_plane2_eq (u v : Plane2) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Unit vector `(cos α, sin α)` in `Plane2`. -/
noncomputable def unitVec2 (α : ℝ) : Plane2 := vec2 (Real.cos α) (Real.sin α)

lemma norm_unitVec2 (α : ℝ) : ‖unitVec2 α‖ = 1 := by
  rw [unitVec2, norm_vec2, Real.cos_sq_add_sin_sq, Real.sqrt_one]

lemma continuous_unitVec2 : Continuous unitVec2 := by
  have h : unitVec2 = fun α => Real.cos α • vec2 1 0 + Real.sin α • vec2 0 1 := by
    ext α i; fin_cases i <;> simp [unitVec2]
  rw [h]
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

/-- Arc-length upper bound for a `C¹` curve `γ : ℝ → E` on `[a, b]`:
`μH[1] (γ '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖γ' t‖)`. -/
lemma hausdorffMeasure_one_image_le_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {γ γ' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont : ContinuousOn γ' (Icc a b)) :
    μH[1] (γ '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [Icc_self, image_singleton, intervalIntegral.integral_same, ENNReal.ofReal_zero]
    have := Measure.nullSingletonClass_hausdorff E (by norm_num : (0 : ℝ) < 1)
    exact (measure_singleton _).le
  have hcont_norm : ContinuousOn (fun t => ‖γ' t‖) (Icc a b) := hcont.norm
  -- For every ε > 0, partition [a, b] uniformly into N pieces so oscillation of ‖γ'‖ is < ε!
  suffices ∀ ε : ℝ, 0 < ε →
      μH[1] (γ '' Icc a b) ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) by
    by_contra hlt_m
    push Not at hlt_m
    set I : ℝ := ∫ t in a..b, ‖γ' t‖
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab (fun t _ => norm_nonneg _)
    have hfin : μH[1] (γ '' Icc a b) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (this 1 (by norm_num))
    set M : ℝ := (μH[1] (γ '' Icc a b)).toReal
    have hIM : I < M := by
      have h1 : ENNReal.ofReal I < ENNReal.ofReal M := by rwa [ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff (by
        by_contra hM0; push Not at hM0
        have hM_eq : M = 0 := le_antisymm hM0 ENNReal.toReal_nonneg
        rw [hM_eq, ENNReal.ofReal_zero] at h1; exact not_lt_zero' h1)).mp h1
    let ε : ℝ := (M - I) / (4 * (b - a))
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    have hle := this ε hε
    rw [← ENNReal.ofReal_toReal hfin] at hle
    have hle' : M ≤ I + 2 * ε * (b - a) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    have hεmul : 2 * ε * (b - a) = (M - I) / 2 := by
      simp only [ε]; field_simp [(sub_pos.mpr hlt).ne']; ring
    linarith
  intro ε hε
  have huc : UniformContinuousOn (fun t => ‖γ' t‖) (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont_norm
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hucδ⟩ := huc ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hNpos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos (sub_pos.mpr hlt) hδ]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let h : ℝ := (b - a) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hNR
  have hh_lt : h < δ := by
    simp only [h]; rw [div_lt_iff₀ hNR]
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  let t : ℕ → ℝ := fun k => a + (k : ℝ) * h
  have ht_mono : ∀ k, t k ≤ t (k + 1) := by
    intro k; simp only [t, Nat.cast_add, Nat.cast_one]; linarith
  have ht_in : ∀ k ≤ N, t k ∈ Icc a b := by
    intro k hk
    have hkR : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    constructor
    · simp only [t]; linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le]
    · simp only [t, h]
      have : (k : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hkR (div_nonneg (sub_nonneg.mpr hab) hNR.le)
      rw [mul_div_cancel₀ _ hNR.ne'] at this
      linarith
  have hcover : Icc a b ⊆ ⋃ k ∈ Finset.range N, Icc (t k) (t (k + 1)) := by
    intro x hx
    simp only [mem_iUnion, Finset.mem_range]
    by_cases hxb : x = b
    · refine ⟨N - 1, Nat.sub_lt hNpos one_pos, ?_, ?_⟩
      · have : t (N - 1) ≤ t N := by
          simp only [t]; gcongr; exact Nat.cast_le.mpr (Nat.sub_le N 1)
        have htN : t N = b := by simp only [t, h]; rw [mul_div_cancel₀ _ hNR.ne']; ring
        linarith
      · have htN : t N = b := by simp only [t, h]; rw [mul_div_cancel₀ _ hNR.ne']; ring
        have hNsub : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
        rw [hNsub, htN, hxb]
    · have hxlt : x < b := lt_of_le_of_ne hx.2 hxb
      let k : ℕ := Nat.floor ((x - a) / h)
      have hk_nonneg : 0 ≤ (x - a) / h := div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le
      have hk_lt : k < N := by
        have h1 : (k : ℝ) ≤ (x - a) / h := Nat.floor_le hk_nonneg
        have h2 : (x - a) / h < (N : ℝ) := by
          rw [div_lt_iff₀ hh_pos]; simp only [h]; rw [mul_div_cancel₀ _ hNR.ne']; linarith
        exact Nat.cast_lt.mp (lt_of_le_of_lt h1 h2)
      refine ⟨k, hk_lt, ?_, ?_⟩
      · simp only [t]
        have := (le_div_iff₀ hh_pos).mp (Nat.floor_le hk_nonneg)
        linarith
      · simp only [t]
        have hlt1 := Nat.lt_floor_add_one ((x - a) / h)
        have := (div_lt_iff₀ hh_pos).mp hlt1
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
  -- Bound μH[1] on each piece Icc (t k) (t (k+1)) using Lipschitz constant ‖γ' (t k)‖ + ε!
  have hpiece : ∀ k ∈ Finset.range N,
      μH[1] (γ '' Icc (t k) (t (k + 1))) ≤
        ENNReal.ofReal ((‖γ' (t k)‖ + ε) * h) := by
    intro k hk
    rw [Finset.mem_range] at hk
    let L : NNReal := ⟨‖γ' (t k)‖ + ε, by positivity⟩
    have hlip : LipschitzOnWith L γ (Icc (t k) (t (k + 1))) := by
      rw [lipschitzOnWith_iff_norm_sub_le]
      intro x hx y hy
      have hbound : ∀ z ∈ Icc (t k) (t (k + 1)), ‖γ' z‖ ≤ (L : ℝ) := by
        intro z hz
        change ‖γ' z‖ ≤ ‖γ' (t k)‖ + ε
        have hz_ab : z ∈ Icc a b := ⟨le_trans (ht_in k hk.le).1 hz.1, le_trans hz.2 (ht_in (k + 1) hk).2⟩
        have hdist : dist z (t k) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
          have htk1 : t (k + 1) - t k = h := by simp only [t, Nat.cast_add, Nat.cast_one]; ring
          linarith [hz.2]
        have hclose := hucδ z hz_ab (t k) (ht_in k hk.le) hdist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).2]
      have hdiff : ∀ z ∈ Icc (t k) (t (k + 1)), HasDerivWithinAt γ (γ' z) (Icc (t k) (t (k + 1))) z :=
        fun z hz => (hderiv z ⟨le_trans (ht_in k hk.le).1 hz.1,
          le_trans hz.2 (ht_in (k + 1) hk).2⟩).hasDerivWithinAt
      simpa only [Real.norm_eq_abs, ← Real.dist_eq] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbound (convex_Icc _ _) hy hx
    have hm := hlip.hausdorffMeasure_image_le (d := 1) (by norm_num)
    simp only [ENNReal.rpow_one, MeasureTheory.hausdorffMeasure_real, Real.volume_Icc] at hm
    have htk1 : t (k + 1) - t k = h := by simp only [t, Nat.cast_add, Nat.cast_one]; ring
    rw [htk1] at hm
    have hL_coe : (L : ℝ≥0∞) = ENNReal.ofReal (‖γ' (t k)‖ + ε) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
    calc μH[1] (γ '' Icc (t k) (t (k + 1)))
        ≤ (L : ℝ≥0∞) * ENNReal.ofReal h := hm
      _ = ENNReal.ofReal ((‖γ' (t k)‖ + ε) * h) := by
          rw [hL_coe, ← ENNReal.ofReal_mul (by positivity)]
  have hpiece_int : ∀ k ∈ Finset.range N,
      (‖γ' (t k)‖ + ε) * h ≤ (∫ x in t k..t (k + 1), ‖γ' x‖) + 2 * ε * h := by
    intro k hk
    rw [Finset.mem_range] at hk
    have htk1 : t (k + 1) - t k = h := by simp only [t, Nat.cast_add, Nat.cast_one]; ring
    have hint_k : IntervalIntegrable (fun x => ‖γ' x‖) volume (t k) (t (k + 1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (ht_mono k)]
      exact hcont_norm.mono (fun x hx => ⟨le_trans (ht_in k hk.le).1 hx.1, le_trans hx.2 (ht_in (k + 1) hk).2⟩)
    have hle_k : ∫ x in t k..t (k + 1), (‖γ' (t k)‖ - ε) ≤ ∫ x in t k..t (k + 1), ‖γ' x‖ := by
      refine intervalIntegral.integral_mono_on (ht_mono k)
        (continuous_const.intervalIntegrable (μ := volume) _ _) hint_k ?_
      intro x hx
      have hx_ab : x ∈ Icc a b := ⟨le_trans (ht_in k hk.le).1 hx.1, le_trans hx.2 (ht_in (k + 1) hk).2⟩
      have hdist : dist x (t k) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]
      have hclose := hucδ x hx_ab (t k) (ht_in k hk.le) hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).1]
    rw [intervalIntegral.integral_const, smul_eq_mul, htk1] at hle_k
    linarith
  have hsum_int : ∑ k ∈ Finset.range N, (∫ x in t k..t (k + 1), ‖γ' x‖) = ∫ x in a..b, ‖γ' x‖ := by
    have htele := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := t) (f := fun x => ‖γ' x‖) (n := N) (fun k hk => by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (ht_mono k)]
        exact hcont_norm.mono (fun x hx => ⟨le_trans (ht_in k hk.le).1 hx.1, le_trans hx.2 (ht_in (k + 1) hk).2⟩))
    have ht0 : t 0 = a := by simp [t]
    have htN : t N = b := by simp only [t, h]; rw [mul_div_cancel₀ _ hNR.ne']; ring
    rw [ht0, htN] at htele
    exact htele
  calc μH[1] (γ '' Icc a b)
      ≤ μH[1] (⋃ k ∈ Finset.range N, γ '' Icc (t k) (t (k + 1))) := by
        refine measure_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        have hxm := hcover hx
        simp only [mem_iUnion, Finset.mem_range] at hxm ⊢
        rcases hxm with ⟨k, hk, hxk⟩
        exact ⟨k, hk, x, hxk, rfl⟩
    _ ≤ ∑ k ∈ Finset.range N, μH[1] (γ '' Icc (t k) (t (k + 1))) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((‖γ' (t k)‖ + ε) * h) :=
        Finset.sum_le_sum hpiece
    _ = ENNReal.ofReal (∑ k ∈ Finset.range N, (‖γ' (t k)‖ + ε) * h) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    _ ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
        apply ENNReal.ofReal_le_ofReal
        have hsum_le := Finset.sum_le_sum hpiece_int
        rw [Finset.sum_add_distrib, hsum_int, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
        have hNh : (N : ℝ) * (2 * ε * h) = 2 * ε * (b - a) := by
          simp only [h]; field_simp [hNR.ne']
        linarith

/-- Support function of a compact nonempty set `S ⊆ Plane2`. -/
noncomputable def supportFn (S : Set Plane2) (u : Plane2) : ℝ :=
  sSup ((fun x : Plane2 => inner ℝ u x) '' S)

lemma supportFn_ge_inner {S : Set Plane2} (hS : IsCompact S) {x : Plane2} (hx : x ∈ S) (u : Plane2) :
    inner ℝ u x ≤ supportFn S u := by
  have hbdd : BddAbove ((fun y : Plane2 => inner ℝ u y) '' S) :=
    (hS.image (continuous_const.inner continuous_id)).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

lemma supportFn_le_iff {S : Set Plane2} (hS : IsCompact S) (hne : S.Nonempty) (u : Plane2) (M : ℝ) :
    supportFn S u ≤ M ↔ ∀ x ∈ S, inner ℝ u x ≤ M := by
  have himg_ne : ((fun y : Plane2 => inner ℝ u y) '' S).Nonempty := hne.image _
  constructor
  · intro h x hx; exact le_trans (supportFn_ge_inner hS hx u) h
  · intro h; exact csSup_le himg_ne (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

lemma supportFn_subadditive {S : Set Plane2} (hS : IsCompact S) (hne : S.Nonempty) (u v : Plane2) :
    supportFn S (u + v) ≤ supportFn S u + supportFn S v := by
  rw [supportFn_le_iff hS hne]
  intro x hx
  rw [inner_add_left]
  exact add_le_add (supportFn_ge_inner hS hx u) (supportFn_ge_inner hS hx v)

lemma supportFn_smul {S : Set Plane2} (hS : IsCompact S) (hne : S.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (u : Plane2) :
    supportFn S (c • u) = c * supportFn S u := by
  apply le_antisymm
  · rw [supportFn_le_iff hS hne]
    intro x hx
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left (supportFn_ge_inner hS hx u) hc
  · obtain ⟨x₀, hx₀, hmax⟩ := hS.exists_isMaxOn hne
      (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
    have hsup : supportFn S u ≤ inner ℝ u x₀ := by
      rw [supportFn_le_iff hS hne]; exact fun x hx => hmax hx
    calc c * supportFn S u ≤ c * inner ℝ u x₀ := mul_le_mul_of_nonneg_left hsup hc
      _ = inner ℝ (c • u) x₀ := by rw [inner_smul_left, RCLike.conj_to_real]
      _ ≤ supportFn S (c • u) := supportFn_ge_inner hS hx₀ (c • u)

lemma supportFn_continuous {S : Set Plane2} (hS : IsCompact S) (hne : S.Nonempty) :
    Continuous (supportFn S) := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  let K : NNReal := ⟨max R 0, hR0⟩
  refine LipschitzWith.continuous (K := K) ?_
  intro u v
  rw [edist_dist, edist_dist]
  have hcoe : (K : ℝ≥0∞) = ENNReal.ofReal (max R 0) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hcoe, ← ENNReal.ofReal_mul hR0]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have hle : ∀ a b : Plane2, supportFn S a - supportFn S b ≤ max R 0 * ‖a - b‖ := by
    intro a b
    rw [sub_le_iff_le_add, supportFn_le_iff hS hne]
    intro x hx
    have hxR : ‖x‖ ≤ max R 0 := by
      have := hR hx; rw [Metric.mem_closedBall, dist_zero_right] at this
      exact le_trans this (le_max_left R 0)
    have hcs : inner ℝ (a - b) x ≤ ‖a - b‖ * ‖x‖ := real_inner_le_norm (a - b) x
    have h1 : inner ℝ a x = inner ℝ (a - b) x + inner ℝ b x := by rw [inner_sub_left]; ring
    have h2 : inner ℝ b x ≤ supportFn S b := supportFn_ge_inner hS hx b
    nlinarith [norm_nonneg (a - b)]
  refine ⟨?_, hle u v⟩
  have hvu := hle v u
  rw [norm_sub_rev] at hvu
  linarith

/-- Nearest-point projection onto a nonempty compact convex set `S ⊆ Plane2`:
1-Lipschitz, and maps `frontier R` onto `frontier S` whenever `S ⊆ R`, `R` is compact,
and `(interior S).Nonempty`. -/
lemma hausdorffMeasure_one_frontier_mono_convex {S R : Set Plane2}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_int : (interior S).Nonempty)
    (hR_comp : IsCompact R) (hSR : S ⊆ R) :
    μH[1] (frontier S) ≤ μH[1] (frontier R) := by
  have hS_ne : S.Nonempty := hS_int.mono interior_subset
  -- Choose nearest point proj x ∈ S minimizing ‖x - y‖:
  have hex : ∀ x : Plane2, ∃ p ∈ S, ∀ y ∈ S, ‖x - p‖ ≤ ‖x - y‖ := by
    intro x
    obtain ⟨p, hp, hmin⟩ := hS_comp.exists_isMinOn hS_ne
      (continuous_const.sub continuous_id).norm.continuousOn
    exact ⟨p, hp, fun y hy => hmin hy⟩
  choose proj hproj_mem hproj_min using hex
  -- Variational inequality: ⟨x - proj x, y - proj x⟩ ≤ 0 for all y ∈ S!
  have hvar : ∀ x : Plane2, ∀ y ∈ S, inner ℝ (x - proj x) (y - proj x) ≤ 0 := by
    intro x y hy
    by_contra hpos
    push Not at hpos
    set d : Plane2 := y - proj x
    set r : Plane2 := x - proj x
    have hd_pos : 0 < ‖d‖ ^ 2 := by
      by_contra h0; push Not at h0
      have hd0 : d = 0 := norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg d]) (norm_nonneg d))
      rw [hd0, inner_zero_right] at hpos; linarith
    let t : ℝ := min 1 (inner ℝ r d / ‖d‖ ^ 2)
    have ht0 : 0 < t := lt_min one_pos (div_pos hpos hd_pos)
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht_le : t * ‖d‖ ^ 2 ≤ inner ℝ r d := by
      have : t ≤ inner ℝ r d / ‖d‖ ^ 2 := min_le_right _ _
      exact (le_div_iff₀ hd_pos).mp this
    have hpt_mem : proj x + t • d ∈ S := by
      have heq : proj x + t • d = (1 - t) • proj x + t • y := by
        simp only [d]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact hS_conv (hproj_mem x) hy (sub_nonneg.mpr ht1) ht0.le (by ring)
    have hle := hproj_min x (proj x + t • d) hpt_mem
    have hsq : ‖r‖ ^ 2 ≤ ‖r - t • d‖ ^ 2 := by
      have : x - (proj x + t • d) = r - t • d := by simp only [r]; abel
      rw [← this]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [norm_sub_sq_real r (t • d), norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
        inner_smul_right] at hsq
    have hsq' : t ^ 2 * ‖d‖ ^ 2 ≥ 2 * t * inner ℝ r d := by nlinarith
    have hcontra : t * ‖d‖ ^ 2 ≥ 2 * inner ℝ r d := by nlinarith
    linarith
  -- 1-Lipschitz property of proj:
  have hlip : LipschitzWith 1 proj := by
    intro x y
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := hvar x (proj y) (hproj_mem y)
    have h2 := hvar y (proj x) (hproj_mem x)
    have hsum : ‖proj x - proj y‖ ^ 2 ≤ inner ℝ (x - y) (proj x - proj y) := by
      have hid : inner ℝ (x - y) (proj x - proj y) - ‖proj x - proj y‖ ^ 2 =
          -(inner ℝ (x - proj x) (proj y - proj x)) - inner ℝ (y - proj y) (proj x - proj y) := by
        rw [← real_inner_self_eq_norm_sq]
        have hdecomp : x - y = (x - proj x) - (y - proj y) + (proj x - proj y) := by abel
        rw [hdecomp, inner_add_left, inner_sub_left,
            show proj x - proj y = -(proj y - proj x) by abel, inner_neg_right,
            show -(proj y - proj x) = proj x - proj y by abel]
        ring
      linarith
    have hcs : inner ℝ (x - y) (proj x - proj y) ≤ ‖x - y‖ * ‖proj x - proj y‖ :=
      real_inner_le_norm _ _
    by_cases h0 : ‖proj x - proj y‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖proj x - proj y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  -- Surjectivity: frontier S ⊆ proj '' frontier R!
  have hsurj : frontier S ⊆ proj '' frontier R := by
    intro z hz
    have hz_mem : z ∈ S := hS_comp.isClosed.closure_eq ▸ hz.1
    have hz_nint : z ∉ interior S := hz.2
    obtain ⟨f, hf_gt⟩ := geometric_hahn_banach_point_open hS_conv.interior isOpen_interior hz_nint
    let w : Plane2 := -((InnerProductSpace.toDual ℝ Plane2).symm f)
    have hw_eq : ∀ y : Plane2, inner ℝ w y = -(f y) := fun y => by
      simp only [w, inner_neg_left, InnerProductSpace.toDual_symm_apply]
    have hw_ne : w ≠ 0 := by
      intro hw0
      obtain ⟨y₀, hy₀⟩ := hS_int
      have h1 := hf_gt y₀ hy₀
      have h2 := hw_eq y₀; have h3 := hw_eq z
      rw [hw0, inner_zero_left] at h2 h3
      linarith
    have hw_support : ∀ y ∈ S, inner ℝ w y ≤ inner ℝ w z := by
      have hcl_int : S ⊆ closure (interior S) := by
        rw [hS_conv.closure_interior_eq_closure_of_nonempty_interior hS_int]
        exact subset_closure
      intro y hy
      have hy_cl : y ∈ closure (interior S) := hcl_int hy
      have hclosed : IsClosed {p : Plane2 | inner ℝ w p ≤ inner ℝ w z} :=
        isClosed_le (continuous_const.inner continuous_id) continuous_const
      exact closure_minimal (fun p hp => by
        rw [mem_ofPred_eq, hw_eq, hw_eq]; linarith [hf_gt p hp]) hclosed hy_cl
    -- Follow the ray z + t • w to the boundary of R!
    let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ z + t • w ∈ R}
    have hT_ne : T.Nonempty := ⟨0, le_refl 0, by simpa using hSR hz_mem⟩
    have hT_cl : IsClosed T :=
      isClosed_Ici.inter (hR_comp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    have hT_bdd : BddAbove T := by
      obtain ⟨M, hM⟩ := hR_comp.isBounded.subset_closedBall 0
      refine ⟨(M + ‖z‖) / ‖w‖, fun t ht => ?_⟩
      have h1 : ‖z + t • w‖ ≤ M := by
        have := hM ht.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
      have h2 : t * ‖w‖ - ‖z‖ ≤ ‖z + t • w‖ := by
        have htri := norm_sub_norm_le (t • w) (-z)
        rw [sub_neg_eq_add, add_comm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_neg z] at htri
        exact htri
      rw [le_div_iff₀ (norm_pos_iff.mpr hw_ne)]
      linarith
    let t₀ : ℝ := sSup T
    have ht₀_mem : t₀ ∈ T := hT_cl.csSup_mem hT_ne hT_bdd
    let q : Plane2 := z + t₀ • w
    have hq_fr : q ∈ frontier R := by
      refine ⟨subset_closure ht₀_mem.2, ?_⟩
      intro hq_int
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq_int
      obtain ⟨ε, hε, hball⟩ := hq_int
      let δ : ℝ := ε / (2 * ‖w‖)
      have hδ : 0 < δ := div_pos hε (by positivity [norm_pos_iff.mpr hw_ne])
      have hqδ_mem : q + δ • w ∈ R := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos hδ]
        simp only [δ]
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        have : ε / (2 * ‖w‖) * ‖w‖ = ε / 2 := by field_simp [hw_pos.ne']
        linarith
      have ht_mem : t₀ + δ ∈ T := by
        refine ⟨by linarith [ht₀_mem.1], ?_⟩
        have heq : z + (t₀ + δ) • w = q + δ • w := by simp only [q, add_smul]; abel
        rwa [heq]
      linarith [le_csSup hT_bdd ht_mem]
    have hproj_q : proj q = z := by
      by_contra hne_pz
      have hmin := hproj_min q z hz_mem
      have hsq : ‖q - proj q‖ ^ 2 ≤ ‖q - z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmin 2
      have hdecomp : q - proj q = (z - proj q) + t₀ • w := by simp only [q]; abel
      have hqz : q - z = t₀ • w := by simp only [q]; abel
      rw [hdecomp, hqz, norm_add_sq_real] at hsq
      have hinner_nonneg : 0 ≤ inner ℝ (z - proj q) (t₀ • w) := by
        rw [inner_smul_right, real_inner_comm, inner_sub_right]
        exact mul_nonneg ht₀_mem.1 (sub_nonneg.mpr (hw_support (proj q) (hproj_mem q)))
      have hnorm_pos : 0 < ‖z - proj q‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne_pz)))
      linarith
    exact ⟨q, hq_fr, hproj_q⟩
  calc μH[1] (frontier S)
      ≤ μH[1] (proj '' frontier R) := measure_mono hsurj
    _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (frontier R) := by
        simpa using hlip.hausdorffMeasure_image_le (d := 1) (by norm_num) (frontier R)
    _ = μH[1] (frontier R) := by simp

/-- Circumscribed `2m`-gon upper bound on `μH[1] (frontier S)` for compact convex `S ⊆ Plane2`
with nonempty interior: `μH[1] (frontier S) ≤ ENNReal.ofReal (∫ α in 0..(2*π), supportFn S (unitVec2 α))`. -/
lemma hausdorffMeasure_one_frontier_le_support_integral {S : Set Plane2}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_int : (interior S).Nonempty) :
    μH[1] (frontier S) ≤ ENNReal.ofReal (∫ α in (0 : ℝ)..(2 * π), supportFn S (unitVec2 α)) := by
  have hS_ne : S.Nonempty := hS_int.mono interior_subset
  let f : ℝ → ℝ := fun α => supportFn S (unitVec2 α)
  have hf_cont : Continuous f :=
    (supportFn_continuous hS_comp hS_ne).comp
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]))
  -- Step 1: For every m ≥ 2, bound μH[1] (frontier S) by 2 * tan(π/(2m)) * ∑_{k=0}^{2m-1} f(k * π / m)!
  have hpoly_bound : ∀ m : ℕ, 2 ≤ m →
      μH[1] (frontier S) ≤
        ENNReal.ofReal (2 * Real.tan (π / (2 * (m : ℝ))) *
          ∑ k ∈ Finset.range (2 * m), f ((k : ℝ) * (π / (m : ℝ)))) := by
    intro m hm
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    set Δ : ℝ := π / (m : ℝ)
    have hΔ_pos : 0 < Δ := div_pos Real.pi_pos hm_pos
    have hΔ_le : Δ ≤ π / 2 := by
      simp only [Δ]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hmR
    have hsinΔ : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ_pos (by linarith [Real.pi_pos])
    let u : ℤ → Plane2 := fun k => unitVec2 ((k : ℝ) * Δ)
    let v : ℤ → Plane2 := fun k => vec2 (-Real.sin ((k : ℝ) * Δ)) (Real.cos ((k : ℝ) * Δ))
    let h : ℤ → ℝ := fun k => supportFn S (u k)
    let P : Set Plane2 := {x : Plane2 | ∀ k : Fin (2 * m), inner ℝ (u k) x ≤ h k}
    have hSP : S ⊆ P := fun x hx k => supportFn_ge_inner hS_comp hx (u k)
    have hP_cl : IsClosed P := by
      have heq : P = ⋂ k : Fin (2 * m), {x : Plane2 | inner ℝ (u k) x ≤ h k} := by
        ext x; simp [P]
      rw [heq]
      exact isClosed_iInter fun k => isClosed_le (continuous_const.inner continuous_id) continuous_const
    -- P is bounded (since k = 0 gives x 0 ≤ h 0, k = m gives -x 0 ≤ h m, and k = 1, m+1 bound x 1!):
    have hP_bdd : Bornology.IsBounded P := by
      have h0_lt : 0 < 2 * m := by omega
      have h1_lt : 1 < 2 * m := by omega
      have hm_lt : m < 2 * m := by omega
      have hm1_lt : m + 1 < 2 * m := by omega
      let k0 : Fin (2 * m) := ⟨0, h0_lt⟩
      let k1 : Fin (2 * m) := ⟨1, h1_lt⟩
      let km : Fin (2 * m) := ⟨m, hm_lt⟩
      let km1 : Fin (2 * m) := ⟨m + 1, hm1_lt⟩
      let M : ℝ := max (max |h k0| |h km|) ((max |h k1| |h km1| + max |h k0| |h km|) / Real.sin Δ)
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2 * max M 0, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx0 : x 0 ≤ h k0 := by
        have := hx k0; simp only [u, unitVec2, k0, Nat.cast_zero, Int.cast_zero, zero_mul,
          Real.cos_zero, Real.sin_zero, inner_plane2_eq, vec2_zero, vec2_one, one_mul,
          zero_mul, add_zero] at this
        exact this
      have hxm : -x 0 ≤ h km := by
        have := hx km
        have harg : ((m : ℤ) : ℝ) * Δ = π := by simp only [Δ, Int.cast_natCast]; exact mul_div_cancel₀ _ hm_pos.ne'
        simp only [u, unitVec2, km, harg, Real.cos_pi, Real.sin_pi, inner_plane2_eq, vec2_zero,
          vec2_one] at this
        linarith
      have hx1 : Real.cos Δ * x 0 + Real.sin Δ * x 1 ≤ h k1 := by
        have := hx k1
        simp only [u, unitVec2, k1, Nat.cast_one, Int.cast_one, one_mul, inner_plane2_eq,
          vec2_zero, vec2_one] at this
        exact this
      have hxm1 : -(Real.cos Δ * x 0 + Real.sin Δ * x 1) ≤ h km1 := by
        have := hx km1
        have harg : (((m + 1 : ℕ) : ℤ) : ℝ) * Δ = π + Δ := by
          simp only [Δ]; push_cast
          rw [add_mul, mul_div_cancel₀ _ hm_pos.ne', one_mul]
        have hc : Real.cos (π + Δ) = -Real.cos Δ := by rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
        have hs : Real.sin (π + Δ) = -Real.sin Δ := by rw [Real.sin_add, Real.cos_pi, Real.sin_pi]; ring
        simp only [u, unitVec2, km1, harg, hc, hs, inner_plane2_eq, vec2_zero, vec2_one] at this
        linarith
      have habs0 : |x 0| ≤ max |h k0| |h km| := abs_le.mpr
        ⟨by linarith [le_abs_self (h km), le_max_right |h k0| |h km|],
         by linarith [le_abs_self (h k0), le_max_left |h k0| |h km|]⟩
      have hcos_le : |Real.cos Δ * x 0| ≤ max |h k0| |h km| := by
        rw [abs_mul]
        calc |Real.cos Δ| * |x 0| ≤ 1 * max |h k0| |h km| :=
              mul_le_mul (Real.abs_cos_le_one Δ) habs0 (abs_nonneg _) zero_le_one
          _ = max |h k0| |h km| := one_mul _
      have habs1 : |x 1| ≤ (max |h k1| |h km1| + max |h k0| |h km|) / Real.sin Δ := by
        rw [le_div_iff₀ hsinΔ, ← abs_of_pos hsinΔ, ← abs_mul, abs_le]
        have h1 : Real.sin Δ * x 1 ≤ h k1 - Real.cos Δ * x 0 := by linarith
        have h2 : -(Real.sin Δ * x 1) ≤ h km1 + Real.cos Δ * x 0 := by linarith
        have hc1 : -Real.cos Δ * x 0 ≤ max |h k0| |h km| := by linarith [(abs_le.mp hcos_le).1]
        have hc2 : Real.cos Δ * x 0 ≤ max |h k0| |h km| := (abs_le.mp hcos_le).2
        have hk1_le : h k1 ≤ max |h k1| |h km1| := le_trans (le_abs_self _) (le_max_left _ _)
        have hkm1_le : h km1 ≤ max |h k1| |h km1| := le_trans (le_abs_self _) (le_max_right _ _)
        constructor <;> nlinarith
      have h0M : |x 0| ≤ max M 0 := le_trans habs0 (le_trans (le_max_left _ _) (le_max_left _ _))
      have h1M : |x 1| ≤ max M 0 := le_trans habs1 (le_trans (le_max_right _ _) (le_max_left _ _))
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), le_max_right M 0]
    have hP_comp : IsCompact P := Metric.isCompact_of_isClosed_isBounded hP_cl hP_bdd
    -- Now cover frontier P by 2m line segments!
    have hper : ∀ k : ℤ, u (k + (2 * m : ℕ)) = u k ∧ h (k + (2 * m : ℕ)) = h k := by
      intro k
      have hu_eq : u (k + (2 * m : ℕ)) = u k := by
        simp only [u, unitVec2, Δ]; push_cast
        have harg : ((k : ℝ) + 2 * (m : ℝ)) * (π / (m : ℝ)) = (k : ℝ) * (π / (m : ℝ)) + 2 * π := by
          rw [add_mul, show 2 * (m : ℝ) * (π / (m : ℝ)) = 2 * ((m : ℝ) * (π / (m : ℝ))) by ring,
            mul_div_cancel₀ _ hm_pos.ne']
        rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact ⟨hu_eq, by simp only [h, hu_eq]⟩
    have hper_sub : ∀ k : ℤ, u (k - (2 * m : ℕ)) = u k ∧ h (k - (2 * m : ℕ)) = h k := by
      intro k
      have h1 := hper (k - (2 * m : ℕ))
      have hcancel : k - (2 * m : ℕ) + (2 * m : ℕ) = k := sub_add_cancel k _
      rw [hcancel] at h1
      exact ⟨h1.1.symm, h1.2.symm⟩
    have hu_orth : ∀ k : ℤ, inner ℝ (u k) (u k) = 1 ∧ inner ℝ (v k) (v k) = 1 ∧ inner ℝ (u k) (v k) = 0 := by
      intro k
      simp only [u, v, unitVec2, inner_vec2]
      refine ⟨by rw [← sq, ← sq, Real.cos_sq_add_sin_sq],
              by rw [← sq, ← sq, neg_sq, Real.sin_sq_add_cos_sq], by ring⟩
    have hu_next : ∀ k : ℤ, u (k + 1) = Real.cos Δ • u k + Real.sin Δ • v k := by
      intro k
      ext i; fin_cases i
      · change (u (k + 1)) 0 = (Real.cos Δ • u k + Real.sin Δ • v k) 0
        simp only [u, v, unitVec2, Int.cast_add, Int.cast_one, add_mul, one_mul,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, Real.cos_add]; ring
      · change (u (k + 1)) 1 = (Real.cos Δ • u k + Real.sin Δ • v k) 1
        simp only [u, v, unitVec2, Int.cast_add, Int.cast_one, add_mul, one_mul,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_one, Real.sin_add]; ring
    have hu_prev : ∀ k : ℤ, u (k - 1) = Real.cos Δ • u k - Real.sin Δ • v k := by
      intro k
      ext i; fin_cases i
      · change (u (k - 1)) 0 = (Real.cos Δ • u k - Real.sin Δ • v k) 0
        simp only [u, v, unitVec2, Int.cast_sub, Int.cast_one, sub_mul, one_mul,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, Real.cos_sub]; ring
      · change (u (k - 1)) 1 = (Real.cos Δ • u k - Real.sin Δ • v k) 1
        simp only [u, v, unitVec2, Int.cast_sub, Int.cast_one, sub_mul, one_mul,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_one, Real.sin_sub]; ring
    let sMin : ℤ → ℝ := fun k => -(h (k - 1) - h k * Real.cos Δ) / Real.sin Δ
    let sMax : ℤ → ℝ := fun k => (h (k + 1) - h k * Real.cos Δ) / Real.sin Δ
    let seg : ℕ → Set Plane2 := fun k =>
      segment ℝ (h k • u k + sMin k • v k) (h k • u k + sMax k • v k)
    have hfr_sub : frontier P ⊆ ⋃ k ∈ Finset.range (2 * m), seg k := by
      intro x hx
      have hxP : x ∈ P := hP_cl.closure_eq ▸ hx.1
      have hnot_strict : ∃ k : Fin (2 * m), inner ℝ (u k) x = h k := by
        by_contra hlt
        push Not at hlt
        have hstrict : ∀ k : Fin (2 * m), inner ℝ (u k) x < h k :=
          fun k => lt_of_le_of_ne (hxP k) (hlt k)
        have hopen : IsOpen (⋂ k : Fin (2 * m), {y : Plane2 | inner ℝ (u k) y < h k}) :=
          isOpen_iInter_of_finite fun k => isOpen_lt (continuous_const.inner continuous_id) continuous_const
        have hsubP : (⋂ k : Fin (2 * m), {y : Plane2 | inner ℝ (u k) y < h k}) ⊆ P := by
          intro y hy k; exact (mem_iInter.mp hy k).le
        exact hx.2 (mem_interior.mpr ⟨_, hsubP, hopen, mem_iInter.mpr hstrict⟩)
      obtain ⟨k, hk_eq⟩ := hnot_strict
      -- Also inner ℝ (u (k + 1)) x ≤ h (k + 1) and inner ℝ (u (k - 1)) x ≤ h (k - 1) by periodicity!
      have hle_all : ∀ j : ℤ, inner ℝ (u j) x ≤ h j := by
        intro j
        let r : ℕ := (j % (2 * m : ℕ)).toNat
        have h2m_pos : (0 : ℤ) < (2 * m : ℕ) := by omega
        have hr_lt : r < 2 * m := by
          have h1 := Int.emod_nonneg j h2m_pos.ne'
          have h2 := Int.emod_lt_of_pos j h2m_pos
          omega
        have hj_eq : u j = u r ∧ h j = h r := by
          have hmod : j = (r : ℤ) + (j / (2 * m : ℕ)) * (2 * m : ℕ) := by
            have h1 := Int.emod_nonneg j h2m_pos.ne'
            have hr_cast : (r : ℤ) = j % (2 * m : ℕ) := Int.toNat_of_nonneg h1
            have hdiv := Int.emod_add_mul_ediv j (2 * m : ℕ)
            have hcomm : (j / (2 * m : ℕ)) * (2 * m : ℕ) = (2 * m : ℕ) * (j / (2 * m : ℕ)) := mul_comm _ _
            linarith
          have hu_mod : u j = u r := by
            simp only [u, unitVec2, Δ, Int.cast_natCast]
            have harg : (j : ℝ) * (π / (m : ℝ)) =
                (r : ℝ) * (π / (m : ℝ)) + ((j / (2 * m : ℕ) : ℤ) : ℝ) * (2 * π) := by
              have hcast : (j : ℝ) = (r : ℝ) + ((j / (2 * m : ℕ) : ℤ) : ℝ) * (2 * (m : ℝ)) := by
                exact_mod_cast hmod
              rw [hcast, add_mul, show ((j / (2 * m : ℕ) : ℤ) : ℝ) * (2 * (m : ℝ)) * (π / (m : ℝ)) =
                ((j / (2 * m : ℕ) : ℤ) : ℝ) * (2 * ((m : ℝ) * (π / (m : ℝ)))) by ring,
                mul_div_cancel₀ _ hm_pos.ne']
            rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
          exact ⟨hu_mod, by simp only [h, hu_mod]⟩
        rw [hj_eq.1, hj_eq.2]
        exact hxP ⟨r, hr_lt⟩
      -- Decompose x in orthonormal basis {u k, v k}: x = (h k) • u k + s • v k!
      let s : ℝ := inner ℝ (v k) x
      have hx_decomp : x = h k • u k + s • v k := by
        have hdet : Real.cos ((k.val : ℝ) * Δ) ^ 2 + Real.sin ((k.val : ℝ) * Δ) ^ 2 = 1 :=
          Real.cos_sq_add_sin_sq _
        have hu_eq : Real.cos ((k.val : ℝ) * Δ) * x 0 + Real.sin ((k.val : ℝ) * Δ) * x 1 = h k := by
          simpa [u, unitVec2, inner_plane2_eq, vec2_zero, vec2_one] using hk_eq
        have hv_eq : -Real.sin ((k.val : ℝ) * Δ) * x 0 + Real.cos ((k.val : ℝ) * Δ) * x 1 = s := by
          simp [s, v, inner_plane2_eq, vec2_zero, vec2_one]
        ext i; fin_cases i
        · change x 0 = (h k • u k + s • v k) 0
          simp only [u, v, unitVec2, Int.cast_natCast, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            vec2_zero]
          rw [← hu_eq, ← hv_eq]
          linear_combination -x 0 * hdet
        · change x 1 = (h k • u k + s • v k) 1
          simp only [u, v, unitVec2, Int.cast_natCast, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            vec2_one]
          rw [← hu_eq, ← hv_eq]
          linear_combination -x 1 * hdet
      have hs_upper : s ≤ sMax k := by
        have h1 := hle_all ((k : ℤ) + 1)
        have h01 := hu_orth k
        have hvu0 : inner ℝ (v k) (u k) = 0 := by rw [real_inner_comm]; exact h01.2.2
        rw [hu_next, hx_decomp, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
            inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right] at h1
        simp only [RCLike.conj_to_real, h01.1, h01.2.1, h01.2.2, hvu0, mul_one, mul_zero,
          add_zero, zero_add] at h1
        simp only [sMax]; rw [le_div_iff₀ hsinΔ]; linarith
      have hs_lower : sMin k ≤ s := by
        have h1 := hle_all ((k : ℤ) - 1)
        have h01 := hu_orth k
        have hvu0 : inner ℝ (v k) (u k) = 0 := by rw [real_inner_comm]; exact h01.2.2
        rw [hu_prev, hx_decomp, inner_sub_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
            inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right] at h1
        simp only [RCLike.conj_to_real, h01.1, h01.2.1, h01.2.2, hvu0, mul_one, mul_zero,
          add_zero, zero_add] at h1
        simp only [sMin]; rw [div_le_iff₀ hsinΔ]; linarith
      simp only [mem_iUnion, Finset.mem_range]
      refine ⟨k.val, k.isLt, ?_⟩
      simp only [seg, segment_eq_image]
      by_cases hlen : sMax k = sMin k
      · refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
        have hs_eq : s = sMin k := le_antisymm (by linarith) hs_lower
        simp only [sub_zero, one_smul, zero_smul, add_zero, hx_decomp, hs_eq]
      · have hpos_len : 0 < sMax k - sMin k := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr hlen))
        let t : ℝ := (s - sMin k) / (sMax k - sMin k)
        refine ⟨t, ⟨div_nonneg (by linarith) hpos_len.le, (div_le_one hpos_len).mpr (by linarith)⟩, ?_⟩
        have hcomb : (1 - t) * sMin k + t * sMax k = s := by
          simp only [t]; field_simp [hpos_len.ne']; ring
        dsimp only
        rw [hx_decomp]
        have hvec : (1 - t) • (h k • u k + sMin k • v k) + t • (h k • u k + sMax k • v k) =
            ((1 - t) + t) • (h k • u k) + ((1 - t) * sMin k + t * sMax k) • v k := by
          rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]
          module
        rw [hvec, show (1 - t) + t = 1 by ring, one_smul, hcomb]
    -- Compute the sum of segment lengths!
    have hseg_nonneg : ∀ k : ℤ, 0 ≤ sMax k - sMin k := by
      intro k
      have hcos_nonneg : 0 ≤ Real.cos Δ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hΔ_le⟩
      have hadd : u (k + 1) + u (k - 1) = (2 * Real.cos Δ) • u k := by
        rw [hu_next, hu_prev]; module
      have hsub := supportFn_subadditive hS_comp hS_ne (u (k + 1)) (u (k - 1))
      rw [hadd, supportFn_smul hS_comp hS_ne (by linarith)] at hsub
      simp only [sMax, sMin]
      have hdiff : (h (k + 1) - h k * Real.cos Δ) / Real.sin Δ -
          -(h (k - 1) - h k * Real.cos Δ) / Real.sin Δ =
          (h (k + 1) + h (k - 1) - 2 * Real.cos Δ * h k) / Real.sin Δ := by ring
      rw [hdiff]
      exact div_nonneg (by linarith) hsinΔ.le
    have hseg_len : ∀ k : ℕ,
        μH[1] (seg k) = ENNReal.ofReal ((h ((k : ℤ) + 1) + h ((k : ℤ) - 1) - 2 * Real.cos Δ * h k) / Real.sin Δ) := by
      intro k
      simp only [seg, MeasureTheory.hausdorffMeasure_segment, edist_dist, dist_eq_norm]
      congr 1
      have hsub : (h k • u k + sMin k • v k) - (h k • u k + sMax k • v k) =
          (-(sMax k - sMin k)) • v k := by
        rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hseg_nonneg k)]
      have hv1 : ‖v k‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, (hu_orth k).2.1, Real.sqrt_one]
      rw [hv1, mul_one]
      simp only [sMax, sMin]; ring
    have hsum_id :
        ∑ k ∈ Finset.range (2 * m),
          (h ((k : ℤ) + 1) + h ((k : ℤ) - 1) - 2 * Real.cos Δ * h k) / Real.sin Δ =
        2 * Real.tan (π / (2 * (m : ℝ))) * ∑ k ∈ Finset.range (2 * m), f ((k : ℝ) * Δ) := by
      have hshift_p : ∑ k ∈ Finset.range (2 * m), h ((k : ℤ) + 1) = ∑ k ∈ Finset.range (2 * m), h k := by
        have h1 := Finset.sum_range_succ' (fun k : ℕ => h (k : ℤ)) (2 * m)
        have h2 := Finset.sum_range_succ (fun k : ℕ => h (k : ℤ)) (2 * m)
        have hwrap : h ((2 * m : ℕ) : ℤ) = h 0 := by
          have := (hper 0).2; simpa using this
        have hcast : ∑ k ∈ Finset.range (2 * m), h ((k : ℤ) + 1) =
            ∑ k ∈ Finset.range (2 * m), h ((k + 1 : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
        have hzero : h ((0 : ℕ) : ℤ) = h 0 := rfl
        rw [hcast]; linarith
      have hshift_m : ∑ k ∈ Finset.range (2 * m), h ((k : ℤ) - 1) = ∑ k ∈ Finset.range (2 * m), h k := by
        have hsplit : 2 * m = (2 * m - 1) + 1 := by omega
        have h1 : ∑ k ∈ Finset.range (2 * m), h ((k : ℤ) - 1) =
            h (-1) + ∑ k ∈ Finset.range (2 * m - 1), h (k : ℤ) := by
          conv_lhs => rw [hsplit, Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_sub]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by push_cast; ring_nf
        have h2 : ∑ k ∈ Finset.range (2 * m), h (k : ℤ) =
            (∑ k ∈ Finset.range (2 * m - 1), h (k : ℤ)) + h ((2 * m - 1 : ℕ) : ℤ) := by
          conv_lhs => rw [hsplit, Finset.sum_range_succ]
        have hwrap : h (-1) = h ((2 * m - 1 : ℕ) : ℤ) := by
          have := (hper (-1)).2
          have heq : (-1 : ℤ) + (2 * m : ℕ) = ((2 * m - 1 : ℕ) : ℤ) := by omega
          rw [heq] at this; exact this.symm
        linarith
      have htrig : (2 - 2 * Real.cos Δ) / Real.sin Δ = 2 * Real.tan (π / (2 * (m : ℝ))) := by
        have hhalf : Δ = 2 * (π / (2 * (m : ℝ))) := by simp only [Δ]; ring
        rw [hhalf, Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
        have hs0 : Real.sin (π / (2 * (m : ℝ))) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
            have : π / (2 * (m : ℝ)) ≤ π / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
            linarith [Real.pi_pos])).ne'
        have hc0 : Real.cos (π / (2 * (m : ℝ))) ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ))], by
            have : π / (2 * (m : ℝ)) ≤ π / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
            linarith [Real.pi_pos]⟩).ne'
        have hsc := Real.sin_sq_add_cos_sq (π / (2 * (m : ℝ)))
        field_simp [hs0, hc0]; nlinarith
      have hf_eq : ∀ k : ℕ, h (k : ℤ) = f ((k : ℝ) * Δ) := fun k => by simp [h, f, u]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, hshift_p, hshift_m]
      have hfactor : (∑ k ∈ Finset.range (2 * m), h k) + (∑ k ∈ Finset.range (2 * m), h k) -
          2 * Real.cos Δ * ∑ k ∈ Finset.range (2 * m), h k =
          (2 - 2 * Real.cos Δ) * ∑ k ∈ Finset.range (2 * m), h k := by ring
      rw [hfactor, mul_div_right_comm, htrig]
      simp_rw [hf_eq]
    calc μH[1] (frontier S)
        ≤ μH[1] (frontier P) := hausdorffMeasure_one_frontier_mono_convex hS_comp hS_conv hS_int hP_comp hSP
      _ ≤ μH[1] (⋃ k ∈ Finset.range (2 * m), seg k) := measure_mono hfr_sub
      _ ≤ ∑ k ∈ Finset.range (2 * m), μH[1] (seg k) := measure_biUnion_finset_le _ _
      _ = ∑ k ∈ Finset.range (2 * m),
            ENNReal.ofReal ((h ((k : ℤ) + 1) + h ((k : ℤ) - 1) - 2 * Real.cos Δ * h k) / Real.sin Δ) := by
          refine Finset.sum_congr rfl fun k _ => hseg_len k
      _ = ENNReal.ofReal (∑ k ∈ Finset.range (2 * m),
            (h ((k : ℤ) + 1) + h ((k : ℤ) - 1) - 2 * Real.cos Δ * h k) / Real.sin Δ) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by
            have := hseg_nonneg k; simp only [sMax, sMin] at this
            have : (h ((k : ℤ) + 1) + h ((k : ℤ) - 1) - 2 * Real.cos Δ * h k) / Real.sin Δ =
                (h ((k : ℤ) + 1) - h k * Real.cos Δ) / Real.sin Δ -
                -(h ((k : ℤ) - 1) - h k * Real.cos Δ) / Real.sin Δ := by ring
            linarith]
      _ = ENNReal.ofReal (2 * Real.tan (π / (2 * (m : ℝ))) *
            ∑ k ∈ Finset.range (2 * m), f ((k : ℝ) * Δ)) := by rw [hsum_id]
  -- Step 2: Take m → ∞: Riemann sum converges to ∫_0^{2π} f(α) dα and 2*tan(π/(2m)) / (π/m) → 1!
  have hlim : Tendsto
      (fun m : ℕ => 2 * Real.tan (π / (2 * (m : ℝ))) *
        ∑ k ∈ Finset.range (2 * m), f ((k : ℝ) * (π / (m : ℝ))))
      atTop (𝓝 (∫ α in (0 : ℝ)..(2 * π), f α)) := by
    -- Rewrite as [tan(π/(2m)) / (π/(2m))] * [(π/m) * ∑_{k=0}^{2m-1} f(k * π / m)]!
    have htan_lim : Tendsto (fun m : ℕ => Real.tan (π / (2 * (m : ℝ))) / (π / (2 * (m : ℝ))))
        atTop (𝓝 1) := by
      have harg0 : Tendsto (fun m : ℕ => π / (2 * (m : ℝ))) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h1 : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          have h2 := h1.const_mul (π / 2)
          simp only [mul_zero] at h2
          exact h2.congr fun m => by ring
        · filter_upwards [Filter.eventually_gt_atTop 0] with m hm
          exact (div_pos Real.pi_pos (by positivity)).ne'
      have hderiv := (Real.hasDerivAt_tan (by rw [Real.cos_zero]; norm_num)).tendsto_slope_zero
      have hderiv' : Tendsto (fun x : ℝ => Real.tan x / x) (𝓝[≠] 0) (𝓝 1) := by
        simpa [Real.tan_zero, sub_zero, zero_add, Real.cos_zero, smul_eq_mul, inv_mul_eq_div] using hderiv
      exact hderiv'.comp harg0
    -- Riemann sum convergence for continuous f on [0, 2π] via uniform continuity:
    have hriem_lim : Tendsto
        (fun m : ℕ => (π / (m : ℝ)) * ∑ k ∈ Finset.range (2 * m), f ((k : ℝ) * (π / (m : ℝ))))
        atTop (𝓝 (∫ α in (0 : ℝ)..(2 * π), f α)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hf_cont.continuousOn (s := Icc 0 (2 * π)))
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hucδ⟩ := huc (ε / (4 * π)) (div_pos hε (by linarith [Real.pi_pos]))
      obtain ⟨N, hN⟩ := exists_nat_gt (π / δ)
      refine ⟨max N 1, fun m hm => ?_⟩
      have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hΔ_lt : π / (m : ℝ) < δ := by
        rw [div_lt_iff₀ hmR]
        have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hm)
        have := (div_lt_iff₀ hδ).mp hN
        nlinarith
      let t : ℕ → ℝ := fun k => (k : ℝ) * (π / (m : ℝ))
      have htele : ∫ α in (0 : ℝ)..(2 * π), f α =
          ∑ k ∈ Finset.range (2 * m), ∫ α in t k..t (k + 1), f α := by
        have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
          (a := t) (f := f) (n := 2 * m)
          (fun k _ => hf_cont.intervalIntegrable _ _)
        have ht0 : t 0 = 0 := by simp [t]
        have ht2m : t (2 * m) = 2 * π := by
          simp only [t, Nat.cast_mul, Nat.cast_ofNat]
          rw [show 2 * (m : ℝ) * (π / (m : ℝ)) = 2 * ((m : ℝ) * (π / (m : ℝ))) by ring,
            mul_div_cancel₀ _ hmR.ne']
        rw [ht0, ht2m] at h; exact h.symm
      rw [Real.dist_eq, htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.range (2 * m),
          |(π / (m : ℝ)) * f (t k) - ∫ α in t k..t (k + 1), f α| ≤
            (ε / (4 * π)) * (π / (m : ℝ)) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have htk_le : t k ≤ t (k + 1) := by
          simp only [t, Nat.cast_add, Nat.cast_one]; linarith [div_pos Real.pi_pos hmR]
        have hdiff_t : t (k + 1) - t k = π / (m : ℝ) := by
          simp only [t, Nat.cast_add, Nat.cast_one]; ring
        have hconst : (π / (m : ℝ)) * f (t k) = ∫ _ in t k..t (k + 1), f (t k) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hdiff_t]
        rw [hconst, ← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (hf_cont.intervalIntegrable _ _)]
        calc |∫ α in t k..t (k + 1), (f (t k) - f α)|
            ≤ ∫ α in t k..t (k + 1), |f (t k) - f α| := by
              have hni := intervalIntegral.norm_integral_le_integral_norm
                (μ := volume) (f := fun α => f (t k) - f α) htk_le
              simpa only [Real.norm_eq_abs] using hni
          _ ≤ ∫ _ in t k..t (k + 1), (ε / (4 * π)) := by
              refine intervalIntegral.integral_mono_on htk_le
                ((continuous_const.sub hf_cont).abs.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun α hα => ?_
              have htk_in : t k ∈ Icc 0 (2 * π) := by
                refine ⟨by simp only [t]; positivity, ?_⟩
                simp only [t]
                have hkR : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk.le
                have := mul_le_mul_of_nonneg_right hkR (div_nonneg Real.pi_pos.le hmR.le)
                rwa [show 2 * (m : ℝ) * (π / (m : ℝ)) = 2 * ((m : ℝ) * (π / (m : ℝ))) by ring,
                  mul_div_cancel₀ _ hmR.ne'] at this
              have hα_in : α ∈ Icc 0 (2 * π) := by
                refine ⟨le_trans htk_in.1 hα.1, le_trans hα.2 ?_⟩
                simp only [t]
                have hk1R : ((k + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk
                have := mul_le_mul_of_nonneg_right hk1R (div_nonneg Real.pi_pos.le hmR.le)
                rwa [show 2 * (m : ℝ) * (π / (m : ℝ)) = 2 * ((m : ℝ) * (π / (m : ℝ))) by ring,
                  mul_div_cancel₀ _ hmR.ne'] at this
              have hdist : dist (t k) α < δ := by
                rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hα.1)]
                linarith [hα.2]
              have hcl := hucδ (t k) htk_in α hα_in hdist
              rw [Real.dist_eq] at hcl; exact hcl.le
          _ = (ε / (4 * π)) * (π / (m : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hdiff_t]; ring
      calc |∑ k ∈ Finset.range (2 * m), ((π / (m : ℝ)) * f (t k) - ∫ α in t k..t (k + 1), f α)|
          ≤ ∑ k ∈ Finset.range (2 * m), |(π / (m : ℝ)) * f (t k) - ∫ α in t k..t (k + 1), f α| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range (2 * m), (ε / (4 * π)) * (π / (m : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
            field_simp [Real.pi_pos.ne', hmR.ne']; ring
        _ < ε := half_lt_self hε
    have hprod := htan_lim.mul hriem_lim
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi2m : π / (2 * (m : ℝ)) ≠ 0 := (div_pos Real.pi_pos (by positivity)).ne'
    have hfac : Real.tan (π / (2 * (m : ℝ))) / (π / (2 * (m : ℝ))) * (π / (m : ℝ)) =
        2 * Real.tan (π / (2 * (m : ℝ))) := by
      field_simp [Real.pi_pos.ne', hmR]
    rw [← mul_assoc, hfac]
  exact ge_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim)
    (by filter_upwards [Filter.eventually_ge_atTop 2] with m hm; exact hpoly_bound m hm)

-- ============================================================================
-- SECTION 5B: GENERAL PERIMETER BOUNDS AND PLANE ISOMETRY BRIDGE
-- ============================================================================

lemma sectionPerimeter_eq_of_finrank_two {K : Set Space} {P : Plane}
    (h : Module.finrank ℝ (affineSpan ℝ (slice K P)).direction = 2) :
    sectionPerimeter K P = μH[1] (intrinsicFrontier ℝ (slice K P)) := by
  change (if Module.finrank ℝ (affineSpan ℝ (slice K P)).direction = 2 then _ else _) = _
  rw [if_pos h]

lemma sectionPerimeter_eq_of_finrank_ne_two {K : Set Space} {P : Plane}
    (h : Module.finrank ℝ (affineSpan ℝ (slice K P)).direction ≠ 2) :
    sectionPerimeter K P = 2 * Metric.ediam (slice K P) := by
  change (if Module.finrank ℝ (affineSpan ℝ (slice K P)).direction = 2 then _ else _) = _
  rw [if_neg h]

/-- Concavity of square root: `√(X - Y) + √(X + Y) ≤ 2 * √X`. -/
lemma sqrt_sub_add_sqrt_add_le {X Y : ℝ} (h1 : 0 ≤ X - Y) (h2 : 0 ≤ X + Y) :
    √(X - Y) + √(X + Y) ≤ 2 * √X := by
  have hX : 0 ≤ X := by linarith
  have hprod : √(X - Y) * √(X + Y) ≤ X := by
    rw [← Real.sqrt_mul h1]
    refine Real.sqrt_le_iff.mpr ⟨hX, ?_⟩
    nlinarith [sq_nonneg Y]
  have hsq : (√(X - Y) + √(X + Y)) ^ 2 ≤ (2 * √X) ^ 2 := by
    have hs1 : √(X - Y) ^ 2 = X - Y := Real.sq_sqrt h1
    have hs2 : √(X + Y) ^ 2 = X + Y := Real.sq_sqrt h2
    have hsX : √X ^ 2 = X := Real.sq_sqrt hX
    nlinarith
  nlinarith [Real.sqrt_nonneg (X - Y), Real.sqrt_nonneg (X + Y), Real.sqrt_nonneg X]

/-- Integral of `|inner ℝ w (unitVec2 α)|` over `[0, 2π]` equals `4 * ‖w‖`. -/
lemma integral_abs_inner_unitVec2 (w : Plane2) :
    ∫ α in (0 : ℝ)..(2 * π), |inner ℝ w (unitVec2 α)| = 4 * ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; simp
  have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set r := ‖w‖
  have hsq : (w 0) ^ 2 + (w 1) ^ 2 = r ^ 2 := by
    have hnorm : r = √((w 0) ^ 2 + (w 1) ^ 2) := by
      simp only [r, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hnorm, Real.sq_sqrt (by positivity)]
  have hdiv_le : |w 0 / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    have : (w 0) ^ 2 ≤ r ^ 2 := by nlinarith
    nlinarith [sq_abs (w 0), abs_nonneg (w 0)]
  set θ₀ := Real.arccos (w 0 / r)
  set α₀ := if 0 ≤ w 1 then θ₀ else -θ₀
  have hw0 : w 0 = r * Real.cos α₀ := by
    have hc : Real.cos θ₀ = w 0 / r := Real.cos_arccos (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2
    by_cases h1 : 0 ≤ w 1
    · simp only [α₀, h1, ↓reduceIte, hc]; exact (mul_div_cancel₀ _ hr_pos.ne').symm
    · simp only [α₀, h1, ↓reduceIte, Real.cos_neg, hc]; exact (mul_div_cancel₀ _ hr_pos.ne').symm
  have hw1 : w 1 = r * Real.sin α₀ := by
    have hs : Real.sin θ₀ = √(1 - (w 0 / r) ^ 2) := Real.sin_arccos (w 0 / r)
    have hrad : 1 - (w 0 / r) ^ 2 = (w 1 / r) ^ 2 := by
      field_simp [hr_pos.ne']; linarith
    have hsabs : Real.sin θ₀ = |w 1| / r := by
      rw [hs, hrad, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr_pos]
    by_cases h1 : 0 ≤ w 1
    · simp only [α₀, h1, ↓reduceIte, hsabs, abs_of_nonneg h1]
      exact (mul_div_cancel₀ _ hr_pos.ne').symm
    · push Not at h1
      simp only [α₀, not_le.mpr h1, ↓reduceIte, Real.sin_neg, hsabs, abs_of_neg h1]
      have : r * -(-w 1 / r) = w 1 := by field_simp [hr_pos.ne']
      exact this.symm
  have hinner : ∀ α : ℝ, |inner ℝ w (unitVec2 α)| = r * |Real.cos (α - α₀)| := by
    intro α
    have h1 : inner ℝ w (unitVec2 α) = r * Real.cos (α - α₀) := by
      rw [inner_plane2_eq, unitVec2, vec2_zero, vec2_one, hw0, hw1, Real.cos_sub]
      ring
    rw [h1, abs_mul, abs_of_pos hr_pos]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  have hshift : ∫ α in (0 : ℝ)..(2 * π), |Real.cos (α - α₀)| =
      ∫ t in (0 - α₀)..(2 * π - α₀), |Real.cos t| :=
    intervalIntegral.integral_comp_sub_right (fun t => |Real.cos t|) α₀
  have hper : Function.Periodic (fun t : ℝ => |Real.cos t|) (2 * π) := fun t => by
    simp [Real.cos_add_two_pi]
  have hper_eq : ∫ t in (0 - α₀)..(2 * π - α₀), |Real.cos t| =
      ∫ t in (0 : ℝ)..(2 * π), |Real.cos t| := by
    have h := hper.intervalIntegral_add_eq (-α₀) 0
    have ha1 : (0 : ℝ) - α₀ = -α₀ := by ring
    have ha2 : 2 * π - α₀ = -α₀ + 2 * π := by ring
    have ha3 : (0 : ℝ) + 2 * π = 2 * π := by ring
    rw [ha1, ha2, h, ha3]
  have habs_cos : ∫ t in (0 : ℝ)..(2 * π), |Real.cos t| = 4 := by
    have hcont : Continuous (fun t : ℝ => |Real.cos t|) := Real.continuous_cos.abs
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 (π / 2)) (hcont.intervalIntegrable (π / 2) (3 * π / 2))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 (3 * π / 2)) (hcont.intervalIntegrable (3 * π / 2) (2 * π))
    have hI1 : ∫ t in (0 : ℝ)..(π / 2), |Real.cos t| = 1 := by
      have hc : ∫ t in (0 : ℝ)..(π / 2), |Real.cos t| = ∫ t in (0 : ℝ)..(π / 2), Real.cos t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩)
      rw [hc, integral_cos, Real.sin_pi_div_two, Real.sin_zero]; ring
    have hI2 : ∫ t in (π / 2)..(3 * π / 2), |Real.cos t| = 2 := by
      have hc : ∫ t in (π / 2)..(3 * π / 2), |Real.cos t| = ∫ t in (π / 2)..(3 * π / 2), (-Real.cos t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
        exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
      rw [hc, intervalIntegral.integral_neg, integral_cos]
      have hs3 : Real.sin (3 * π / 2) = -1 := by
        rw [show (3 * π / 2 : ℝ) = π + π / 2 by ring, Real.sin_add, Real.sin_pi, Real.cos_pi,
          Real.sin_pi_div_two]; ring
      rw [hs3, Real.sin_pi_div_two]; ring
    have hI3 : ∫ t in (3 * π / 2)..(2 * π), |Real.cos t| = 1 := by
      have hc : ∫ t in (3 * π / 2)..(2 * π), |Real.cos t| = ∫ t in (3 * π / 2)..(2 * π), Real.cos t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
        have hcos_eq : Real.cos t = Real.cos (t - 2 * π) := by
          rw [show t = (t - 2 * π) + 2 * π by ring, Real.cos_add_two_pi]; ring_nf
        rw [hcos_eq]
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩)
      rw [hc, integral_cos]
      have hs3 : Real.sin (3 * π / 2) = -1 := by
        rw [show (3 * π / 2 : ℝ) = π + π / 2 by ring, Real.sin_add, Real.sin_pi, Real.cos_pi,
          Real.sin_pi_div_two]; ring
      rw [Real.sin_two_pi, hs3]; ring
    linarith
  rw [hshift, hper_eq, habs_cos]; ring

/-- Total variation along a closed cycle dominates twice any chord. -/
lemma cycle_two_mul_sub_le_tv {M : ℕ} (a : ℕ → ℝ) (hloop : a M = a 0)
    {i j : ℕ} (hi : i < M) (hj : j < M) :
    2 * (a i - a j) ≤ ∑ k ∈ Finset.range M, |a (k + 1) - a k| := by
  have hseg : ∀ p q : ℕ, p ≤ q → |a q - a p| ≤ ∑ k ∈ Finset.Ico p q, |a (k + 1) - a k| := by
    intro p q hpq
    induction q with
    | zero =>
      have hp0 : p = 0 := Nat.eq_zero_of_le_zero hpq
      subst hp0; simp
    | succ q ih =>
      by_cases hlt : p ≤ q
      · rw [Finset.sum_Ico_succ_top hlt]
        calc |a (q + 1) - a p| = |(a (q + 1) - a q) + (a q - a p)| := by ring_nf
          _ ≤ |a (q + 1) - a q| + |a q - a p| := abs_add_le _ _
          _ ≤ |a (q + 1) - a q| + ∑ k ∈ Finset.Ico p q, |a (k + 1) - a k| := by linarith [ih hlt]
          _ = (∑ k ∈ Finset.Ico p q, |a (k + 1) - a k|) + |a (q + 1) - a q| := add_comm _ _
      · have hpeq : p = q + 1 := by omega
        subst hpeq; simp
  set p := min i j
  set q := max i j
  have hpq : p ≤ q := min_le_max
  have hqM : q ≤ M := le_of_lt (max_lt hi hj)
  have h1 : |a q - a p| ≤ ∑ k ∈ Finset.Ico p q, |a (k + 1) - a k| := hseg p q hpq
  have h2 : |a q - a p| ≤ (∑ k ∈ Finset.Ico q M, |a (k + 1) - a k|) +
      ∑ k ∈ Finset.Ico 0 p, |a (k + 1) - a k| := by
    calc |a q - a p| = |(a q - a M) + (a 0 - a p)| := by rw [hloop]; ring_nf
      _ ≤ |a q - a M| + |a 0 - a p| := abs_add_le _ _
      _ = |a M - a q| + |a p - a 0| := by rw [abs_sub_comm (a q), abs_sub_comm (a 0)]
      _ ≤ (∑ k ∈ Finset.Ico q M, |a (k + 1) - a k|) +
          ∑ k ∈ Finset.Ico 0 p, |a (k + 1) - a k| := add_le_add (hseg q M hqM) (hseg 0 p (Nat.zero_le p))
  have hsum : (∑ k ∈ Finset.Ico 0 p, |a (k + 1) - a k|) +
      (∑ k ∈ Finset.Ico p q, |a (k + 1) - a k|) +
      (∑ k ∈ Finset.Ico q M, |a (k + 1) - a k|) =
      ∑ k ∈ Finset.range M, |a (k + 1) - a k| := by
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le p) hpq,
      Finset.sum_Ico_consecutive _ (Nat.zero_le q) hqM, Nat.Ico_zero_eq_range]
  have habs_ij : a i - a j ≤ |a q - a p| := by
    rcases le_total i j with hij | hji
    · have hp : p = i := min_eq_left hij
      have hq : q = j := max_eq_right hij
      rw [hp, hq]; linarith [neg_le_abs (a j - a i)]
    · have hp : p = j := min_eq_right hji
      have hq : q = i := max_eq_left hji
      rw [hp, hq]; exact le_abs_self _
  linarith

/-- Support integral bounded by polygonal perimeter plus tolerance `2πδ`. -/
lemma support_integral_le_polygon_eps {S : Set Plane2} (hS : IsCompact S) (hne : S.Nonempty)
    {M : ℕ} (v : ℕ → Plane2) (hloop : v M = v 0) {δ : ℝ}
    (hdom : ∀ x ∈ S, ∀ u : Plane2, ‖u‖ = 1 →
      ∃ k ∈ Finset.range M, inner ℝ u x ≤ inner ℝ u (v k) + δ) :
    ∫ α in (0 : ℝ)..(2 * π), supportFn S (unitVec2 α) ≤
      2 * π * δ + ∑ k ∈ Finset.range M, ‖v (k + 1) - v k‖ := by
  have hf_cont : Continuous (fun α : ℝ => supportFn S (unitVec2 α)) :=
    (supportFn_continuous hS hne).comp continuous_unitVec2
  have hneg_eq : ∫ α in (0 : ℝ)..(2 * π), supportFn S (-unitVec2 α) =
      ∫ α in (0 : ℝ)..(2 * π), supportFn S (unitVec2 α) := by
    have hpt : ∀ α : ℝ, -unitVec2 α = unitVec2 (α + π) := by
      intro α; ext i; fin_cases i
      · simp [unitVec2, Real.cos_add_pi]
      · simp [unitVec2, Real.sin_add_pi]
    simp_rw [hpt]
    rw [intervalIntegral.integral_comp_add_right (fun t => supportFn S (unitVec2 t)) π]
    have hper : Function.Periodic (fun t : ℝ => supportFn S (unitVec2 t)) (2 * π) := fun t => by
      have : unitVec2 (t + 2 * π) = unitVec2 t := by
        ext i; fin_cases i <;> simp [unitVec2, Real.cos_add_two_pi, Real.sin_add_two_pi]
      dsimp only; rw [this]
    have h := hper.intervalIntegral_add_eq π 0
    have h1 : (0 : ℝ) + π = π := by ring
    have h2 : 2 * π + π = π + 2 * π := by ring
    have h3 : (0 : ℝ) + 2 * π = 2 * π := by ring
    rw [h1, h2, h, h3]
  have hpoint : ∀ α : ℝ, 2 * (supportFn S (unitVec2 α) + supportFn S (-unitVec2 α)) ≤
      4 * δ + ∑ k ∈ Finset.range M, |inner ℝ (v (k + 1) - v k) (unitVec2 α)| := by
    intro α
    set u := unitVec2 α
    have hu_norm : ‖u‖ = 1 := norm_unitVec2 α
    have hneg_norm : ‖-u‖ = 1 := by rw [norm_neg]; exact hu_norm
    obtain ⟨x₁, hx₁S, hx₁max⟩ := hS.exists_isMaxOn hne
      (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
    obtain ⟨x₂, hx₂S, hx₂max⟩ := hS.exists_isMaxOn hne
      (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
    have hsup1 : supportFn S u ≤ inner ℝ u x₁ := by
      rw [supportFn_le_iff hS hne]; exact fun x hx => hx₁max hx
    have hsup2 : supportFn S (-u) ≤ inner ℝ (-u) x₂ := by
      rw [supportFn_le_iff hS hne]; exact fun x hx => hx₂max hx
    obtain ⟨i, hi, hi_le⟩ := hdom x₁ hx₁S u hu_norm
    obtain ⟨j, hj, hj_le⟩ := hdom x₂ hx₂S (-u) hneg_norm
    rw [Finset.mem_range] at hi hj
    let a : ℕ → ℝ := fun k => inner ℝ u (v k)
    have ha_loop : a M = a 0 := by simp only [a, hloop]
    have htv := cycle_two_mul_sub_le_tv a ha_loop hi hj
    have hj_neg : inner ℝ (-u) (v j) = -a j := by simp [a, inner_neg_left]
    have hterm : ∀ k : ℕ, |a (k + 1) - a k| = |inner ℝ (v (k + 1) - v k) u| := by
      intro k
      simp only [a]
      rw [← inner_sub_right, real_inner_comm]
    simp_rw [hterm] at htv
    linarith
  have hint_lhs : IntervalIntegrable
      (fun α : ℝ => 2 * (supportFn S (unitVec2 α) + supportFn S (-unitVec2 α))) volume 0 (2 * π) := by
    have h1 : Continuous (fun α : ℝ => supportFn S (-unitVec2 α)) :=
      (supportFn_continuous hS hne).comp continuous_unitVec2.neg
    exact (continuous_const.mul (hf_cont.add h1)).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable
      (fun α : ℝ => 4 * δ + ∑ k ∈ Finset.range M, |inner ℝ (v (k + 1) - v k) (unitVec2 α)|)
      volume 0 (2 * π) := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.add (continuous_finset_sum _ fun k _ => ?_)
    exact (continuous_const.inner continuous_unitVec2).abs
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_lhs hint_rhs
    (fun α _ => hpoint α)
  have hlhs_eval : ∫ α in (0 : ℝ)..(2 * π),
      2 * (supportFn S (unitVec2 α) + supportFn S (-unitVec2 α)) =
      4 * ∫ α in (0 : ℝ)..(2 * π), supportFn S (unitVec2 α) := by
    have h1 : Continuous (fun α : ℝ => supportFn S (-unitVec2 α)) :=
      (supportFn_continuous hS hne).comp continuous_unitVec2.neg
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _) (h1.intervalIntegrable _ _),
      hneg_eq]
    ring
  have hrhs_eval : ∫ α in (0 : ℝ)..(2 * π),
      (4 * δ + ∑ k ∈ Finset.range M, |inner ℝ (v (k + 1) - v k) (unitVec2 α)|) =
      8 * π * δ + 4 * ∑ k ∈ Finset.range M, ‖v (k + 1) - v k‖ := by
    have hsum_cont : Continuous (fun α : ℝ =>
        ∑ k ∈ Finset.range M, |inner ℝ (v (k + 1) - v k) (unitVec2 α)|) :=
      continuous_finset_sum _ fun k _ => (continuous_const.inner continuous_unitVec2).abs
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (hsum_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_finset_sum (fun k _ =>
        ((continuous_const.inner continuous_unitVec2).abs).intervalIntegrable _ _)]
    simp_rw [integral_abs_inner_unitVec2]
    rw [← Finset.mul_sum]; ring
  rw [hlhs_eval, hrhs_eval] at hmono
  linarith

/-- Support integral bounded by total arc length of 4 closed-loop C1 arcs dominating `S`. -/
lemma support_integral_le_four_arcs {S : Set Plane2} (hS : IsCompact S) (hne : S.Nonempty)
    (γ γ' : Fin 4 → ℝ → Plane2)
    (hderiv : ∀ j : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (γ j) (γ' j t) t)
    (hcont' : ∀ j : Fin 4, ContinuousOn (γ' j) (Icc 0 1))
    (hloop0 : γ 0 1 = γ 1 0) (hloop1 : γ 1 1 = γ 2 0)
    (hloop2 : γ 2 1 = γ 3 0) (hloop3 : γ 3 1 = γ 0 0)
    (hdom : ∀ x ∈ S, ∀ u : Plane2, ‖u‖ = 1 →
      ∃ (j : Fin 4) (t : ℝ), t ∈ Icc 0 1 ∧ inner ℝ u x ≤ inner ℝ u (γ j t)) :
    ∫ α in (0 : ℝ)..(2 * π), supportFn S (unitVec2 α) ≤
      ∑ j : Fin 4, ∫ t in (0 : ℝ)..1, ‖γ' j t‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hγ_cont : ∀ j : Fin 4, ContinuousOn (γ j) (Icc 0 1) := fun j t ht =>
    (hderiv j t ht).continuousAt.continuousWithinAt
  have huc : ∀ j : Fin 4, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      dist t s < δ → ‖γ j t - γ j s‖ < ε / (2 * π) := by
    intro j
    have hucj := isCompact_Icc.uniformContinuousOn_of_continuous (hγ_cont j)
    rw [Metric.uniformContinuousOn_iff] at hucj
    obtain ⟨δ, hδ, h⟩ := hucj (ε / (2 * π)) (div_pos hε (by positivity))
    exact ⟨δ, hδ, fun t ht s hs hts => by rw [← dist_eq_norm]; exact h t ht s hs hts⟩
  obtain ⟨δ0, hδ0, h0⟩ := huc 0
  obtain ⟨δ1, hδ1, h1⟩ := huc 1
  obtain ⟨δ2, hδ2, h2⟩ := huc 2
  obtain ⟨δ3, hδ3, h3⟩ := huc 3
  set δ := min (min δ0 δ1) (min δ2 δ3)
  have hδ : 0 < δ := lt_min (lt_min hδ0 hδ1) (lt_min hδ2 hδ3)
  have hall_uc : ∀ (j : Fin 4), ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      dist t s < δ → ‖γ j t - γ j s‖ < ε / (2 * π) := by
    intro j t ht s hs hts
    fin_cases j
    · exact h0 t ht s hs (lt_of_lt_of_le hts (le_trans (min_le_left _ _) (min_le_left _ _)))
    · exact h1 t ht s hs (lt_of_lt_of_le hts (le_trans (min_le_left _ _) (min_le_right _ _)))
    · exact h2 t ht s hs (lt_of_lt_of_le hts (le_trans (min_le_right _ _) (min_le_left _ _)))
    · exact h3 t ht s hs (lt_of_lt_of_le hts (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
  set N := max N0 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have h1N_lt : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNR]
    have hN0le : (N0 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have := (div_lt_iff₀ hδ).mp hN0
    nlinarith
  let v : ℕ → Plane2 := fun k =>
    if hk : k < 4 * N then
      γ ⟨k / N, Nat.div_lt_of_lt_mul (by linarith)⟩ (((k % N : ℕ) : ℝ) / (N : ℝ))
    else γ 0 0
  have hv_loop : v (4 * N) = v 0 := by
    have h0lt : 0 < 4 * N := by omega
    simp only [v, lt_irrefl, ↓reduceDIte, h0lt, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, zero_div]
    rfl
  have hv_dom : ∀ x ∈ S, ∀ u : Plane2, ‖u‖ = 1 →
      ∃ k ∈ Finset.range (4 * N), inner ℝ u x ≤ inner ℝ u (v k) + ε / (2 * π) := by
    intro x hx u hu
    obtain ⟨j, t, ht, hux⟩ := hdom x hx u hu
    let r : ℕ := min (Nat.floor (t * (N : ℝ))) (N - 1)
    have hr_lt : r < N := by omega
    let k : ℕ := j.val * N + r
    have hk_lt : k < 4 * N := by
      calc j.val * N + r < j.val * N + N := Nat.add_lt_add_left hr_lt _
        _ = (j.val + 1) * N := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_right N (by omega)
    have hk_div : k / N = j.val := by
      simp only [k]
      rw [mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hr_lt, add_zero]
    have hk_mod : k % N = r := by
      simp only [k]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hvk : v k = γ j ((r : ℝ) / (N : ℝ)) := by
      simp only [v, hk_lt, ↓reduceDIte, hk_div, hk_mod]
    have hr_in : (r : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hNR]
      exact_mod_cast hr_lt.le
    have hdist : dist t ((r : ℝ) / (N : ℝ)) < δ := by
      rw [Real.dist_eq]
      have hle : |t - (r : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
        rw [abs_le]
        by_cases hfl : Nat.floor (t * (N : ℝ)) ≤ N - 1
        · have hr_eq : r = Nat.floor (t * (N : ℝ)) := min_eq_left hfl
          have h1 : (r : ℝ) ≤ t * (N : ℝ) := by
            rw [hr_eq]; exact Nat.floor_le (by nlinarith [ht.1, hNR])
          have h2 : t * (N : ℝ) < (r : ℝ) + 1 := by
            rw [hr_eq]; exact Nat.lt_floor_add_one (t * (N : ℝ))
          constructor
          · have h1' : (r : ℝ) / (N : ℝ) ≤ t := (div_le_iff₀ hNR).mpr h1
            linarith [div_pos zero_lt_one hNR]
          · have hadd : (r : ℝ) / (N : ℝ) + 1 / (N : ℝ) = ((r : ℝ) + 1) / (N : ℝ) := by ring
            have h2' : t < ((r : ℝ) + 1) / (N : ℝ) := (lt_div_iff₀ hNR).mpr h2
            linarith
        · push Not at hfl
          have hr_eq : r = N - 1 := min_eq_right (by omega)
          have hN1 : (N : ℝ) ≤ t * (N : ℝ) := by
            have : N ≤ Nat.floor (t * (N : ℝ)) := by omega
            exact le_trans (by exact_mod_cast this) (Nat.floor_le (by nlinarith [ht.1, hNR]))
          have ht1 : t = 1 := le_antisymm ht.2 (by nlinarith)
          have hr_real : (r : ℝ) = (N : ℝ) - 1 := by
            rw [hr_eq, Nat.cast_sub (by omega), Nat.cast_one]
          rw [ht1, hr_real]
          have heq : 1 - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) := by field_simp [hNR.ne']; ring
          rw [heq]; constructor <;> linarith [div_pos zero_lt_one hNR]
      exact lt_of_le_of_lt hle h1N_lt
    have hdiff_lt := hall_uc j t ht ((r : ℝ) / (N : ℝ)) hr_in hdist
    have hcs : inner ℝ u (γ j t - γ j ((r : ℝ) / (N : ℝ))) ≤ ‖γ j t - γ j ((r : ℝ) / (N : ℝ))‖ := by
      calc inner ℝ u (γ j t - γ j ((r : ℝ) / (N : ℝ)))
          ≤ ‖u‖ * ‖γ j t - γ j ((r : ℝ) / (N : ℝ))‖ := real_inner_le_norm _ _
        _ = ‖γ j t - γ j ((r : ℝ) / (N : ℝ))‖ := by rw [hu, one_mul]
    rw [inner_sub_right] at hcs
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    rw [hvk]; linarith
  have hpoly := support_integral_le_polygon_eps hS hne v hv_loop hv_dom
  have h2pi : 2 * π * (ε / (2 * π)) = ε := by field_simp [Real.pi_pos.ne']
  rw [h2pi] at hpoly
  -- Bound each arc's polygonal length by its derivative integral!
  have harc : ∀ j : Fin 4, ∑ r ∈ Finset.range N, ‖v (j.val * N + r + 1) - v (j.val * N + r)‖ ≤
      ∫ t in (0 : ℝ)..1, ‖γ' j t‖ := by
    intro j
    let s : ℕ → ℝ := fun r => (r : ℝ) / (N : ℝ)
    have hstep : ∀ r ∈ Finset.range N,
        ‖v (j.val * N + r + 1) - v (j.val * N + r)‖ ≤ ∫ t in s r..s (r + 1), ‖γ' j t‖ := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hk_lt : j.val * N + r < 4 * N := by
        calc j.val * N + r < j.val * N + N := Nat.add_lt_add_left hr _
          _ = (j.val + 1) * N := by ring
          _ ≤ 4 * N := Nat.mul_le_mul_right N (by omega)
      have hvk : v (j.val * N + r) = γ j (s r) := by
        simp only [v, hk_lt, ↓reduceDIte, s]
        have hd : (j.val * N + r) / N = j.val := by
          rw [mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hr, add_zero]
        have hm : (j.val * N + r) % N = r := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        simp only [hd, hm]
      have hvk1 : v (j.val * N + r + 1) = γ j (s (r + 1)) := by
        have hmk : ∀ (a : ℕ) (ha : a < 4) (m : Fin 4), a = m.val → (⟨a, ha⟩ : Fin 4) = m :=
          fun _ _ _ h => Fin.ext h
        by_cases hr1 : r + 1 < N
        · have hk1_lt : j.val * N + (r + 1) < 4 * N := by
            calc j.val * N + (r + 1) < j.val * N + N := Nat.add_lt_add_left hr1 _
              _ = (j.val + 1) * N := by ring
              _ ≤ 4 * N := Nat.mul_le_mul_right N (by omega)
          have heq_idx : j.val * N + r + 1 = j.val * N + (r + 1) := by omega
          rw [heq_idx]
          dsimp only [v]
          rw [dif_pos hk1_lt]
          have hd : (j.val * N + (r + 1)) / N = j.val := by
            rw [mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hr1, add_zero]
          have hm : (j.val * N + (r + 1)) % N = r + 1 := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
          simp only [hm, s]
          rw [hmk _ _ j hd]
        · have hrN : r + 1 = N := by omega
          have hs1 : s (r + 1) = 1 := by simp only [s, hrN]; exact div_self hNR.ne'
          rw [hs1]
          have hidx : j.val * N + r + 1 = (j.val + 1) * N := by nlinarith
          rw [hidx]
          fin_cases j
          · have hlt : (0 + 1) * N < 4 * N := by omega
            change v ((0 + 1) * N) = γ 0 1
            dsimp only [v]; rw [dif_pos hlt]
            simp only [zero_add, one_mul, Nat.div_self hN_pos, Nat.mod_self, Nat.cast_zero, zero_div]
            exact hloop0.symm
          · have hlt : (1 + 1) * N < 4 * N := by omega
            change v ((1 + 1) * N) = γ 1 1
            dsimp only [v]; rw [dif_pos hlt]
            have hd : (1 + 1) * N / N = 2 := by rw [Nat.mul_div_cancel _ hN_pos]
            have hm : (1 + 1) * N % N = 0 := Nat.mul_mod_left 2 N
            simp only [hm, Nat.cast_zero, zero_div]
            rw [hmk _ _ 2 hd]; exact hloop1.symm
          · have hlt : (2 + 1) * N < 4 * N := by omega
            change v ((2 + 1) * N) = γ 2 1
            dsimp only [v]; rw [dif_pos hlt]
            have hd : (2 + 1) * N / N = 3 := by rw [Nat.mul_div_cancel _ hN_pos]
            have hm : (2 + 1) * N % N = 0 := Nat.mul_mod_left 3 N
            simp only [hm, Nat.cast_zero, zero_div]
            rw [hmk _ _ 3 hd]; exact hloop2.symm
          · have hnot : ¬ (3 + 1) * N < 4 * N := by omega
            change v ((3 + 1) * N) = γ 3 1
            dsimp only [v]; rw [dif_neg hnot]
            exact hloop3.symm
      rw [hvk, hvk1]
      have hs_le : s r ≤ s (r + 1) := by
        simp only [s]; apply div_le_div_of_nonneg_right _ hNR.le; exact_mod_cast Nat.le_succ r
      have hsub_Icc : Icc (s r) (s (r + 1)) ⊆ Icc 0 1 := fun t ht => by
        refine ⟨le_trans (by simp only [s]; positivity) ht.1, le_trans ht.2 ?_⟩
        simp only [s]; rw [div_le_one hNR]; exact_mod_cast hr
      have hftc : ∫ t in s r..s (r + 1), γ' j t = γ j (s (r + 1)) - γ j (s r) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => by rw [uIcc_of_le hs_le] at ht; exact hderiv j t (hsub_Icc ht))
          ((hcont' j |>.mono (by rw [uIcc_of_le hs_le]; exact hsub_Icc)).intervalIntegrable)
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hs_le
    have htele : ∑ r ∈ Finset.range N, ∫ t in s r..s (r + 1), ‖γ' j t‖ =
        ∫ t in (0 : ℝ)..1, ‖γ' j t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := s) (f := fun t => ‖γ' j t‖) (n := N) (fun r hr => by
          have hs_le : s r ≤ s (r + 1) := by
            simp only [s]; apply div_le_div_of_nonneg_right _ hNR.le; exact_mod_cast Nat.le_succ r
          have hsub : Icc (s r) (s (r + 1)) ⊆ Icc 0 1 := fun t ht => by
            refine ⟨le_trans (by simp only [s]; positivity) ht.1, le_trans ht.2 ?_⟩
            simp only [s]; rw [div_le_one hNR]; exact_mod_cast hr
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hs_le]
          exact ((hcont' j).mono hsub).norm)
      have hs0 : s 0 = 0 := by simp [s]
      have hsN : s N = 1 := by simp only [s]; exact div_self hNR.ne'
      rw [hs0, hsN] at h; exact h
    calc ∑ r ∈ Finset.range N, ‖v (j.val * N + r + 1) - v (j.val * N + r)‖
        ≤ ∑ r ∈ Finset.range N, ∫ t in s r..s (r + 1), ‖γ' j t‖ := Finset.sum_le_sum hstep
      _ = ∫ t in (0 : ℝ)..1, ‖γ' j t‖ := htele
  have hsplit : ∑ k ∈ Finset.range (4 * N), ‖v (k + 1) - v k‖ =
      ∑ j : Fin 4, ∑ r ∈ Finset.range N, ‖v (j.val * N + r + 1) - v (j.val * N + r)‖ := by
    have h1 : ∀ m : ℕ, ∑ k ∈ Finset.range (m * N), ‖v (k + 1) - v k‖ =
        ∑ q ∈ Finset.range m, ∑ r ∈ Finset.range N, ‖v (q * N + r + 1) - v (q * N + r)‖ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    rw [h1 4, Fin.sum_univ_four]
    simp [Finset.sum_range_succ]
  have htot := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => harc j)
  linarith

/-- Affine isometry `Plane2 →ᵃⁱ[ℝ] Space` onto `mkPlane n hn d` given an orthonormal pair
    `e₁, e₂` orthogonal to `n`. -/
noncomputable def planeIso (n e₁ e₂ : Space) (d : ℝ)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0) :
    Plane2 →ᵃⁱ[ℝ] Space :=
  let L : Plane2 →ₗᵢ[ℝ] Space :=
    { toLinearMap :=
        { toFun := fun p => p 0 • e₁ + p 1 • e₂
          map_add' := fun p q => by
            simp only [PiLp.add_apply, add_smul]; abel
          map_smul' := fun c p => by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
      norm_map' := fun p => by
        have hsq : ‖p 0 • e₁ + p 1 • e₂‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
            inner_smul_left, inner_smul_right, h12]
          simp
        have hp : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
          simp [Real.norm_eq_abs, sq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq.trans hp.symm) }
  (AffineIsometryEquiv.vaddConst ℝ (d • n)).toAffineIsometry.comp L.toAffineIsometry

lemma planeIso_apply (n e₁ e₂ : Space) (d : ℝ) (he₁ he₂ h12) (p : Plane2) :
    planeIso n e₁ e₂ d he₁ he₂ h12 p = d • n + p 0 • e₁ + p 1 • e₂ := by
  change (p 0 • e₁ + p 1 • e₂) + d • n = d • n + p 0 • e₁ + p 1 • e₂
  abel

lemma planeIso_range {n e₁ e₂ : Space} (hn : ‖n‖ = 1) (d : ℝ)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (hn1 : inner ℝ n e₁ = 0) (hn2 : inner ℝ n e₂ = 0) :
    Set.range (planeIso n e₁ e₂ d he₁ he₂ h12) = (mkPlane n hn d).val := by
  ext x
  simp only [Set.mem_range, SetLike.mem_coe, mem_mkPlane_iff]
  constructor
  · rintro ⟨p, rfl⟩
    rw [planeIso_apply, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, hn, hn1, hn2]
    ring
  · intro hx
    -- Show {n, e₁, e₂} is an orthonormal basis of Space (finrank = 3), so x decomposes!
    let b : Fin 3 → Space := ![n, e₁, e₂]
    have horth : Orthonormal ℝ b := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [b, hn, he₁, he₂, hn1, hn2, h12, real_inner_comm]
    have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin]
    have hmem : x ∈ Submodule.span ℝ (Set.range b) := by rw [hspan]; trivial
    have hdecomp : x = inner ℝ n x • n + inner ℝ e₁ x • e₁ + inner ℝ e₂ x • e₂ := by
      -- Since {n, e₁, e₂} spans Space, write x = c0 n + c1 e₁ + c2 e₂ and take inner products
      let hbasis := Module.Basis.span horth.linearIndependent
      have hsum : x = ∑ i : Fin 3, (hbasis.repr ⟨x, hmem⟩ i) • b i := by
        have h1 := congrArg Subtype.val (hbasis.sum_repr ⟨x, hmem⟩)
        rw [AddSubmonoidClass.coe_finsetSum] at h1
        have h2 : ∀ i : Fin 3, ((hbasis.repr ⟨x, hmem⟩ i • hbasis i : Submodule.span ℝ (Set.range b)) : Space) =
            (hbasis.repr ⟨x, hmem⟩ i) • b i := fun i => by
          rw [SetLike.val_smul, show (hbasis i : Space) = b i from congrArg Subtype.val (Module.Basis.span_apply horth.linearIndependent i)]
        simp_rw [h2] at h1
        exact h1.symm
      rw [Fin.sum_univ_three] at hsum
      simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hsum
      set c0 := hbasis.repr ⟨x, hmem⟩ 0
      set c1 := hbasis.repr ⟨x, hmem⟩ 1
      set c2 := hbasis.repr ⟨x, hmem⟩ 2
      have h0 : inner ℝ n x = c0 := by
        rw [hsum, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, real_inner_self_eq_norm_sq, hn, hn1, hn2]; ring
      have h1 : inner ℝ e₁ x = c1 := by
        rw [hsum, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, real_inner_self_eq_norm_sq, he₁, real_inner_comm n e₁, hn1, h12]; ring
      have h2 : inner ℝ e₂ x = c2 := by
        rw [hsum, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, real_inner_self_eq_norm_sq, he₂, real_inner_comm n e₂, hn2,
          real_inner_comm e₁ e₂, h12]; ring
      rw [h0, h1, h2]; exact hsum
    refine ⟨vec2 (inner ℝ e₁ x) (inner ℝ e₂ x), ?_⟩
    rw [planeIso_apply, vec2_zero, vec2_one, ← hx]
    exact hdecomp.symm

/-- Bridge from `sectionPerimeter K (mkPlane n hn d)` (when `finrank = 2`) to `μH[1] (frontier T)`
    in `Plane2` via `planeIso`. -/
lemma sectionPerimeter_eq_frontier_of_planeIso {K : Set Space} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {n e₁ e₂ : Space} (hn : ‖n‖ = 1) (d : ℝ)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (hn1 : inner ℝ n e₁ = 0) (hn2 : inner ℝ n e₂ = 0)
    (hfin : Module.finrank ℝ (affineSpan ℝ (slice K (mkPlane n hn d))).direction = 2) :
    let φ := planeIso n e₁ e₂ d he₁ he₂ h12
    let T := φ ⁻¹' (slice K (mkPlane n hn d))
    IsCompact T ∧ Convex ℝ T ∧ (interior T).Nonempty ∧
      sectionPerimeter K (mkPlane n hn d) = μH[1] (frontier T) := by
  intro φ T
  have hrange : Set.range φ = (mkPlane n hn d).val :=
    planeIso_range hn d he₁ he₂ h12 hn1 hn2
  have himg : φ '' T = slice K (mkPlane n hn d) := by
    rw [Set.image_preimage_eq_inter_range, hrange]
    exact Set.inter_eq_left.mpr Set.inter_subset_right
  have hT_comp : IsCompact T := by
    have hcl : IsClosed (slice K (mkPlane n hn d)) :=
      hK_comp.isClosed.inter (mkPlane n hn d).val.closed_of_finiteDimensional
    have hSc : IsCompact (slice K (mkPlane n hn d)) :=
      hK_comp.of_isClosed_subset hcl Set.inter_subset_left
    have hpre := φ.isometry.isClosedEmbedding.isCompact_preimage hSc
    exact hpre
  have hT_conv : Convex ℝ T :=
    (hK_conv.inter (mkPlane n hn d).val.convex).affine_preimage φ.toAffineMap
  have hspan_top : affineSpan ℝ T = ⊤ := by
    have hmap : affineSpan ℝ (φ '' T) = (affineSpan ℝ T).map φ.toAffineMap :=
      (AffineSubspace.map_span φ.toAffineMap T).symm
    rw [himg] at hmap
    have hdir : (affineSpan ℝ (slice K (mkPlane n hn d))).direction =
        (affineSpan ℝ T).direction.map φ.linearIsometry.toLinearMap := by
      rw [hmap, AffineSubspace.map_direction]; rfl
    have hfinT : Module.finrank ℝ (affineSpan ℝ T).direction = 2 := by
      have heq := (Submodule.equivMapOfInjective φ.linearIsometry.toLinearMap
        φ.linearIsometry.injective (affineSpan ℝ T).direction).finrank_eq
      rw [heq, ← hdir]; exact hfin
    have hdir_top : (affineSpan ℝ T).direction = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfinT, finrank_euclideanSpace_fin])
    have hT_ne : T.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, (affineSpan_eq_bot ℝ (s := (∅ : Set Plane2))).mpr rfl, AffineSubspace.direction_bot, finrank_bot] at hfinT
      omega
    obtain ⟨p₀, hp₀⟩ := hT_ne
    refine eq_top_iff.mpr fun p _ => ?_
    have hv : p -ᵥ p₀ ∈ (affineSpan ℝ T).direction := by rw [hdir_top]; trivial
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ T hp₀)
  have hT_int : (interior T).Nonempty :=
    hT_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hspan_top
  have hfr_eq : intrinsicFrontier ℝ T = frontier T := by
    have hcoe_top : (affineSpan ℝ T : Set Plane2) = Set.univ := by rw [hspan_top]; rfl
    let hhomeo : Homeomorph (affineSpan ℝ T) Plane2 :=
      (Homeomorph.setCongr hcoe_top).trans (Homeomorph.Set.univ Plane2)
    have hcoe : ((↑) : affineSpan ℝ T → Plane2) = hhomeo :=
      funext fun x => rfl
    rw [intrinsicFrontier, hcoe, hhomeo.image_frontier,
      Set.image_preimage_eq _ hhomeo.surjective]
  have hperim : sectionPerimeter K (mkPlane n hn d) = μH[1] (frontier T) := by
    rw [sectionPerimeter_eq_of_finrank_two hfin, ← himg, φ.intrinsicFrontier_image T, hfr_eq,
      φ.isometry.hausdorffMeasure_image (Or.inl zero_le_one) (frontier T)]
  exact ⟨hT_comp, hT_conv, hT_int, hperim⟩

/-- For any centrally symmetric compact convex `K`, `sectionPerimeter K (mkPlane n hn d)`
    (when `finrank = 2`) is bounded above by the support integral of the origin-centered slice `T₀`. -/
lemma sectionPerimeter_le_zero_support_integral {K : Set Space} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    {n e₁ e₂ : Space} (hn : ‖n‖ = 1) (d : ℝ)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (hn1 : inner ℝ n e₁ = 0) (hn2 : inner ℝ n e₂ = 0)
    (hfin : Module.finrank ℝ (affineSpan ℝ (slice K (mkPlane n hn d))).direction = 2) :
    let T₀ := (planeIso n e₁ e₂ 0 he₁ he₂ h12) ⁻¹' (slice K (mkPlane n hn 0))
    sectionPerimeter K (mkPlane n hn d) ≤
      ENNReal.ofReal (∫ α in (0 : ℝ)..(2 * π), supportFn T₀ (unitVec2 α)) := by
  intro T₀
  set φd := planeIso n e₁ e₂ d he₁ he₂ h12
  set φ0 := planeIso n e₁ e₂ 0 he₁ he₂ h12
  set Td := φd ⁻¹' (slice K (mkPlane n hn d))
  obtain ⟨hTd_comp, hTd_conv, hTd_int, hperim⟩ :=
    sectionPerimeter_eq_frontier_of_planeIso hK_comp hK_conv hn d he₁ he₂ h12 hn1 hn2 hfin
  have hTd_ne : Td.Nonempty := hTd_int.mono interior_subset
  have hT0_comp : IsCompact T₀ := by
    have hcl : IsClosed (slice K (mkPlane n hn 0)) :=
      hK_comp.isClosed.inter (mkPlane n hn 0).val.closed_of_finiteDimensional
    exact φ0.isometry.isClosedEmbedding.isCompact_preimage
      (hK_comp.of_isClosed_subset hcl Set.inter_subset_left)
  have hT0_ne : T₀.Nonempty := by
    obtain ⟨p, hp⟩ := hTd_ne
    have hxK : φd p ∈ K := hp.1
    have h0K : (0 : Space) ∈ K := by
      have h1 := hK_conv hxK (hK_sym _ hxK) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h0eq : (1 / 2 : ℝ) • φd p + (1 / 2 : ℝ) • (-φd p) = 0 := by simp
      rwa [h0eq] at h1
    have hφ0 : φ0 0 = 0 := by simp [φ0, planeIso_apply]
    refine ⟨0, by rw [hφ0]; exact h0K, ?_⟩
    rw [SetLike.mem_coe, mem_mkPlane_iff, hφ0, inner_zero_right]
  have hpt : ∀ u : Plane2, supportFn Td u + supportFn Td (-u) ≤ 2 * supportFn T₀ u := by
    intro u
    obtain ⟨p₁, hp₁, hmax₁⟩ := hTd_comp.exists_isMaxOn hTd_ne
      (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
    obtain ⟨p₂, hp₂, hmax₂⟩ := hTd_comp.exists_isMaxOn hTd_ne
      (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
    have hs1 : supportFn Td u ≤ inner ℝ u p₁ := by
      rw [supportFn_le_iff hTd_comp hTd_ne]; exact fun p hp => hmax₁ hp
    have hs2 : supportFn Td (-u) ≤ inner ℝ (-u) p₂ := by
      rw [supportFn_le_iff hTd_comp hTd_ne]; exact fun p hp => hmax₂ hp
    -- Midpoint of φd p₁ and -(φd p₂) lies in K ∩ mkPlane n hn 0 and equals φ0 ((1/2) • (p₁ - p₂))!
    have hmidK : (1 / 2 : ℝ) • φd p₁ + (1 / 2 : ℝ) • (-φd p₂) ∈ K :=
      hK_conv hp₁.1 (hK_sym _ hp₂.1) (by norm_num) (by norm_num) (by norm_num)
    have hmid_eq : φ0 ((1 / 2 : ℝ) • (p₁ - p₂)) =
        (1 / 2 : ℝ) • φd p₁ + (1 / 2 : ℝ) • (-φd p₂) := by
      ext i
      simp only [φ0, φd, planeIso_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hmid_mem : (1 / 2 : ℝ) • (p₁ - p₂) ∈ T₀ := by
      refine ⟨by rw [hmid_eq]; exact hmidK, ?_⟩
      rw [SetLike.mem_coe, mem_mkPlane_iff, planeIso_apply, zero_smul, zero_add,
        inner_add_right, inner_smul_right, inner_smul_right, hn1, hn2]; ring
    have hle := supportFn_ge_inner hT0_comp hmid_mem u
    rw [inner_smul_right, inner_sub_right] at hle
    rw [inner_neg_left] at hs2
    linarith
  have hneg_eq : ∫ α in (0 : ℝ)..(2 * π), supportFn Td (-unitVec2 α) =
      ∫ α in (0 : ℝ)..(2 * π), supportFn Td (unitVec2 α) := by
    have hpt' : ∀ α : ℝ, -unitVec2 α = unitVec2 (α + π) := by
      intro α; ext i; fin_cases i
      · simp [unitVec2, Real.cos_add_pi]
      · simp [unitVec2, Real.sin_add_pi]
    simp_rw [hpt']
    rw [intervalIntegral.integral_comp_add_right (fun t => supportFn Td (unitVec2 t)) π]
    have hper : Function.Periodic (fun t : ℝ => supportFn Td (unitVec2 t)) (2 * π) := fun t => by
      have : unitVec2 (t + 2 * π) = unitVec2 t := by
        ext i; fin_cases i <;> simp [unitVec2, Real.cos_add_two_pi, Real.sin_add_two_pi]
      dsimp only; rw [this]
    have h := hper.intervalIntegral_add_eq π 0
    have h1 : (0 : ℝ) + π = π := by ring
    have h2 : 2 * π + π = π + 2 * π := by ring
    have h3 : (0 : ℝ) + 2 * π = 2 * π := by ring
    rw [h1, h2, h, h3]
  have hint_le : ∫ α in (0 : ℝ)..(2 * π), supportFn Td (unitVec2 α) ≤
      ∫ α in (0 : ℝ)..(2 * π), supportFn T₀ (unitVec2 α) := by
    have hc1 : Continuous (fun α : ℝ => supportFn Td (unitVec2 α)) :=
      (supportFn_continuous hTd_comp hTd_ne).comp continuous_unitVec2
    have hc2 : Continuous (fun α : ℝ => supportFn Td (-unitVec2 α)) :=
      (supportFn_continuous hTd_comp hTd_ne).comp continuous_unitVec2.neg
    have hc0 : Continuous (fun α : ℝ => supportFn T₀ (unitVec2 α)) :=
      (supportFn_continuous hT0_comp hT0_ne).comp continuous_unitVec2
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
      ((hc1.add hc2).intervalIntegrable (μ := volume) 0 (2 * π))
      ((continuous_const.mul hc0).intervalIntegrable (μ := volume) 0 (2 * π))
      (fun α _ => hpt (unitVec2 α))
    change ∫ α in (0 : ℝ)..(2 * π), (supportFn Td (unitVec2 α) + supportFn Td (-unitVec2 α)) ≤
        ∫ α in (0 : ℝ)..(2 * π), (2 * supportFn T₀ (unitVec2 α)) at hmono
    rw [intervalIntegral.integral_add (μ := volume) (hc1.intervalIntegrable (μ := volume) _ _)
        (hc2.intervalIntegrable (μ := volume) _ _),
      hneg_eq, intervalIntegral.integral_const_mul] at hmono
    linarith
  rw [hperim]
  exact le_trans (hausdorffMeasure_one_frontier_le_support_integral hTd_comp hTd_conv hTd_int)
    (ENNReal.ofReal_le_ofReal hint_le)

/-- Exact 1D Hausdorff measure of the frontier of a rhombus `{p | |p 0| / α + |p 1| / β ≤ 1}`. -/
lemma hausdorffMeasure_one_rhombus {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    μH[1] (frontier {p : Plane2 | |p 0| / α + |p 1| / β ≤ 1}) =
      ENNReal.ofReal (4 * √(α ^ 2 + β ^ 2)) := by
  set R : Set Plane2 := {p | |p 0| / α + |p 1| / β ≤ 1}
  set v0 : Plane2 := vec2 α 0
  set v1 : Plane2 := vec2 0 β
  set v2 : Plane2 := vec2 (-α) 0
  set v3 : Plane2 := vec2 0 (-β)
  have hfr_eq : frontier R = {p : Plane2 | |p 0| / α + |p 1| / β = 1} := by
    have hf : Continuous (fun p : Plane2 => |p 0| / α + |p 1| / β) := by
      have h0 : Continuous (fun p : Plane2 => p 0) := PiLp.continuous_apply 2 _ 0
      have h1 : Continuous (fun p : Plane2 => p 1) := PiLp.continuous_apply 2 _ 1
      exact (h0.abs.div_const α).add (h1.abs.div_const β)
    have hR_cl : IsClosed R := isClosed_le hf continuous_const
    have hsub_int : {p : Plane2 | |p 0| / α + |p 1| / β < 1} ⊆ interior R :=
      interior_maximal (fun p (hp : |p 0| / α + |p 1| / β < 1) => show |p 0| / α + |p 1| / β ≤ 1 from le_of_lt hp)
        (isOpen_lt hf continuous_const)
    ext p
    rw [frontier, hR_cl.closure_eq]
    constructor
    · rintro ⟨hpR, hpni⟩
      exact le_antisymm hpR (not_lt.mp fun hlt => hpni (hsub_int hlt))
    · intro hpeq
      refine ⟨le_of_eq hpeq, fun hpint => ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hpint
      have hball : Metric.ball p ε ⊆ R := hball.trans interior_subset
      have hp_ne : p ≠ 0 := by
        intro h0; subst h0; simp at hpeq
      have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
      set t := 1 + ε / (2 * ‖p‖)
      have ht1 : 1 < t := by linarith [div_pos hε (by positivity : 0 < 2 * ‖p‖)]
      have htp_mem : t • p ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm, show t • p - p = (t - 1) • p by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (by linarith)]
        have : (t - 1) * ‖p‖ = ε / 2 := by simp only [t]; field_simp [hnp.ne']; ring
        linarith
      have htpR : t • p ∈ R := hball htp_mem
      change |t * p 0| / α + |t * p 1| / β ≤ 1 at htpR
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < t)] at htpR
      have hrew : t * (|p 0| / α + |p 1| / β) = t * |p 0| / α + t * |p 1| / β := by ring
      have : t * (|p 0| / α + |p 1| / β) ≤ 1 := by linarith
      rw [hpeq, mul_one] at this
      linarith
  -- Express frontier R as union of 4 open segments plus 4 vertices
  set S0 := openSegment ℝ v0 v1
  set S1 := openSegment ℝ v1 v2
  set S2 := openSegment ℝ v2 v3
  set S3 := openSegment ℝ v3 v0
  set V : Set Plane2 := {v0, v1, v2, v3}
  have hmem_open : ∀ (a b : Plane2) (p : Plane2), p ∈ openSegment ℝ a b ↔
      ∃ t ∈ Ioo (0 : ℝ) 1, p = (1 - t) • a + t • b := by
    intro a b p
    simp only [openSegment, mem_setOf_eq]
    constructor
    · rintro ⟨x, y, hx, hy, hxy, rfl⟩
      exact ⟨y, ⟨hy, by linarith⟩, by rw [show x = 1 - y by linarith]⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
  have hS0_char : ∀ p : Plane2, p ∈ S0 ↔ 0 < p 0 ∧ 0 < p 1 ∧ p 0 / α + p 1 / β = 1 := by
    intro p; rw [hmem_open]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [v0, v1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
        mul_zero, add_zero, zero_add]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      field_simp [hα.ne', hβ.ne']; ring
    · rintro ⟨hp0, hp1, heq⟩
      refine ⟨p 1 / β, ⟨div_pos hp1 hβ, ?_⟩, ?_⟩
      · have : 0 < p 0 / α := div_pos hp0 hα; linarith
      · ext i; fin_cases i
        · change p 0 = ((1 - p 1 / β) • v0 + (p 1 / β) • v1) 0
          simp only [v0, v1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
            mul_zero, add_zero]
          have : p 0 / α = 1 - p 1 / β := by linarith
          rw [← this, div_mul_cancel₀ _ hα.ne']
        · change p 1 = ((1 - p 1 / β) • v0 + (p 1 / β) • v1) 1
          simp only [v0, v1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
            mul_zero, zero_add]
          exact (div_mul_cancel₀ _ hβ.ne').symm
  have hS1_char : ∀ p : Plane2, p ∈ S1 ↔ p 0 < 0 ∧ 0 < p 1 ∧ -p 0 / α + p 1 / β = 1 := by
    intro p; rw [hmem_open]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [v1, v2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
        mul_zero, add_zero, zero_add]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      field_simp [hα.ne', hβ.ne']; ring
    · rintro ⟨hp0, hp1, heq⟩
      refine ⟨-p 0 / α, ⟨div_pos (by linarith) hα, ?_⟩, ?_⟩
      · have : 0 < p 1 / β := div_pos hp1 hβ; linarith
      · ext i; fin_cases i
        · change p 0 = ((1 - -p 0 / α) • v1 + (-p 0 / α) • v2) 0
          simp only [v1, v2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
            mul_zero, zero_add]
          field_simp [hα.ne']
        · change p 1 = ((1 - -p 0 / α) • v1 + (-p 0 / α) • v2) 1
          simp only [v1, v2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
            mul_zero, add_zero]
          have : p 1 / β = 1 - -p 0 / α := by linarith
          rw [← this, div_mul_cancel₀ _ hβ.ne']
  have hS2_char : ∀ p : Plane2, p ∈ S2 ↔ p 0 < 0 ∧ p 1 < 0 ∧ -p 0 / α + -p 1 / β = 1 := by
    intro p; rw [hmem_open]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [v2, v3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
        mul_zero, add_zero, zero_add]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      field_simp [hα.ne', hβ.ne']; ring
    · rintro ⟨hp0, hp1, heq⟩
      refine ⟨-p 1 / β, ⟨div_pos (by linarith) hβ, ?_⟩, ?_⟩
      · have : 0 < -p 0 / α := div_pos (by linarith) hα; linarith
      · ext i; fin_cases i
        · change p 0 = ((1 - -p 1 / β) • v2 + (-p 1 / β) • v3) 0
          simp only [v2, v3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
            mul_zero, add_zero]
          have : -p 0 / α = 1 - -p 1 / β := by linarith
          have h1 : (1 - -p 1 / β) * -α = -((-p 0 / α) * α) := by rw [← this]; ring
          rw [h1, div_mul_cancel₀ _ hα.ne']; ring
        · change p 1 = ((1 - -p 1 / β) • v2 + (-p 1 / β) • v3) 1
          simp only [v2, v3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
            mul_zero, zero_add]
          field_simp [hβ.ne']
  have hS3_char : ∀ p : Plane2, p ∈ S3 ↔ 0 < p 0 ∧ p 1 < 0 ∧ p 0 / α + -p 1 / β = 1 := by
    intro p; rw [hmem_open]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [v3, v0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
        mul_zero, add_zero, zero_add]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      field_simp [hα.ne', hβ.ne']; ring
    · rintro ⟨hp0, hp1, heq⟩
      refine ⟨p 0 / α, ⟨div_pos hp0 hα, ?_⟩, ?_⟩
      · have : 0 < -p 1 / β := div_pos (by linarith) hβ; linarith
      · ext i; fin_cases i
        · change p 0 = ((1 - p 0 / α) • v3 + (p 0 / α) • v0) 0
          simp only [v3, v0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
            mul_zero, zero_add]
          exact (div_mul_cancel₀ _ hα.ne').symm
        · change p 1 = ((1 - p 0 / α) • v3 + (p 0 / α) • v0) 1
          simp only [v3, v0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
            mul_zero, add_zero]
          have : -p 1 / β = 1 - p 0 / α := by linarith
          have h1 : (1 - p 0 / α) * -β = -((-p 1 / β) * β) := by rw [← this]; ring
          rw [h1, div_mul_cancel₀ _ hβ.ne']; ring
  have hfr_union : frontier R = (S0 ∪ S1 ∪ S2 ∪ S3) ∪ V := by
    rw [hfr_eq]
    ext p
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_setOf_eq,
      hS0_char, hS1_char, hS2_char, hS3_char, V]
    constructor
    · intro hp
      rcases lt_trichotomy (p 0) 0 with h0n | h0z | h0p <;>
        rcases lt_trichotomy (p 1) 0 with h1n | h1z | h1p
      · left; left; right; exact ⟨h0n, h1n, by rwa [abs_of_neg h0n, abs_of_neg h1n] at hp⟩
      · right; right; right; left
        rw [h1z, abs_zero, zero_div, add_zero, abs_of_neg h0n, div_eq_one_iff_eq hα.ne'] at hp
        ext i; fin_cases i <;> simp [v2, h1z]; linarith
      · left; left; left; right; exact ⟨h0n, h1p, by rwa [abs_of_neg h0n, abs_of_pos h1p] at hp⟩
      · right; right; right; right
        rw [h0z, abs_zero, zero_div, zero_add, abs_of_neg h1n, div_eq_one_iff_eq hβ.ne'] at hp
        ext i; fin_cases i <;> simp [v3, h0z]; linarith
      · rw [h0z, h1z] at hp; norm_num at hp
      · right; right; left
        rw [h0z, abs_zero, zero_div, zero_add, abs_of_pos h1p, div_eq_one_iff_eq hβ.ne'] at hp
        ext i; fin_cases i <;> simp [v1, h0z, hp]
      · left; right; exact ⟨h0p, h1n, by rwa [abs_of_pos h0p, abs_of_neg h1n] at hp⟩
      · right; left
        rw [h1z, abs_zero, zero_div, add_zero, abs_of_pos h0p, div_eq_one_iff_eq hα.ne'] at hp
        ext i; fin_cases i <;> simp [v0, h1z, hp]
      · left; left; left; left; exact ⟨h0p, h1p, by rwa [abs_of_pos h0p, abs_of_pos h1p] at hp⟩
    · rintro ((((⟨h0, h1, h⟩ | ⟨h0, h1, h⟩) | ⟨h0, h1, h⟩) | ⟨h0, h1, h⟩) |
        (rfl | rfl | rfl | rfl))
      · rwa [abs_of_pos h0, abs_of_pos h1]
      · rwa [abs_of_neg h0, abs_of_pos h1]
      · rwa [abs_of_neg h0, abs_of_neg h1]
      · rwa [abs_of_pos h0, abs_of_neg h1]
      · simp [v0, abs_of_pos hα, div_self hα.ne']
      · simp [v1, abs_of_pos hβ, div_self hβ.ne']
      · simp [v2, abs_of_pos hα, div_self hα.ne']
      · simp [v3, abs_of_pos hβ, div_self hβ.ne']
  have : NullSingletonClass (μH[1] : Measure Plane2) :=
    Measure.nullSingletonClass_hausdorff Plane2 zero_lt_one
  have hopen_meas : ∀ (a b : Plane2), a ≠ b →
      MeasurableSet (openSegment ℝ a b) ∧ μH[1] (openSegment ℝ a b) = edist a b := by
    intro a b hab
    have hdiff : openSegment ℝ a b = segment ℝ a b \ ({a, b} : Set Plane2) := by
      ext x
      rw [mem_diff, mem_insert_iff, mem_singleton_iff, hmem_open]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨⟨1 - t, t, by linarith, by linarith, by ring, rfl⟩, ?_⟩
        rintro (ha | hb)
        · have : t • (b - a) = 0 := by
            have h1 : (1 - t) • a + t • b - a = 0 := by rw [ha, sub_self]
            rwa [sub_smul, one_smul, show a - t • a + t • b - a = t • (b - a) by
              rw [smul_sub]; abel] at h1
          rcases smul_eq_zero.mp this with rfl | hba
          · linarith
          · exact hab (sub_eq_zero.mp hba).symm
        · have : (1 - t) • (a - b) = 0 := by
            have h1 : (1 - t) • a + t • b - b = 0 := by rw [hb, sub_self]
            rwa [show (1 - t) • a + t • b - b = (1 - t) • (a - b) by
              ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring] at h1
          rcases smul_eq_zero.mp this with ht | hba
          · linarith
          · exact hab (sub_eq_zero.mp hba)
      · rintro ⟨⟨x1, y1, hx1, hy1, hxy1, rfl⟩, hne⟩
        push Not at hne
        have hy_pos : 0 < y1 := lt_of_le_of_ne hy1 (fun hy0 => hne.1 (by
          rw [← hy0, zero_smul, add_zero, show x1 = 1 by linarith, one_smul]))
        have hy_lt : y1 < 1 := lt_of_le_of_ne (by linarith) (fun hy1' => hne.2 (by
          rw [hy1', one_smul, show x1 = 0 by linarith, zero_smul, zero_add]))
        exact ⟨y1, ⟨hy_pos, hy_lt⟩, by rw [show x1 = 1 - y1 by linarith]⟩
    have hcl_seg : MeasurableSet (segment ℝ a b) := by
      rw [segment_eq_image']
      exact (isCompact_Icc.image (by fun_prop)).isClosed.measurableSet
    have hcl_pair : MeasurableSet ({a, b} : Set Plane2) :=
      (isClosed_singleton.union isClosed_singleton).measurableSet
    have hnull : μH[1] ({a, b} : Set Plane2) = 0 := by
      have h1 : ({a, b} : Set Plane2) = {a} ∪ {b} := rfl
      rw [h1]
      exact measure_union_null (measure_singleton a) (measure_singleton b)
    refine ⟨by rw [hdiff]; exact hcl_seg.diff hcl_pair, ?_⟩
    rw [hdiff, measure_diff_null hnull, MeasureTheory.hausdorffMeasure_segment]
  have hV_null : μH[1] V = 0 := by
    have h1 : V = {v0} ∪ ({v1} ∪ ({v2} ∪ {v3})) := rfl
    rw [h1]
    exact measure_union_null (measure_singleton _)
      (measure_union_null (measure_singleton _)
        (measure_union_null (measure_singleton _) (measure_singleton _)))
  have hne01 : v0 ≠ v1 := fun h => by have := congrArg (fun p : Plane2 => p 0) h; simp [v0, v1] at this; linarith
  have hne12 : v1 ≠ v2 := fun h => by have := congrArg (fun p : Plane2 => p 1) h; simp [v1, v2] at this; linarith
  have hne23 : v2 ≠ v3 := fun h => by have := congrArg (fun p : Plane2 => p 0) h; simp [v2, v3] at this; linarith
  have hne30 : v3 ≠ v0 := fun h => by have := congrArg (fun p : Plane2 => p 0) h; simp [v3, v0] at this; linarith
  have h01_disj : Disjoint S0 S1 := Set.disjoint_left.mpr fun p h0 h1 => by
    have := (hS0_char p).mp h0; have := (hS1_char p).mp h1; linarith
  have h012_disj : Disjoint (S0 ∪ S1) S2 := Set.disjoint_left.mpr fun p h01 h2 => by
    have := (hS2_char p).mp h2
    rcases h01 with h0 | h1
    · have := (hS0_char p).mp h0; linarith
    · have := (hS1_char p).mp h1; linarith
  have h0123_disj : Disjoint (S0 ∪ S1 ∪ S2) S3 := Set.disjoint_left.mpr fun p h012 h3 => by
    have := (hS3_char p).mp h3
    rcases h012 with (h0 | h1) | h2
    · have := (hS0_char p).mp h0; linarith
    · have := (hS1_char p).mp h1; linarith
    · have := (hS2_char p).mp h2; linarith
  have hm0 := hopen_meas v0 v1 hne01
  have hm1 := hopen_meas v1 v2 hne12
  have hm2 := hopen_meas v2 v3 hne23
  have hm3 := hopen_meas v3 v0 hne30
  have hedist_eq : ∀ (a b : Plane2), edist a b = ENNReal.ofReal ‖a - b‖ := fun a b => by
    rw [edist_dist, dist_eq_norm]
  have hn01 : ‖v0 - v1‖ = √(α ^ 2 + β ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v0, v1, Real.norm_eq_abs, sq_abs]
  have hn12 : ‖v1 - v2‖ = √(α ^ 2 + β ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v1, v2, Real.norm_eq_abs, sq_abs, add_comm]
  have hn23 : ‖v2 - v3‖ = √(α ^ 2 + β ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v2, v3, Real.norm_eq_abs, sq_abs]
  have hn30 : ‖v3 - v0‖ = √(α ^ 2 + β ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v3, v0, Real.norm_eq_abs, sq_abs, add_comm]
  have hdropV : μH[1] ((S0 ∪ S1 ∪ S2 ∪ S3) ∪ V) = μH[1] (S0 ∪ S1 ∪ S2 ∪ S3) :=
    le_antisymm ((measure_union_le _ _).trans (by rw [hV_null, add_zero]))
      (measure_mono subset_union_left)
  rw [hfr_union, hdropV,
    measure_union h0123_disj hm3.1,
    measure_union h012_disj hm2.1,
    measure_union h01_disj hm1.1,
    hm0.2, hm1.2, hm2.2, hm3.2,
    hedist_eq, hedist_eq, hedist_eq, hedist_eq, hn01, hn12, hn23, hn30,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _)]
  congr 1; ring

-- ============================================================================
-- SECTION 5B-2: PERIMETER UNIQUENESS FOR `KCone θ`
-- ============================================================================

/-- Every point of `KCone θ` has Euclidean norm at most `HParam`. -/
lemma KCone_norm_le_H (θ : ℝ) {x : Space} (hx : x ∈ KCone θ) : ‖x‖ ≤ HParam := by
  rcases hx with ⟨u, hu, rfl⟩
  have h1 : coneMap θ u = vec3 (aParam * u 0) (u 1) 0 +
      u 2 • vec3 0 (HParam * Real.cos θ) (-HParam * Real.sin θ) := by
    ext i; fin_cases i <;>
      simp [coneMap, vec3_zero, vec3_one, vec3_two] <;> ring
  rw [h1]
  have hna : ‖vec3 (aParam * u 0) (u 1) 0‖ ≤ HParam * √(u 0 ^ 2 + u 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs, abs_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have haH2 : aParam ^ 2 ≤ HParam ^ 2 := by unfold aParam HParam; norm_num
    have h1H2 : 1 ≤ HParam ^ 2 := by unfold HParam; norm_num
    have hH0 : 0 ≤ HParam := HParam_pos.le
    rw [← Real.sqrt_sq hH0, ← Real.sqrt_mul (sq_nonneg HParam)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hnb : ‖u 2 • vec3 0 (HParam * Real.cos θ) (-HParam * Real.sin θ)‖ = |u 2| * HParam := by
    rw [norm_smul, Real.norm_eq_abs]
    congr 1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs, abs_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hsq : (HParam * Real.cos θ) ^ 2 + (-HParam * Real.sin θ) ^ 2 = HParam ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ
      nlinarith
    rw [hsq, Real.sqrt_sq HParam_pos.le]
  calc ‖vec3 (aParam * u 0) (u 1) 0 +
          u 2 • vec3 0 (HParam * Real.cos θ) (-HParam * Real.sin θ)‖
      ≤ ‖vec3 (aParam * u 0) (u 1) 0‖ +
          ‖u 2 • vec3 0 (HParam * Real.cos θ) (-HParam * Real.sin θ)‖ := norm_add_le _ _
    _ ≤ HParam * √(u 0 ^ 2 + u 1 ^ 2) + |u 2| * HParam := by linarith
    _ = HParam * (√(u 0 ^ 2 + u 1 ^ 2) + |u 2|) := by ring
    _ ≤ HParam * 1 := mul_le_mul_of_nonneg_left hu HParam_pos.le
    _ = HParam := mul_one _

/-- Degenerate branch bound: `2 * Metric.ediam (slice (KCone θ) H) < 4 * √(aParam^2 + HParam^2)`. -/
lemma ediam_slice_KCone_lt (θ : ℝ) (H : Plane) :
    2 * Metric.ediam (slice (KCone θ) H) < ENNReal.ofReal (4 * √(aParam ^ 2 + HParam ^ 2)) := by
  have hdiam : Metric.ediam (slice (KCone θ) H) ≤ ENNReal.ofReal (2 * HParam) := by
    rw [Metric.ediam_le_iff]
    intro x hx y hy
    rw [edist_dist, dist_eq_norm]
    apply ENNReal.ofReal_le_ofReal
    have hxH := KCone_norm_le_H θ hx.1
    have hyH := KCone_norm_le_H θ hy.1
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 * HParam := by linarith
  have hmul : 2 * Metric.ediam (slice (KCone θ) H) ≤ ENNReal.ofReal (4 * HParam) := by
    calc 2 * Metric.ediam (slice (KCone θ) H)
        ≤ 2 * ENNReal.ofReal (2 * HParam) := mul_le_mul_right hdiam 2
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (2 * HParam) := by norm_num
      _ = ENNReal.ofReal (2 * (2 * HParam)) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ = ENNReal.ofReal (4 * HParam) := by congr 1; ring
  have hlt : 4 * HParam < 4 * √(aParam ^ 2 + HParam ^ 2) := by
    have hH : HParam < √(aParam ^ 2 + HParam ^ 2) :=
      calc HParam = √(HParam ^ 2) := (Real.sqrt_sq HParam_pos.le).symm
        _ < √(aParam ^ 2 + HParam ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_left (HParam ^ 2) (pow_pos aParam_pos 2))
    linarith
  have hpos : 0 < 4 * √(aParam ^ 2 + HParam ^ 2) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith [pow_pos aParam_pos 2, sq_nonneg HParam]))
  exact lt_of_le_of_lt hmul ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt)

/-- Exact perimeter of `KCone θ ∩ planeQ θ` is `4 * √(aParam^2 + HParam^2)`. -/
lemma sectionPerimeter_KCone_planeQ {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    sectionPerimeter (KCone θ) (planeQ θ) = ENNReal.ofReal (4 * √(aParam ^ 2 + HParam ^ 2)) := by
  let e₁ : Space := vec3 1 0 0
  let e₂ : Space := vec3 0 (Real.cos θ) (-Real.sin θ)
  have he₁ : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [e₂, vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs, abs_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, neg_sq,
      Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have h12 : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, inner_space_eq]
  have hn1 : inner ℝ (normalQ θ) e₁ = 0 := by simp [normalQ, e₁, inner_space_eq]
  have hn2 : inner ℝ (normalQ θ) e₂ = 0 := by
    simp [normalQ, e₂, inner_space_eq]; ring
  let φ := planeIso (normalQ θ) e₁ e₂ 0 he₁ he₂ h12
  have hT_eq : φ ⁻¹' (slice (KCone θ) (planeQ θ)) =
      {p : Plane2 | |p 0| / aParam + |p 1| / HParam ≤ 1} := by
    ext p
    simp only [Set.mem_preimage, slice, mem_inter_iff, SetLike.mem_coe, planeQ, mem_mkPlane_iff,
      Set.mem_ofPred_eq]
    have hφp : φ p = vec3 (p 0) (p 1 * Real.cos θ) (-p 1 * Real.sin θ) := by
      ext i; fin_cases i <;> simp [φ, planeIso_apply, e₁, e₂]
    have hmemP : inner ℝ (normalQ θ) (φ p) = 0 := by
      rw [hφp, inner_space_eq, normalQ, vec3_zero, vec3_one, vec3_two,
        vec3_zero, vec3_one, vec3_two]; ring
    change φ p ∈ KCone θ ∧ inner ℝ (normalQ θ) (φ p) = 0 ↔ |p 0| / aParam + |p 1| / HParam ≤ 1
    rw [and_iff_left hmemP]
    constructor
    · rintro ⟨u, hu, hcu⟩
      rw [hφp] at hcu
      have h0 : aParam * u 0 = p 0 := by simpa [coneMap] using congrArg (fun v : Space => v 0) hcu
      have h1 : u 1 + HParam * Real.cos θ * u 2 = p 1 * Real.cos θ := by
        simpa [coneMap] using congrArg (fun v : Space => v 1) hcu
      have h2 : -HParam * Real.sin θ * u 2 = -p 1 * Real.sin θ := by
        simpa [coneMap] using congrArg (fun v : Space => v 2) hcu
      have hu2 : u 2 = p 1 / HParam := by
        have h2' : HParam * u 2 = p 1 := by
          apply mul_right_cancel₀ hsin
          linarith
        rw [← h2', mul_div_cancel_left₀ _ HParam_pos.ne']
      have hu1 : u 1 = 0 := by
        rw [hu2] at h1
        have : HParam * Real.cos θ * (p 1 / HParam) = p 1 * Real.cos θ := by
          field_simp [HParam_pos.ne']
        linarith
      have hu0 : u 0 = p 0 / aParam := by
        rw [← h0, mul_div_cancel_left₀ _ aParam_pos.ne']
      have hu' : √((p 0 / aParam) ^ 2 + 0 ^ 2) + |p 1 / HParam| ≤ 1 := by
        simpa [C0, hu0, hu1, hu2] using hu
      rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs, abs_div, abs_div,
        abs_of_pos aParam_pos, abs_of_pos HParam_pos] at hu'
      exact hu'
    · intro hp
      refine ⟨vec3 (p 0 / aParam) 0 (p 1 / HParam), ?_, ?_⟩
      · change √((p 0 / aParam) ^ 2 + 0 ^ 2) + |p 1 / HParam| ≤ 1
        rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs, abs_div, abs_div,
          abs_of_pos aParam_pos, abs_of_pos HParam_pos]
        exact hp
      · rw [hφp]; ext i; fin_cases i
        · simp [coneMap_apply, mul_div_cancel₀ _ aParam_pos.ne']
        · simp [coneMap_apply]; field_simp [HParam_pos.ne']
        · simp [coneMap_apply]; field_simp [HParam_pos.ne']
  -- Show finrank = 2 via T = {p | |p 0|/a + |p 1|/H ≤ 1}
  set T := φ ⁻¹' (slice (KCone θ) (planeQ θ))
  have hspan_top : affineSpan ℝ T = ⊤ := by
    rw [hT_eq]
    have h0 : (0 : Plane2) ∈ {p : Plane2 | |p 0| / aParam + |p 1| / HParam ≤ 1} := by simp
    have h1 : vec2 aParam 0 ∈ {p : Plane2 | |p 0| / aParam + |p 1| / HParam ≤ 1} := by
      simp [abs_of_pos aParam_pos, div_self aParam_pos.ne']
    have h2 : vec2 0 HParam ∈ {p : Plane2 | |p 0| / aParam + |p 1| / HParam ≤ 1} := by
      simp [abs_of_pos HParam_pos, div_self HParam_pos.ne']
    have hdir : (affineSpan ℝ {p : Plane2 | |p 0| / aParam + |p 1| / HParam ≤ 1}).direction = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv1 : vec2 aParam 0 ∈ (affineSpan ℝ {p : Plane2 | |p 0| / aParam + |p 1| / HParam ≤ 1}).direction := by
        simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ h1) (subset_affineSpan ℝ _ h0)
      have hv2 : vec2 0 HParam ∈ (affineSpan ℝ {p : Plane2 | |p 0| / aParam + |p 1| / HParam ≤ 1}).direction := by
        simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ h2) (subset_affineSpan ℝ _ h0)
      have hv_eq : v = (v 0 / aParam) • vec2 aParam 0 + (v 1 / HParam) • vec2 0 HParam := by
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ aParam_pos.ne']
        · simp [div_mul_cancel₀ _ HParam_pos.ne']
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)
    refine eq_top_iff.mpr fun p _ => ?_
    have hv : p -ᵥ (0 : Plane2) ∈ (affineSpan ℝ {p : Plane2 | |p 0| / aParam + |p 1| / HParam ≤ 1}).direction := by
      rw [hdir]; trivial
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ _ h0)
  have hfin : Module.finrank ℝ (affineSpan ℝ (slice (KCone θ) (planeQ θ))).direction = 2 := by
    have hrange : Set.range φ = (planeQ θ).val :=
      planeIso_range (norm_normalQ θ) 0 he₁ he₂ h12 hn1 hn2
    have himg : φ '' T = slice (KCone θ) (planeQ θ) := by
      rw [Set.image_preimage_eq_inter_range, hrange]
      exact Set.inter_eq_left.mpr Set.inter_subset_right
    have himg' : φ.toAffineMap '' T = slice (KCone θ) (planeQ θ) := himg
    rw [← himg', ← AffineSubspace.map_span φ.toAffineMap T, AffineSubspace.map_direction]
    change Module.finrank ℝ ((affineSpan ℝ T).direction.map φ.linearIsometry.toLinearMap) = 2
    have heq := (Submodule.equivMapOfInjective φ.linearIsometry.toLinearMap
      φ.linearIsometry.injective (affineSpan ℝ T).direction).finrank_eq
    rw [← heq, hspan_top, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨_, _, _, hperim⟩ :=
    sectionPerimeter_eq_frontier_of_planeIso (KCone_compact θ) (KCone_convex θ)
      (norm_normalQ θ) 0 he₁ he₂ h12 hn1 hn2 hfin
  change sectionPerimeter (KCone θ) (planeQ θ) = μH[1] (frontier T) at hperim
  rw [hperim, hT_eq, hausdorffMeasure_one_rhombus aParam_pos HParam_pos]

/-- Orthonormal frame `(e₁, e₂)` orthogonal to a unit vector `n` with `0 < n 0 ^ 2 + n 1 ^ 2`. -/
lemma orthoFrame_props {n : Space} (hn : ‖n‖ = 1) (hr_sq : 0 < n 0 ^ 2 + n 1 ^ 2) :
    let r := √(n 0 ^ 2 + n 1 ^ 2)
    let e₁ : Space := vec3 (-n 1 / r) (n 0 / r) 0
    let e₂ : Space := vec3 (n 0 * n 2 / r) (n 1 * n 2 / r) (-r)
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧ inner ℝ n e₁ = 0 ∧ inner ℝ n e₂ = 0 := by
  intro r e₁ e₂
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq
  have hr2 : r ^ 2 = n 0 ^ 2 + n 1 ^ 2 := Real.sq_sqrt hr_sq.le
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h := norm_sq_space n; rw [hn, one_pow] at h; exact h.symm
  have he₁ : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [e₁, vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs, abs_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hsum : (-n 1 / r) ^ 2 + (n 0 / r) ^ 2 = 1 := by
      field_simp [hr_pos.ne']; linarith
    rw [hsum, Real.sqrt_one]
  have he₂ : ‖e₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [e₂, vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs]
    have hsum : (n 0 * n 2 / r) ^ 2 + (n 1 * n 2 / r) ^ 2 + (-r) ^ 2 = 1 := by
      field_simp [hr_pos.ne']
      have hr4 : r ^ 4 = (n 0 ^ 2 + n 1 ^ 2) ^ 2 := by nlinarith
      nlinarith
    rw [hsum, Real.sqrt_one]
  have h12 : inner ℝ e₁ e₂ = 0 := by
    simp only [e₁, e₂, inner_space_eq, vec3_zero, vec3_one, vec3_two]; ring
  have hn1 : inner ℝ n e₁ = 0 := by
    simp only [e₁, inner_space_eq, vec3_zero, vec3_one, vec3_two]; ring
  have hn2 : inner ℝ n e₂ = 0 := by
    simp only [e₂, inner_space_eq, vec3_zero, vec3_one, vec3_two]
    field_simp [hr_pos.ne']; linear_combination -n 2 * hr2
  exact ⟨he₁, he₂, h12, hn1, hn2⟩

/-- Pullback of a vector orthogonal to `n` along `planeIso n e₁ e₂ 0`. -/
lemma planeIso_zero_pull {n e₁ e₂ : Space} (hn : ‖n‖ = 1)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (hn1 : inner ℝ n e₁ = 0) (hn2 : inner ℝ n e₂ = 0)
    {v : Space} (hv : inner ℝ n v = 0) :
    planeIso n e₁ e₂ 0 he₁ he₂ h12 (vec2 (inner ℝ e₁ v) (inner ℝ e₂ v)) = v := by
  have hmem : v ∈ Set.range (planeIso n e₁ e₂ 0 he₁ he₂ h12) := by
    rw [planeIso_range hn 0 he₁ he₂ h12 hn1 hn2, SetLike.mem_coe, mem_mkPlane_iff]
    exact hv
  rcases hmem with ⟨p, hp⟩
  have hp0 : inner ℝ e₁ v = p 0 := by
    rw [← hp, planeIso_apply, zero_smul, zero_add, inner_add_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, he₁, h12]; ring
  have hp1 : inner ℝ e₂ v = p 1 := by
    rw [← hp, planeIso_apply, zero_smul, zero_add, inner_add_right, inner_smul_right,
      inner_smul_right, real_inner_comm e₁ e₂, h12, real_inner_self_eq_norm_sq, he₂]; ring
  rw [hp0, hp1]
  have hpeq : vec2 (p 0) (p 1) = p := by ext i; fin_cases i <;> simp
  rw [hpeq, hp]

/-- Support integral of the ellipse `{(x, y) | (x / aParam)^2 + y^2 ≤ 1}` is at most `2π * aParam`. -/
lemma ellipse_support_integral_le :
    ∫ α in (0 : ℝ)..(2 * π),
      supportFn {p : Plane2 | (p 0 / aParam) ^ 2 + (p 1) ^ 2 ≤ 1} (unitVec2 α) ≤
      2 * π * aParam := by
  set E : Set Plane2 := {p : Plane2 | (p 0 / aParam) ^ 2 + (p 1) ^ 2 ≤ 1}
  have hE_comp : IsCompact E := by
    have hcl : IsClosed E := isClosed_le (by
      have h0 : Continuous (fun p : Plane2 => p 0) := PiLp.continuous_apply 2 _ 0
      have h1 : Continuous (fun p : Plane2 => p 1) := PiLp.continuous_apply 2 _ 1
      exact ((h0.div_const aParam).pow 2).add (h1.pow 2)) continuous_const
    have hbd : Bornology.IsBounded E := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨aParam, fun p hp => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_iff.mpr ⟨aParam_pos.le, ?_⟩
      change (p 0 / aParam) ^ 2 + p 1 ^ 2 ≤ 1 at hp
      have ha2 : 1 ≤ aParam ^ 2 := by unfold aParam; norm_num
      have hp0 : p 0 ^ 2 = aParam ^ 2 * (p 0 / aParam) ^ 2 := by field_simp [aParam_pos.ne']
      nlinarith [sq_nonneg (p 1)]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hE_ne : E.Nonempty := ⟨0, by simp [E]⟩
  let γ : Fin 4 → ℝ → Plane2 := ![
    fun t => vec2 (aParam * Real.cos (π / 2 * t)) (Real.sin (π / 2 * t)),
    fun t => vec2 (-aParam * Real.sin (π / 2 * t)) (Real.cos (π / 2 * t)),
    fun t => vec2 (-aParam * Real.cos (π / 2 * t)) (-Real.sin (π / 2 * t)),
    fun t => vec2 (aParam * Real.sin (π / 2 * t)) (-Real.cos (π / 2 * t))]
  let γ' : Fin 4 → ℝ → Plane2 := ![
    fun t => vec2 (-aParam * (π / 2) * Real.sin (π / 2 * t)) ((π / 2) * Real.cos (π / 2 * t)),
    fun t => vec2 (-aParam * (π / 2) * Real.cos (π / 2 * t)) (-(π / 2) * Real.sin (π / 2 * t)),
    fun t => vec2 (aParam * (π / 2) * Real.sin (π / 2 * t)) (-(π / 2) * Real.cos (π / 2 * t)),
    fun t => vec2 (aParam * (π / 2) * Real.cos (π / 2 * t)) ((π / 2) * Real.sin (π / 2 * t))]
  have hvec2_deriv : ∀ (f g : ℝ → ℝ) (f' g' t : ℝ),
      HasDerivAt f f' t → HasDerivAt g g' t →
      HasDerivAt (fun s => vec2 (f s) (g s)) (vec2 f' g') t := by
    intro f g f' g' t hf hg
    have hlin : (fun s => vec2 (f s) (g s)) = fun s => f s • vec2 1 0 + g s • vec2 0 1 := by
      ext s i; fin_cases i <;> simp
    have hval : vec2 f' g' = f' • vec2 1 0 + g' • vec2 0 1 := by
      ext i; fin_cases i <;> simp
    rw [hlin, hval]
    exact (hf.smul_const (vec2 1 0)).add (hg.smul_const (vec2 0 1))
  have hderiv : ∀ j : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (γ j) (γ' j t) t := by
    intro j t _
    have hlin : HasDerivAt (fun s : ℝ => π / 2 * s) (π / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (π / 2)
    have hcos : HasDerivAt (fun s : ℝ => Real.cos (π / 2 * s)) (-Real.sin (π / 2 * t) * (π / 2)) t :=
      (Real.hasDerivAt_cos (π / 2 * t)).comp t hlin
    have hsin' : HasDerivAt (fun s : ℝ => Real.sin (π / 2 * s)) (Real.cos (π / 2 * t) * (π / 2)) t :=
      (Real.hasDerivAt_sin (π / 2 * t)).comp t hlin
    fin_cases j
    · refine hvec2_deriv _ _ _ _ t ?_ ?_
      · exact (hcos.const_mul aParam).congr_deriv (by ring)
      · exact hsin'.congr_deriv (by ring)
    · refine hvec2_deriv _ _ _ _ t ?_ ?_
      · exact (hsin'.const_mul (-aParam)).congr_deriv (by ring)
      · exact hcos.congr_deriv (by ring)
    · refine hvec2_deriv _ _ _ _ t ?_ ?_
      · exact (hcos.const_mul (-aParam)).congr_deriv (by ring)
      · exact hsin'.neg.congr_deriv (by ring)
    · refine hvec2_deriv _ _ _ _ t ?_ ?_
      · exact (hsin'.const_mul aParam).congr_deriv (by ring)
      · exact hcos.neg.congr_deriv (by ring)
  have hcont' : ∀ j : Fin 4, ContinuousOn (γ' j) (Icc 0 1) := by
    have hvec2_cont : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g →
        Continuous (fun s => vec2 (f s) (g s)) := by
      intro f g hf hg
      have hlin : (fun s => vec2 (f s) (g s)) = fun s => f s • vec2 1 0 + g s • vec2 0 1 := by
        ext s i; fin_cases i <;> simp
      rw [hlin]
      exact (hf.smul continuous_const).add (hg.smul continuous_const)
    intro j; fin_cases j <;> exact (hvec2_cont _ _ (by fun_prop) (by fun_prop)).continuousOn
  have hloop0 : γ 0 1 = γ 1 0 := by ext i; fin_cases i <;> simp [γ]
  have hloop1 : γ 1 1 = γ 2 0 := by ext i; fin_cases i <;> simp [γ]
  have hloop2 : γ 2 1 = γ 3 0 := by ext i; fin_cases i <;> simp [γ]
  have hloop3 : γ 3 1 = γ 0 0 := by ext i; fin_cases i <;> simp [γ]
  have hdom : ∀ x ∈ E, ∀ u : Plane2, ‖u‖ = 1 →
      ∃ (j : Fin 4) (t : ℝ), t ∈ Icc 0 1 ∧ inner ℝ u x ≤ inner ℝ u (γ j t) := by
    intro x hx u hu
    change (x 0 / aParam) ^ 2 + (x 1) ^ 2 ≤ 1 at hx
    set M := √((aParam * u 0) ^ 2 + (u 1) ^ 2)
    have hM_pos : 0 < M := by
      apply Real.sqrt_pos.mpr
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have h1 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hu] at h1; linarith
      have ha2 : 1 ≤ aParam ^ 2 := by unfold aParam; norm_num
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), hu_sq]
    set c := aParam * u 0 / M
    set s := u 1 / M
    have hcs_eq : c ^ 2 + s ^ 2 = 1 := by
      have hM2 : M ^ 2 = (aParam * u 0) ^ 2 + (u 1) ^ 2 := Real.sq_sqrt (by positivity)
      simp only [c, s]; field_simp [hM_pos.ne']; linarith
    have hux_le : inner ℝ u x ≤ M := by
      rw [inner_plane2_eq]
      have hrew : u 0 * x 0 + u 1 * x 1 = (aParam * u 0) * (x 0 / aParam) + u 1 * x 1 := by
        field_simp [aParam_pos.ne']
      rw [hrew]
      have hsq : ((aParam * u 0) * (x 0 / aParam) + u 1 * x 1) ^ 2 ≤ M ^ 2 := by
        have hM2 : M ^ 2 = (aParam * u 0) ^ 2 + (u 1) ^ 2 := Real.sq_sqrt (by positivity)
        have hcs : ((aParam * u 0) * (x 0 / aParam) + u 1 * x 1) ^ 2 ≤
            ((aParam * u 0) ^ 2 + u 1 ^ 2) * ((x 0 / aParam) ^ 2 + x 1 ^ 2) := by
          nlinarith [sq_nonneg ((aParam * u 0) * x 1 - u 1 * (x 0 / aParam))]
        have hpos_m : 0 ≤ (aParam * u 0) ^ 2 + u 1 ^ 2 := by positivity
        nlinarith [hM2, hcs, hx, hpos_m]
      nlinarith [hM_pos, sq_nonneg ((aParam * u 0) * (x 0 / aParam) + u 1 * x 1)]
    have hinner_pt : inner ℝ u (vec2 (aParam * c) s) = M := by
      rw [inner_plane2_eq, vec2_zero, vec2_one]
      have hM2 : M ^ 2 = (aParam * u 0) ^ 2 + (u 1) ^ 2 := Real.sq_sqrt (by positivity)
      simp only [c, s]; field_simp [hM_pos.ne']; linarith
    have hc_le : |c| ≤ 1 := by
      have : |c| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg s]
      nlinarith [abs_nonneg c]
    set t := (2 / π) * Real.arccos |c|
    have ht_in : t ∈ Icc (0 : ℝ) 1 := by
      have h0 : 0 ≤ Real.arccos |c| := Real.arccos_nonneg _
      have h1 : Real.arccos |c| ≤ π / 2 := Real.arccos_le_pi_div_two.mpr (abs_nonneg c)
      refine ⟨by positivity, ?_⟩
      simp only [t]
      have : (2 / π) * (π / 2) = 1 := by field_simp [Real.pi_pos.ne']
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos]
    have hcos_t : Real.cos (π / 2 * t) = |c| := by
      have harg : π / 2 * t = Real.arccos |c| := by simp only [t]; field_simp [Real.pi_pos.ne']
      rw [harg, Real.cos_arccos (by linarith [abs_nonneg c]) hc_le]
    have hsin_t : Real.sin (π / 2 * t) = |s| := by
      have harg : π / 2 * t = Real.arccos |c| := by simp only [t]; field_simp [Real.pi_pos.ne']
      rw [harg, Real.sin_arccos, sq_abs, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have h1t_in : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht_in.2], by linarith [ht_in.1]⟩
    have hcos_1t : Real.cos (π / 2 * (1 - t)) = |s| := by
      rw [show π / 2 * (1 - t) = π / 2 - π / 2 * t by ring, Real.cos_pi_div_two_sub, hsin_t]
    have hsin_1t : Real.sin (π / 2 * (1 - t)) = |c| := by
      rw [show π / 2 * (1 - t) = π / 2 - π / 2 * t by ring, Real.sin_pi_div_two_sub, hcos_t]
    by_cases hc0 : 0 ≤ c <;> by_cases hs0 : 0 ≤ s
    · refine ⟨0, t, ht_in, ?_⟩
      have hq : γ 0 t = vec2 (aParam * c) s := by
        ext i; fin_cases i <;> simp [γ, hcos_t, hsin_t, abs_of_nonneg hc0, abs_of_nonneg hs0]
      rw [hq, hinner_pt]; exact hux_le
    · push Not at hs0
      refine ⟨3, 1 - t, h1t_in, ?_⟩
      have hq : γ 3 (1 - t) = vec2 (aParam * c) s := by
        ext i; fin_cases i <;> simp [γ, hsin_1t, hcos_1t, abs_of_nonneg hc0, abs_of_neg hs0]
      rw [hq, hinner_pt]; exact hux_le
    · push Not at hc0
      refine ⟨1, 1 - t, h1t_in, ?_⟩
      have hq : γ 1 (1 - t) = vec2 (aParam * c) s := by
        ext i; fin_cases i <;> simp [γ, hsin_1t, hcos_1t, abs_of_neg hc0, abs_of_nonneg hs0]
      rw [hq, hinner_pt]; exact hux_le
    · push Not at hc0 hs0
      refine ⟨2, t, ht_in, ?_⟩
      have hq : γ 2 t = vec2 (aParam * c) s := by
        ext i; fin_cases i <;> simp [γ, hcos_t, hsin_t, abs_of_neg hc0, abs_of_neg hs0]
      rw [hq, hinner_pt]; exact hux_le
  have hsup := support_integral_le_four_arcs hE_comp hE_ne γ γ' hderiv hcont'
    hloop0 hloop1 hloop2 hloop3 hdom
  have hbound_sq : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      (aParam * (π / 2) * x) ^ 2 + ((π / 2) * y) ^ 2 ≤ (aParam * (π / 2)) ^ 2 := by
    intro x y hxy
    have ha2 : 1 ≤ aParam ^ 2 := by unfold aParam; norm_num
    have hpi2 : 0 ≤ (π / 2) ^ 2 := sq_nonneg _
    have h1 : (aParam * (π / 2) * x) ^ 2 + ((π / 2) * y) ^ 2 =
        (π / 2) ^ 2 * (aParam ^ 2 * x ^ 2 + y ^ 2) := by ring
    have h2 : aParam ^ 2 * x ^ 2 + y ^ 2 ≤ aParam ^ 2 := by nlinarith [sq_nonneg y]
    rw [h1]
    nlinarith
  have hnorm_le : ∀ (j : Fin 4) (t : ℝ), ‖γ' j t‖ ≤ aParam * (π / 2) := by
    intro j t
    have hcs := Real.cos_sq_add_sin_sq (π / 2 * t)
    have hsc : Real.sin (π / 2 * t) ^ 2 + Real.cos (π / 2 * t) ^ 2 = 1 := by linarith
    have hnn : 0 ≤ aParam * (π / 2) := mul_nonneg aParam_pos.le (by positivity)
    fin_cases j
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [γ', Matrix.cons_val_zero, vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
      calc (-aParam * (π / 2) * Real.sin (π / 2 * t)) ^ 2 + (π / 2 * Real.cos (π / 2 * t)) ^ 2
          = (aParam * (π / 2) * Real.sin (π / 2 * t)) ^ 2 + (π / 2 * Real.cos (π / 2 * t)) ^ 2 := by ring
        _ ≤ (aParam * (π / 2)) ^ 2 := hbound_sq (Real.sin (π / 2 * t)) (Real.cos (π / 2 * t)) hsc
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [γ', Matrix.cons_val_one, Matrix.cons_val_zero, vec2_zero, vec2_one,
        Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
      calc (-aParam * (π / 2) * Real.cos (π / 2 * t)) ^ 2 + (-(π / 2) * Real.sin (π / 2 * t)) ^ 2
          = (aParam * (π / 2) * Real.cos (π / 2 * t)) ^ 2 + (π / 2 * Real.sin (π / 2 * t)) ^ 2 := by ring
        _ ≤ (aParam * (π / 2)) ^ 2 := hbound_sq (Real.cos (π / 2 * t)) (Real.sin (π / 2 * t)) hcs
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [γ', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, vec2_zero, vec2_one,
        Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
      calc (aParam * (π / 2) * Real.sin (π / 2 * t)) ^ 2 + (-(π / 2) * Real.cos (π / 2 * t)) ^ 2
          = (aParam * (π / 2) * Real.sin (π / 2 * t)) ^ 2 + (π / 2 * Real.cos (π / 2 * t)) ^ 2 := by ring
        _ ≤ (aParam * (π / 2)) ^ 2 := hbound_sq (Real.sin (π / 2 * t)) (Real.cos (π / 2 * t)) hsc
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [γ', Matrix.cons_val_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
      exact hbound_sq (Real.cos (π / 2 * t)) (Real.sin (π / 2 * t)) hcs
  have harc_le : ∀ j : Fin 4, ∫ t in (0 : ℝ)..1, ‖γ' j t‖ ≤ aParam * (π / 2) := by
    intro j
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
      ((hcont' j).norm.intervalIntegrable_of_Icc (by norm_num))
      (continuous_const.intervalIntegrable (μ := volume) 0 1) (fun t _ => hnorm_le j t)
    simpa [intervalIntegral.integral_const] using hmono
  have hsum_le : ∑ j : Fin 4, ∫ t in (0 : ℝ)..1, ‖γ' j t‖ ≤ 2 * π * aParam := by
    rw [Fin.sum_univ_four]
    linarith [harc_le 0, harc_le 1, harc_le 2, harc_le 3]
  exact le_trans hsup hsum_le

/-- Perimeter case 1: horizontal plane (`n 0 = 0 ∧ n 1 = 0`). -/
lemma perim_case_horiz {θ : ℝ} (hsin : Real.sin θ ≠ 0) {n : Space} (hn : ‖n‖ = 1) (d : ℝ)
    (hn0 : n 0 = 0) (hn1 : n 1 = 0)
    (hfin : Module.finrank ℝ (affineSpan ℝ (slice (KCone θ) (mkPlane n hn d))).direction = 2) :
    sectionPerimeter (KCone θ) (mkPlane n hn d) <
      ENNReal.ofReal (4 * √(aParam ^ 2 + HParam ^ 2)) := by
  let e₁ : Space := vec3 1 0 0
  let e₂ : Space := vec3 0 1 0
  have he₁ : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [e₂]
  have h12 : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, inner_space_eq]
  have hne1 : inner ℝ n e₁ = 0 := by simp [e₁, inner_space_eq, hn0]
  have hne2 : inner ℝ n e₂ = 0 := by simp [e₂, inner_space_eq, hn1]
  have hbound := sectionPerimeter_le_zero_support_integral (KCone_compact θ) (KCone_convex θ)
    (fun x hx => KCone_neg_mem hx) hn d he₁ he₂ h12 hne1 hne2 hfin
  set φ0 := planeIso n e₁ e₂ 0 he₁ he₂ h12
  set T₀ := φ0 ⁻¹' (slice (KCone θ) (mkPlane n hn 0))
  have hT0_eq : T₀ = {p : Plane2 | (p 0 / aParam) ^ 2 + (p 1) ^ 2 ≤ 1} := by
    ext p
    have hφp : φ0 p = vec3 (p 0) (p 1) 0 := by
      ext i; fin_cases i <;> simp [φ0, planeIso_apply, e₁, e₂]
    have hmem0 : inner ℝ n (φ0 p) = 0 := by
      rw [hφp, inner_space_eq, hn0, hn1]; simp
    change φ0 p ∈ KCone θ ∧ inner ℝ n (φ0 p) = 0 ↔ (p 0 / aParam) ^ 2 + (p 1) ^ 2 ≤ 1
    rw [and_iff_left hmem0]
    constructor
    · rintro ⟨u, hu, hcu⟩
      rw [hφp] at hcu
      have h0 : aParam * u 0 = p 0 := by simpa [coneMap_apply] using congrArg (fun v : Space => v 0) hcu
      have h1 : u 1 + HParam * Real.cos θ * u 2 = p 1 := by
        simpa [coneMap_apply] using congrArg (fun v : Space => v 1) hcu
      have h2 : -HParam * Real.sin θ * u 2 = 0 := by
        have := congrArg (fun v : Space => v 2) hcu
        simp only [coneMap_apply, vec3_two] at this; linarith
      have hu2 : u 2 = 0 := by
        rcases mul_eq_zero.mp h2 with h2' | hu2
        · exfalso
          rcases mul_eq_zero.mp h2' with hH | hs
          · linarith [HParam_pos]
          · exact hsin hs
        · exact hu2
      have hu1 : u 1 = p 1 := by rw [hu2, mul_zero, add_zero] at h1; exact h1
      have hu0 : u 0 = p 0 / aParam := by rw [← h0, mul_div_cancel_left₀ _ aParam_pos.ne']
      have hu' : √((p 0 / aParam) ^ 2 + (p 1) ^ 2) ≤ 1 := by
        simpa [C0, hu0, hu1, hu2] using hu
      simpa using (Real.sqrt_le_iff.mp hu').2
    · intro hp
      refine ⟨vec3 (p 0 / aParam) (p 1) 0, ?_, ?_⟩
      · change √((p 0 / aParam) ^ 2 + (p 1) ^ 2) + |(0 : ℝ)| ≤ 1
        rw [abs_zero, add_zero]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hp⟩
      · rw [hφp]; ext i; fin_cases i
        · simp [coneMap_apply, mul_div_cancel₀ _ aParam_pos.ne']
        · simp [coneMap_apply]
        · simp [coneMap_apply]
  have hnum_lt : 2 * π * aParam < 4 * √(aParam ^ 2 + HParam ^ 2) := by
    have hpi : π < 3.1416 := Real.pi_lt_d4
    have hsqrt_gt : (1.6 : ℝ) < √(aParam ^ 2 + HParam ^ 2) := by
      refine (Real.lt_sqrt (by norm_num)).mpr ?_
      unfold aParam HParam; norm_num
    unfold aParam at *
    nlinarith
  have hpos : 0 < 4 * √(aParam ^ 2 + HParam ^ 2) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith [pow_pos aParam_pos 2, sq_nonneg HParam]))
  refine lt_of_le_of_lt (le_trans hbound (ENNReal.ofReal_le_ofReal ?_)) ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hnum_lt)
  rw [hT0_eq]
  exact ellipse_support_integral_le

/-- Helper: for `C = 0`, `0 < n 0 ^ 2 + n 1 ^ 2`, and an opaque orthonormal frame `(e₁, e₂)`
    orthogonal to `n`, perimeter of `KCone θ ∩ mkPlane n hn d` is `< 4 * √(aParam^2 + HParam^2)`. -/
lemma perim_case_C_zero_frame {θ : ℝ} (_hθ : θ ∈ Icc 0 (π / 2)) (_hsin : Real.sin θ ≠ 0)
    {n e₁ e₂ : Space} (hn : ‖n‖ = 1) (d : ℝ) (hr_sq : 0 < n 0 ^ 2 + n 1 ^ 2)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (hn1 : inner ℝ n e₁ = 0) (hn2 : inner ℝ n e₂ = 0)
    (hC0 : HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ) = 0)
    (hne : mkPlane n hn d ≠ planeQ θ)
    (hfin : Module.finrank ℝ (affineSpan ℝ (slice (KCone θ) (mkPlane n hn d))).direction = 2) :
    sectionPerimeter (KCone θ) (mkPlane n hn d) <
      ENNReal.ofReal (4 * √(aParam ^ 2 + HParam ^ 2)) := by
  let φd := planeIso n e₁ e₂ d he₁ he₂ h12
  let φ0 := planeIso n e₁ e₂ 0 he₁ he₂ h12
  let Td := φd ⁻¹' (slice (KCone θ) (mkPlane n hn d))
  obtain ⟨hTd_comp, hTd_conv, hTd_int, hperim⟩ :=
    sectionPerimeter_eq_frontier_of_planeIso (KCone_compact θ) (KCone_convex θ)
      hn d he₁ he₂ h12 hn1 hn2 hfin
  have hTd_ne : Td.Nonempty := hTd_int.mono interior_subset
  set R := √((aParam * n 0) ^ 2 + n 1 ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by
    have ha2 : 1 ≤ aParam ^ 2 := by unfold aParam; norm_num
    nlinarith [hr_sq, sq_nonneg (n 0), sq_nonneg (n 1)])
  have hR2 : R ^ 2 = (aParam * n 0) ^ 2 + n 1 ^ 2 := Real.sq_sqrt (by positivity)
  set c0 := aParam * n 0 / R
  set s0 := n 1 / R
  have hc0s0 : c0 ^ 2 + s0 ^ 2 = 1 := by
    simp only [c0, s0]; field_simp [hR_pos.ne']; linarith
  let p_eq : Space := coneMap θ (vec3 (-s0) c0 0)
  let q_apex : Space := coneMap θ (vec3 0 0 1)
  let x_base : Space := (d / R) • coneMap θ (vec3 c0 s0 0)
  have hnp : inner ℝ n p_eq = 0 := by
    simp only [p_eq, coneMap_apply, inner_space_eq, vec3_zero, vec3_one, vec3_two, c0, s0]; ring
  have hnq : inner ℝ n q_apex = 0 := by
    have : inner ℝ n q_apex = HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ) := by
      simp only [q_apex, coneMap_apply, inner_space_eq, vec3_zero, vec3_one, vec3_two]; ring
    rw [this, hC0]
  have hnx : inner ℝ n x_base = d := by
    simp only [x_base, coneMap_apply, inner_smul_right, inner_space_eq, vec3_zero, vec3_one,
      vec3_two, c0, s0]
    have hnum : n 0 * (aParam * (aParam * n 0 / R)) + n 1 * (n 1 / R + HParam * Real.cos θ * 0) +
        n 2 * -(HParam * Real.sin θ * 0) = R := by
      field_simp [hR_pos.ne']; linarith [hR2]
    rw [hnum]; exact div_mul_cancel₀ d hR_pos.ne'
  let pull : Space → Plane2 := fun v => vec2 (inner ℝ e₁ v) (inner ℝ e₂ v)
  let p2 : Plane2 := pull p_eq
  let q2 : Plane2 := pull q_apex
  let c2 : Plane2 := pull (x_base - d • n)
  have hφ0_p : φ0 p2 = p_eq := planeIso_zero_pull hn he₁ he₂ h12 hn1 hn2 hnp
  have hφ0_q : φ0 q2 = q_apex := planeIso_zero_pull hn he₁ he₂ h12 hn1 hn2 hnq
  have hφd_c : φd c2 = x_base := by
    have hnb : inner ℝ n (x_base - d • n) = 0 := by
      rw [inner_sub_right, hnx, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
    have h1 := planeIso_zero_pull hn he₁ he₂ h12 hn1 hn2 hnb
    have h2 : φd c2 = d • n + φ0 c2 := by
      ext i; simp only [φd, φ0, planeIso_apply, zero_smul, zero_add, PiLp.add_apply]; ring
    rw [h2, h1]; abel
  have hnorm_p : ‖p2‖ ^ 2 = aParam ^ 2 * s0 ^ 2 + c0 ^ 2 := by
    have h1 : ‖p2‖ = ‖p_eq‖ := by
      have := φ0.isometry.dist_eq p2 0
      rw [dist_zero_right, dist_eq_norm, hφ0_p, show φ0 0 = 0 by simp [φ0, planeIso_apply],
        sub_zero] at this
      exact this.symm
    rw [h1, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp [p_eq, coneMap_apply, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_p_le : ‖p2‖ ^ 2 ≤ aParam ^ 2 := by
    have ha2 : 1 ≤ aParam ^ 2 := by unfold aParam; norm_num
    nlinarith only [hnorm_p, hc0s0, sq_nonneg c0, ha2]
  have hnorm_q : ‖q2‖ = HParam := by
    have h1 : ‖q2‖ = ‖q_apex‖ := by
      have := φ0.isometry.dist_eq q2 0
      rw [dist_zero_right, dist_eq_norm, hφ0_q, show φ0 0 = 0 by simp [φ0, planeIso_apply],
        sub_zero] at this
      exact this.symm
    rw [h1, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [q_apex, coneMap_apply, vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs,
      mul_zero, zero_add, mul_one, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hcs : (HParam * Real.cos θ) ^ 2 + (-(HParam * Real.sin θ)) ^ 2 = HParam ^ 2 := by
      linear_combination HParam ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [hcs, Real.sqrt_sq HParam_pos.le]
  -- Parameterize every point p ∈ Td as c2 + s • p2 + w • q2 with √((d/R)^2 + s^2) + |w| ≤ 1
  have hparam : ∀ p ∈ Td, ∃ s w : ℝ, √((d / R) ^ 2 + s ^ 2) + |w| ≤ 1 ∧
      p = c2 + s • p2 + w • q2 := by
    intro p hp
    rcases hp.1 with ⟨u, hu, hcu⟩
    have hmemP : inner ℝ n (coneMap θ u) = d := by
      rw [hcu]; exact (mem_mkPlane_iff n hn d _).mp hp.2
    have hpar_eq : R * (c0 * u 0 + s0 * u 1) = d := by
      have h1 : inner ℝ n (coneMap θ u) =
          aParam * n 0 * u 0 + n 1 * u 1 + HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ) * u 2 := by
        simp only [coneMap_apply, inner_space_eq, vec3_zero, vec3_one, vec3_two]; ring
      rw [hC0, zero_mul, add_zero] at h1
      have h2 : R * (c0 * u 0 + s0 * u 1) = aParam * n 0 * u 0 + n 1 * u 1 := by
        simp only [c0, s0]; field_simp [hR_pos.ne']
      linarith
    have hxpar : c0 * u 0 + s0 * u 1 = d / R := by
      rw [← hpar_eq, mul_div_cancel_left₀ _ hR_pos.ne']
    set s := -s0 * u 0 + c0 * u 1
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = (d / R) ^ 2 + s ^ 2 := by
      have h1 : (c0 * u 0 + s0 * u 1) ^ 2 + (-s0 * u 0 + c0 * u 1) ^ 2 =
          (c0 ^ 2 + s0 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
      rw [hxpar, hc0s0, one_mul] at h1
      exact h1.symm
    have hu_ineq : √((d / R) ^ 2 + s ^ 2) + |u 2| ≤ 1 := by
      rw [← hu_sq]; exact hu
    have hφ_eq : φd (c2 + s • p2 + u 2 • q2) = φd p := by
      have hlin : φd (c2 + s • p2 + u 2 • q2) = x_base + s • p_eq + u 2 • q_apex := by
        have h1 : φd (c2 + s • p2 + u 2 • q2) = φd c2 + s • φ0 p2 + u 2 • φ0 q2 := by
          ext i; simp only [φd, φ0, planeIso_apply, zero_smul, zero_add, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]; ring
        rw [h1, hφd_c, hφ0_p, hφ0_q]
      rw [hlin, ← hcu]
      have hu0_eq : u 0 = (d / R) * c0 - s * s0 := by
        have h1 : (c0 * u 0 + s0 * u 1) * c0 - (-s0 * u 0 + c0 * u 1) * s0 =
            (c0 ^ 2 + s0 ^ 2) * u 0 := by ring
        rw [hxpar, hc0s0, one_mul] at h1; exact h1.symm
      have hu1_eq : u 1 = (d / R) * s0 + s * c0 := by
        have h1 : (c0 * u 0 + s0 * u 1) * s0 + (-s0 * u 0 + c0 * u 1) * c0 =
            (c0 ^ 2 + s0 ^ 2) * u 1 := by ring
        rw [hxpar, hc0s0, one_mul] at h1; exact h1.symm
      ext i; fin_cases i
      · simp [x_base, p_eq, q_apex, coneMap_apply]; rw [hu0_eq]; ring
      · simp [x_base, p_eq, q_apex, coneMap_apply]; rw [hu1_eq]; ring
      · simp [x_base, p_eq, q_apex, coneMap_apply]; ring
    exact ⟨s, u 2, hu_ineq, (φd.isometry.injective hφ_eq).symm⟩
  set δ := |d / R|
  have hδ_lt : δ < 1 := by
    by_contra hge
    push Not at hge
    have hsub : Td ⊆ {c2} := by
      intro p hp
      obtain ⟨s, w, hsw, rfl⟩ := hparam p hp
      have hsq : δ ≤ √((d / R) ^ 2 + s ^ 2) := by
        change |d / R| ≤ √((d / R) ^ 2 + s ^ 2)
        rw [← Real.sqrt_sq (abs_nonneg (d / R)), sq_abs]
        exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg s])
      have hw0 : w = 0 := abs_eq_zero.mp (by linarith only [hsw, hsq, hge, abs_nonneg w])
      have hs0' : s = 0 := by
        have h1 : √((d / R) ^ 2 + s ^ 2) ≤ 1 := by linarith only [hsw, abs_nonneg w]
        have h2 : (d / R) ^ 2 + s ^ 2 ≤ 1 := by simpa using (Real.sqrt_le_iff.mp h1).2
        have h3 : 1 ≤ (d / R) ^ 2 := by
          have : 1 ≤ |d / R| := hge
          rw [← sq_abs]; nlinarith only [this]
        nlinarith only [h2, h3, sq_nonneg s]
      simp [hw0, hs0']
    obtain ⟨p₀, hp₀⟩ := hTd_int
    have hsub_int := interior_mono hsub hp₀
    have hempty : interior ({c2} : Set Plane2) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      have hball : Metric.ball y ε ⊆ {c2} := hball.trans interior_subset
      have h1 := hball (show y + vec2 (ε / 2) 0 ∈ Metric.ball y ε by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq,
          Fin.sum_univ_two]
        simp only [vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]; linarith)
      have h2 := hball (Metric.mem_ball_self hε)
      rw [Set.mem_singleton_iff] at h1 h2
      have h3 : vec2 (ε / 2) 0 = 0 := by
        have := congrArg (fun v => v - y) (h1.trans h2.symm)
        simpa using this
      have h4 := congrArg (fun v : Plane2 => v 0) h3
      simp at h4; linarith
    rw [hempty] at hsub_int; exact hsub_int
  rw [hperim]
  refine lt_of_le_of_lt (hausdorffMeasure_one_frontier_le_support_integral hTd_comp hTd_conv hTd_int) ?_
  have hpos_rhs : 0 < 4 * √(aParam ^ 2 + HParam ^ 2) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith [pow_pos aParam_pos 2, sq_nonneg HParam]))
  apply (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr
  by_cases hd0 : d = 0
  · -- Subcase d = 0: Td is a rhombus, and H ≠ planeQ θ forces n 0 ≠ 0 so ‖p2‖ < aParam!
    have hn0_ne : n 0 ≠ 0 := by
      intro hn0
      have hC_rel : n 1 * Real.cos θ = n 2 * Real.sin θ := by
        rcases mul_eq_zero.mp hC0 with hH | hdiff
        · linarith [HParam_pos]
        · linarith
      have hsq : n 1 ^ 2 + n 2 ^ 2 = 1 := by
        have h := norm_sq_space n
        rw [hn, one_pow, hn0, zero_pow (by norm_num), zero_add] at h
        exact h.symm
      have hcs := Real.cos_sq_add_sin_sq θ
      have hdet : (n 1 * Real.cos θ - n 2 * Real.sin θ) ^ 2 +
          (n 1 * Real.sin θ + n 2 * Real.cos θ) ^ 2 = 1 := by
        linear_combination (Real.cos θ ^ 2 + Real.sin θ ^ 2) * hsq + hcs
      rw [show n 1 * Real.cos θ - n 2 * Real.sin θ = 0 by linarith only [hC_rel],
        zero_pow (by norm_num), zero_add] at hdet
      rcases sq_eq_one_iff.mp hdet with hpos | hneg
      · have heq_n : n = normalQ θ := by
          ext i; fin_cases i
          · simp [normalQ, hn0]
          · change n 1 = (normalQ θ) 1; simp only [normalQ, vec3_one]
            linear_combination Real.cos θ * hC_rel + Real.sin θ * hpos - n 1 * hcs
          · change n 2 = (normalQ θ) 2; simp only [normalQ, vec3_two]
            linear_combination -Real.sin θ * hC_rel + Real.cos θ * hpos - n 2 * hcs
        exact hne ((mkPlane_eq_iff _ _ _ _ _ _).mpr (Or.inl ⟨heq_n, hd0⟩))
      · have heq_n : n = -normalQ θ := by
          ext i; fin_cases i
          · simp [normalQ, hn0]
          · change n 1 = (-normalQ θ) 1; simp only [normalQ, PiLp.neg_apply, vec3_one]
            linear_combination Real.cos θ * hC_rel + Real.sin θ * hneg - n 1 * hcs
          · change n 2 = (-normalQ θ) 2; simp only [normalQ, PiLp.neg_apply, vec3_two]
            linear_combination -Real.sin θ * hC_rel + Real.cos θ * hneg - n 2 * hcs
        exact hne ((mkPlane_eq_iff _ _ _ _ _ _).mpr (Or.inr ⟨heq_n, by linarith only [hd0]⟩))
    have hnorm_p_lt : ‖p2‖ ^ 2 < aParam ^ 2 := by
      have hc0_ne : c0 ≠ 0 := div_ne_zero (mul_ne_zero aParam_pos.ne' hn0_ne) hR_pos.ne'
      have hc0_pos : 0 < c0 ^ 2 := sq_pos_of_ne_zero hc0_ne
      have ha2 : 1 < aParam ^ 2 := by unfold aParam; norm_num
      nlinarith only [hnorm_p, hc0s0, hc0_pos, ha2]
    let v : ℕ → Plane2 := fun k =>
      if k = 0 then c2 + p2
      else if k = 1 then c2 + q2
      else if k = 2 then c2 - p2
      else if k = 3 then c2 - q2
      else c2 + p2
    have hv_loop : v 4 = v 0 := by simp [v]
    have hv_dom : ∀ p ∈ Td, ∀ u : Plane2, ‖u‖ = 1 →
        ∃ k ∈ Finset.range 4, inner ℝ u p ≤ inner ℝ u (v k) + 0 := by
      intro p hp u _
      obtain ⟨s, w, hsw, rfl⟩ := hparam p hp
      rw [hd0, zero_div, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs] at hsw
      have hM : ∃ k ∈ Finset.range 4,
          max |inner ℝ u p2| |inner ℝ u q2| = inner ℝ u (v k) - inner ℝ u c2 := by
        rcases le_total |inner ℝ u p2| |inner ℝ u q2| with hle | hle
        · rw [max_eq_right hle]
          by_cases hq0 : 0 ≤ inner ℝ u q2
          · refine ⟨1, by decide, ?_⟩
            simp only [v, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, inner_add_right, abs_of_nonneg hq0]; ring
          · refine ⟨3, by decide, ?_⟩
            simp only [v, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, inner_sub_right, abs_of_neg (not_le.mp hq0)]; ring
        · rw [max_eq_left hle]
          by_cases hp0 : 0 ≤ inner ℝ u p2
          · refine ⟨0, by decide, ?_⟩
            simp only [v, ↓reduceIte, inner_add_right, abs_of_nonneg hp0]; ring
          · refine ⟨2, by decide, ?_⟩
            simp only [v, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
              inner_sub_right, abs_of_neg (not_le.mp hp0)]; ring
      obtain ⟨k, hk, hkeq⟩ := hM
      refine ⟨k, hk, ?_⟩
      rw [add_zero, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : s * inner ℝ u p2 ≤ |s| * max |inner ℝ u p2| |inner ℝ u q2| := by
        calc s * inner ℝ u p2 ≤ |s * inner ℝ u p2| := le_abs_self _
          _ = |s| * |inner ℝ u p2| := abs_mul _ _
          _ ≤ |s| * max |inner ℝ u p2| |inner ℝ u q2| :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
      have h2 : w * inner ℝ u q2 ≤ |w| * max |inner ℝ u p2| |inner ℝ u q2| := by
        calc w * inner ℝ u q2 ≤ |w * inner ℝ u q2| := le_abs_self _
          _ = |w| * |inner ℝ u q2| := abs_mul _ _
          _ ≤ |w| * max |inner ℝ u p2| |inner ℝ u q2| :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
      have h3 : (|s| + |w|) * max |inner ℝ u p2| |inner ℝ u q2| ≤
          max |inner ℝ u p2| |inner ℝ u q2| := by
        have hmax0 : 0 ≤ max |inner ℝ u p2| |inner ℝ u q2| := le_trans (abs_nonneg _) (le_max_left _ _)
        nlinarith only [hsw, hmax0]
      linarith
    have hpoly := support_integral_le_polygon_eps hTd_comp hTd_ne v hv_loop hv_dom
    rw [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hpoly
    have hn0 : v 1 - v 0 = q2 - p2 := by simp [v]
    have hn1' : v 2 - v 1 = -(p2 + q2) := by simp [v]; abel
    have hn2' : v 3 - v 2 = p2 - q2 := by simp [v]
    have hn3 : v 4 - v 3 = p2 + q2 := by simp [v]
    rw [hn0, hn1', hn2', hn3, norm_neg, norm_sub_rev] at hpoly
    have hcs_sq : ‖p2 - q2‖ + ‖p2 + q2‖ ≤ 2 * √(‖p2‖ ^ 2 + ‖q2‖ ^ 2) := by
      have h1 : ‖p2 - q2‖ = √(‖p2‖ ^ 2 + ‖q2‖ ^ 2 - 2 * inner ℝ p2 q2) := by
        rw [← Real.sqrt_sq (norm_nonneg (p2 - q2)), norm_sub_sq_real]; congr 1; ring
      have h2 : ‖p2 + q2‖ = √(‖p2‖ ^ 2 + ‖q2‖ ^ 2 + 2 * inner ℝ p2 q2) := by
        rw [← Real.sqrt_sq (norm_nonneg (p2 + q2)), norm_add_sq_real]; congr 1; ring
      rw [h1, h2]
      exact sqrt_sub_add_sqrt_add_le
        (by have := norm_sub_sq_real p2 q2; linarith only [this, sq_nonneg ‖p2 - q2‖])
        (by have := norm_add_sq_real p2 q2; linarith only [this, sq_nonneg ‖p2 + q2‖])
    have hlt_sq : √(‖p2‖ ^ 2 + ‖q2‖ ^ 2) < √(aParam ^ 2 + HParam ^ 2) := by
      rw [hnorm_q]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith
  · -- Subcase d ≠ 0: 0 < δ < 1, use 4 smooth arcs with sMax = √(1 - δ^2) < 1!
    have hδ_pos : 0 < δ := abs_pos.mpr (div_ne_zero hd0 hR_pos.ne')
    set sMax := √(1 - δ ^ 2)
    have hδ_sq_lt : δ ^ 2 < 1 := by nlinarith only [hδ_pos, hδ_lt]
    have hsMax_pos : 0 < sMax := Real.sqrt_pos.mpr (by linarith only [hδ_sq_lt])
    have hsMax_lt : sMax < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith only [hδ_sq_lt]) (by nlinarith only [hδ_pos])
    have hsMax2 : sMax ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (by linarith only [hδ_sq_lt])
    let g : ℝ → ℝ := fun u => 1 - √((sMax * u) ^ 2 + δ ^ 2)
    let g' : ℝ → ℝ := fun u => -(sMax ^ 2 * u) / √((sMax * u) ^ 2 + δ ^ 2)
    have hrad_pos : ∀ u : ℝ, 0 < (sMax * u) ^ 2 + δ ^ 2 := fun u => by positivity
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
      intro u
      have h1 : HasDerivAt (fun x : ℝ => (sMax * x) ^ 2 + δ ^ 2) (2 * sMax ^ 2 * u) u := by
        have ha : HasDerivAt (fun x : ℝ => sMax * x) sMax u := by
          simpa using (hasDerivAt_id u).const_mul sMax
        have hb := (ha.pow 2).add_const (δ ^ 2)
        exact hb.congr_deriv (by ring)
      have h2 := h1.sqrt (hrad_pos u).ne'
      have h3 := (hasDerivAt_const u (1 : ℝ)).sub h2
      refine h3.congr_deriv ?_
      simp only [g']; field_simp [(Real.sqrt_pos.mpr (hrad_pos u)).ne']; ring
    have hg_cont' : Continuous g' := by
      unfold g'
      exact Continuous.div (by fun_prop) (by fun_prop) (fun u => (Real.sqrt_pos.mpr (hrad_pos u)).ne')
    have hg0 : g 0 = 1 - δ := by simp [g, Real.sqrt_sq hδ_pos.le]
    have hg1 : g 1 = 0 := by
      simp only [g, mul_one]
      rw [show sMax ^ 2 + δ ^ 2 = 1 by linarith, Real.sqrt_one, sub_self]
    let γ : Fin 4 → ℝ → Plane2 := ![
      fun u => c2 + (sMax * u) • p2 + g u • q2,
      fun u => c2 + (sMax * (1 - u)) • p2 - g (1 - u) • q2,
      fun u => c2 - (sMax * u) • p2 - g u • q2,
      fun u => c2 - (sMax * (1 - u)) • p2 + g (1 - u) • q2]
    let γ' : Fin 4 → ℝ → Plane2 := ![
      fun u => sMax • p2 + g' u • q2,
      fun u => (-sMax) • p2 + g' (1 - u) • q2,
      fun u => (-sMax) • p2 - g' u • q2,
      fun u => sMax • p2 - g' (1 - u) • q2]
    have hderiv : ∀ j : Fin 4, ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (γ j) (γ' j u) u := by
      intro j u _
      have hsu : HasDerivAt (fun x : ℝ => sMax * x) sMax u := by
        simpa using (hasDerivAt_id u).const_mul sMax
      have h1u : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
      have hs1u : HasDerivAt (fun x : ℝ => sMax * (1 - x)) (-sMax) u :=
        (h1u.const_mul sMax).congr_deriv (by ring)
      have hg1u : HasDerivAt (fun x : ℝ => g (1 - x)) (-g' (1 - u)) u :=
        ((hg_deriv (1 - u)).comp u h1u).congr_deriv (by ring)
      fin_cases j
      · have h := ((hasDerivAt_const u c2).add (hsu.smul_const p2)).add ((hg_deriv u).smul_const q2)
        exact h.congr_deriv (by simp [γ'])
      · have h := ((hasDerivAt_const u c2).add (hs1u.smul_const p2)).sub (hg1u.smul_const q2)
        exact h.congr_deriv (by simp [γ'])
      · have h := ((hasDerivAt_const u c2).sub (hsu.smul_const p2)).sub ((hg_deriv u).smul_const q2)
        exact h.congr_deriv (by simp [γ'])
      · have h := ((hasDerivAt_const u c2).sub (hs1u.smul_const p2)).add (hg1u.smul_const q2)
        exact h.congr_deriv (by simp [γ', sub_eq_add_neg])
    have hcont' : ∀ j : Fin 4, ContinuousOn (γ' j) (Icc 0 1) := by
      have hg1 : Continuous (fun u : ℝ => g' (1 - u)) := hg_cont'.comp (continuous_const.sub continuous_id)
      intro j; fin_cases j
      · exact (continuous_const.add (hg_cont'.smul continuous_const)).continuousOn
      · exact (continuous_const.add (hg1.smul continuous_const)).continuousOn
      · exact (continuous_const.sub (hg_cont'.smul continuous_const)).continuousOn
      · exact (continuous_const.sub (hg1.smul continuous_const)).continuousOn
    have hloop0 : γ 0 1 = γ 1 0 := by simp [γ, hg1]
    have hloop1 : γ 1 1 = γ 2 0 := by simp [γ, hg0]
    have hloop2 : γ 2 1 = γ 3 0 := by simp [γ, hg1]
    have hloop3 : γ 3 1 = γ 0 0 := by simp [γ, hg0]
    have hdom : ∀ p ∈ Td, ∀ u : Plane2, ‖u‖ = 1 →
        ∃ (j : Fin 4) (t : ℝ), t ∈ Icc 0 1 ∧ inner ℝ u p ≤ inner ℝ u (γ j t) := by
      intro p hp u _
      obtain ⟨s, w, hsw, rfl⟩ := hparam p hp
      have hsq_le : (d / R) ^ 2 + s ^ 2 ≤ 1 := by
        have h1 : √((d / R) ^ 2 + s ^ 2) ≤ 1 := by linarith only [hsw, abs_nonneg w]
        have h2 := (Real.sqrt_le_iff.mp h1).2
        linarith only [h2]
      have hs_le : |s| ≤ sMax := by
        have h1 : |s| ^ 2 ≤ sMax ^ 2 := by rw [sq_abs, hsMax2]; rw [show δ ^ 2 = (d / R) ^ 2 by exact sq_abs _]; linarith only [hsq_le]
        nlinarith only [h1, abs_nonneg s, hsMax_pos]
      set t := |s| / sMax
      have ht_in : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hsMax_pos).mpr hs_le⟩
      have hst : sMax * t = |s| := mul_div_cancel₀ _ hsMax_pos.ne'
      have hw_le : |w| ≤ g t := by
        simp only [g, hst, sq_abs]
        have hδ2 : δ ^ 2 = (d / R) ^ 2 := sq_abs _
        rw [hδ2, add_comm]
        linarith
      have h1t_in : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht_in.2], by linarith [ht_in.1]⟩
      by_cases hs0' : 0 ≤ s <;> by_cases hq_sign : 0 ≤ inner ℝ u q2
      · refine ⟨0, t, ht_in, ?_⟩
        have h1 : inner ℝ u (γ 0 t) = inner ℝ u c2 + s * inner ℝ u p2 + g t * inner ℝ u q2 := by
          simp only [γ, Matrix.cons_val_zero, inner_add_right, inner_smul_right, hst,
            abs_of_nonneg hs0']
        rw [h1, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
        have : w ≤ g t := le_trans (le_abs_self w) hw_le
        nlinarith only [this, hq_sign]
      · refine ⟨1, 1 - t, h1t_in, ?_⟩
        have h1 : inner ℝ u (γ 1 (1 - t)) = inner ℝ u c2 + s * inner ℝ u p2 - g t * inner ℝ u q2 := by
          simp only [γ, Matrix.cons_val_one, Matrix.cons_val_zero, sub_sub_cancel,
            inner_sub_right, inner_add_right, inner_smul_right, hst, abs_of_nonneg hs0']
        rw [h1, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
        have : -g t ≤ w := by linarith only [(abs_le.mp hw_le).1]
        have hqn : inner ℝ u q2 < 0 := not_le.mp hq_sign
        nlinarith only [this, hqn]
      · push Not at hs0'
        refine ⟨3, 1 - t, h1t_in, ?_⟩
        have h1 : inner ℝ u (γ 3 (1 - t)) = inner ℝ u c2 + s * inner ℝ u p2 + g t * inner ℝ u q2 := by
          simp only [γ, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            sub_sub_cancel, inner_add_right, inner_sub_right, inner_smul_right, hst, abs_of_neg hs0']
          ring
        rw [h1, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
        have : w ≤ g t := le_trans (le_abs_self w) hw_le
        nlinarith only [this, hq_sign]
      · push Not at hs0' hq_sign
        refine ⟨2, t, ht_in, ?_⟩
        have h1 : inner ℝ u (γ 2 t) = inner ℝ u c2 + s * inner ℝ u p2 - g t * inner ℝ u q2 := by
          simp only [γ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            inner_sub_right, inner_smul_right, hst, abs_of_neg hs0']
          ring
        rw [h1, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
        have : -g t ≤ w := by linarith only [(abs_le.mp hw_le).1]
        nlinarith only [this, hq_sign]
    have hsup := support_integral_le_four_arcs hTd_comp hTd_ne γ γ' hderiv hcont'
      hloop0 hloop1 hloop2 hloop3 hdom
    -- Pair Arc 0 + Arc 1 and Arc 2 + Arc 3 using √(X - Y) + √(X + Y) ≤ 2 √X!
    have hrev1 : ∫ u in (0 : ℝ)..1, ‖γ' 1 u‖ = ∫ u in (0 : ℝ)..1, ‖(-sMax) • p2 + g' u • q2‖ := by
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun u => ‖(-sMax) • p2 + g' u • q2‖) (1 : ℝ)
      simpa [γ'] using h
    have hrev3 : ∫ u in (0 : ℝ)..1, ‖γ' 3 u‖ = ∫ u in (0 : ℝ)..1, ‖sMax • p2 - g' u • q2‖ := by
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun u => ‖sMax • p2 - g' u • q2‖) (1 : ℝ)
      simpa [γ'] using h
    have hpair_pt : ∀ u ∈ Icc (0 : ℝ) 1,
        ‖sMax • p2 + g' u • q2‖ + ‖(-sMax) • p2 + g' u • q2‖ ≤
          2 * sMax * √(aParam ^ 2 + HParam ^ 2) := by
      intro u hu
      have h1 : ‖sMax • p2 + g' u • q2‖ =
          √((sMax ^ 2 * ‖p2‖ ^ 2 + (g' u) ^ 2 * ‖q2‖ ^ 2) + 2 * sMax * g' u * inner ℝ p2 q2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        congr 1; ring
      have h2 : ‖(-sMax) • p2 + g' u • q2‖ =
          √((sMax ^ 2 * ‖p2‖ ^ 2 + (g' u) ^ 2 * ‖q2‖ ^ 2) - 2 * sMax * g' u * inner ℝ p2 q2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        congr 1; ring
      have hcs : ‖sMax • p2 + g' u • q2‖ + ‖(-sMax) • p2 + g' u • q2‖ ≤
          2 * √(sMax ^ 2 * ‖p2‖ ^ 2 + (g' u) ^ 2 * ‖q2‖ ^ 2) := by
        rw [h1, h2, add_comm]
        exact sqrt_sub_add_sqrt_add_le
          (by have := sq_nonneg ‖(-sMax) • p2 + g' u • q2‖; rw [norm_add_sq_real, norm_smul,
                norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
                inner_smul_left, inner_smul_right, RCLike.conj_to_real] at this; linarith)
          (by have := sq_nonneg ‖sMax • p2 + g' u • q2‖; rw [norm_add_sq_real, norm_smul,
                norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
                inner_smul_left, inner_smul_right, RCLike.conj_to_real] at this; linarith)
      have hg'_sq : (g' u) ^ 2 ≤ sMax ^ 2 := by
        simp only [g', div_pow, neg_sq, Real.sq_sqrt (hrad_pos u).le]
        rw [div_le_iff₀ (hrad_pos u)]
        nlinarith only [sq_nonneg (sMax * u), sq_nonneg δ, sq_nonneg sMax]
      have hle_rad : √(sMax ^ 2 * ‖p2‖ ^ 2 + (g' u) ^ 2 * ‖q2‖ ^ 2) ≤
          sMax * √(aParam ^ 2 + HParam ^ 2) := by
        calc √(sMax ^ 2 * ‖p2‖ ^ 2 + (g' u) ^ 2 * ‖q2‖ ^ 2)
            ≤ √(sMax ^ 2 * (aParam ^ 2 + HParam ^ 2)) := by
              apply Real.sqrt_le_sqrt
              rw [hnorm_q]
              have h1 : sMax ^ 2 * ‖p2‖ ^ 2 ≤ sMax ^ 2 * aParam ^ 2 :=
                mul_le_mul_of_nonneg_left hnorm_p_le (sq_nonneg sMax)
              have h2 : (g' u) ^ 2 * HParam ^ 2 ≤ sMax ^ 2 * HParam ^ 2 :=
                mul_le_mul_of_nonneg_right hg'_sq (sq_nonneg HParam)
              rw [mul_add]; linarith only [h1, h2]
          _ = sMax * √(aParam ^ 2 + HParam ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg sMax), Real.sqrt_sq hsMax_pos.le]
      linarith
    have hnorm2_eq : ∀ u : ℝ, ‖γ' 2 u‖ = ‖sMax • p2 + g' u • q2‖ := by
      intro u; simp only [γ', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [← norm_neg]; congr 1; simp [neg_smul]; abel
    have hnorm3_eq : ∀ u : ℝ, ‖sMax • p2 - g' u • q2‖ = ‖(-sMax) • p2 + g' u • q2‖ := by
      intro u; rw [← norm_neg]; congr 1; simp [neg_smul]; abel
    have hc_a : IntervalIntegrable (fun u => ‖sMax • p2 + g' u • q2‖) volume 0 1 :=
      (by fun_prop : Continuous fun u => ‖sMax • p2 + g' u • q2‖).intervalIntegrable 0 1
    have hc_b : IntervalIntegrable (fun u => ‖(-sMax) • p2 + g' u • q2‖) volume 0 1 :=
      (by fun_prop : Continuous fun u => ‖(-sMax) • p2 + g' u • q2‖).intervalIntegrable 0 1
    have hpair_int : (∫ u in (0 : ℝ)..1, ‖sMax • p2 + g' u • q2‖) +
        (∫ u in (0 : ℝ)..1, ‖(-sMax) • p2 + g' u • q2‖) ≤
        2 * sMax * √(aParam ^ 2 + HParam ^ 2) := by
      rw [← intervalIntegral.integral_add hc_a hc_b]
      have hmono := intervalIntegral.integral_mono_on (by norm_num) (hc_a.add hc_b)
        (continuous_const.intervalIntegrable 0 1) hpair_pt
      simpa [intervalIntegral.integral_const] using hmono
    have hsum_eq : ∑ j : Fin 4, ∫ u in (0 : ℝ)..1, ‖γ' j u‖ =
        2 * ((∫ u in (0 : ℝ)..1, ‖sMax • p2 + g' u • q2‖) +
          (∫ u in (0 : ℝ)..1, ‖(-sMax) • p2 + g' u • q2‖)) := by
      rw [Fin.sum_univ_four, hrev1, hrev3]
      simp_rw [hnorm2_eq, hnorm3_eq]
      change (∫ u in (0 : ℝ)..1, ‖sMax • p2 + g' u • q2‖) +
          (∫ u in (0 : ℝ)..1, ‖(-sMax) • p2 + g' u • q2‖) +
          (∫ u in (0 : ℝ)..1, ‖sMax • p2 + g' u • q2‖) +
          (∫ u in (0 : ℝ)..1, ‖(-sMax) • p2 + g' u • q2‖) = _
      ring
    have hlt_final : 4 * sMax * √(aParam ^ 2 + HParam ^ 2) < 4 * √(aParam ^ 2 + HParam ^ 2) := by
      have hrad : 0 < √(aParam ^ 2 + HParam ^ 2) := Real.sqrt_pos.mpr (by linarith only [pow_pos aParam_pos 2, sq_nonneg HParam])
      nlinarith only [hsMax_lt, hrad]
    linarith

/-- Perimeter case 2: `C = 0` and `0 < n 0 ^ 2 + n 1 ^ 2`, wrapper constructing the frame. -/
lemma perim_case_C_zero {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) (hsin : Real.sin θ ≠ 0)
    {n : Space} (hn : ‖n‖ = 1) (d : ℝ) (hr_sq : 0 < n 0 ^ 2 + n 1 ^ 2)
    (hC0 : HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ) = 0)
    (hne : mkPlane n hn d ≠ planeQ θ)
    (hfin : Module.finrank ℝ (affineSpan ℝ (slice (KCone θ) (mkPlane n hn d))).direction = 2) :
    sectionPerimeter (KCone θ) (mkPlane n hn d) <
      ENNReal.ofReal (4 * √(aParam ^ 2 + HParam ^ 2)) := by
  obtain ⟨he₁, he₂, h12, hn1, hn2⟩ := orthoFrame_props hn hr_sq
  exact perim_case_C_zero_frame hθ hsin hn d hr_sq he₁ he₂ h12 hn1 hn2 hC0 hne hfin

/-- Perimeter case 3 (opaque frame): tilted plane with `0 < n 0 ^ 2 + n 1 ^ 2` and `C ≠ 0`. -/
lemma perim_case_C_ne_zero_frame {θ : ℝ} {n e₁ e₂ : Space} (hn : ‖n‖ = 1) (d : ℝ)
    (hr_sq : 0 < n 0 ^ 2 + n 1 ^ 2)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (hn1 : inner ℝ n e₁ = 0) (hn2 : inner ℝ n e₂ = 0)
    (hC : HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ) ≠ 0)
    (hfin : Module.finrank ℝ (affineSpan ℝ (slice (KCone θ) (mkPlane n hn d))).direction = 2) :
    sectionPerimeter (KCone θ) (mkPlane n hn d) <
      ENNReal.ofReal (4 * √(aParam ^ 2 + HParam ^ 2)) := by
  have hbound := sectionPerimeter_le_zero_support_integral (KCone_compact θ) (KCone_convex θ)
    (fun x hx => KCone_neg_mem hx) hn d he₁ he₂ h12 hn1 hn2 hfin
  let φ0 := planeIso n e₁ e₂ 0 he₁ he₂ h12
  let T₀ := φ0 ⁻¹' (slice (KCone θ) (mkPlane n hn 0))
  have hT0_comp : IsCompact T₀ := by
    have hcl : IsClosed (slice (KCone θ) (mkPlane n hn 0)) :=
      (KCone_compact θ).isClosed.inter (mkPlane n hn 0).val.closed_of_finiteDimensional
    exact φ0.isometry.isClosedEmbedding.isCompact_preimage
      ((KCone_compact θ).of_isClosed_subset hcl Set.inter_subset_left)
  have hT0_ne : T₀.Nonempty := by
    have hφ00 : φ0 0 = 0 := by simp [φ0, planeIso_apply]
    refine ⟨0, ?_, ?_⟩
    · rw [hφ00]; exact ⟨0, by simp [C0], by ext i; fin_cases i <;> simp⟩
    · rw [SetLike.mem_coe, mem_mkPlane_iff, hφ00, inner_zero_right]
  set C := HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ)
  set R := √((aParam * n 0) ^ 2 + n 1 ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by
    have ha2 : 1 ≤ aParam ^ 2 := by unfold aParam; norm_num
    nlinarith [hr_sq, sq_nonneg (n 0), sq_nonneg (n 1)])
  have hR2 : R ^ 2 = (aParam * n 0) ^ 2 + n 1 ^ 2 := Real.sq_sqrt (by positivity)
  set c0 := aParam * n 0 / R
  set s0 := n 1 / R
  have hc0s0 : c0 ^ 2 + s0 ^ 2 = 1 := by
    simp only [c0, s0]; field_simp [hR_pos.ne']; linarith
  have hCabs_pos : 0 < |C| := abs_pos.mpr hC
  set ρ := R / |C|
  have hρ_pos : 0 < ρ := div_pos hR_pos hCabs_pos
  set t := 1 / (1 + ρ)
  have ht0 : 0 < t := div_pos zero_lt_one (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htρ : t * ρ = 1 - t := by simp only [t]; field_simp [(by linarith : (1 : ℝ) + ρ ≠ 0)]; ring
  set σ : ℝ := if 0 < C then 1 else -1
  have hσC : σ * C = |C| := by
    by_cases hCp : 0 < C
    · simp [σ, hCp, abs_of_pos hCp]
    · have hCn : C < 0 := lt_of_le_of_ne (not_lt.mp hCp) hC
      simp [σ, hCp, abs_of_neg hCn]
  have hσ2 : σ ^ 2 = 1 := by by_cases hCp : 0 < C <;> simp [σ, hCp]
  have hRC : R / C = σ * ρ := by
    simp only [ρ]
    rw [div_eq_iff hC, show σ * (R / |C|) * C = (σ * C) * (R / |C|) by ring,
      hσC, mul_div_cancel₀ R hCabs_pos.ne']
  let p_eq : Space := coneMap θ (vec3 (-s0) c0 0)
  let q_hat : Space := t • coneMap θ (vec3 c0 s0 (-σ * ρ))
  have hnp : inner ℝ n p_eq = 0 := by
    simp only [p_eq, coneMap_apply, inner_space_eq, vec3_zero, vec3_one, vec3_two, c0, s0]; ring
  have hnq : inner ℝ n q_hat = 0 := by
    rw [inner_smul_right]
    have h1 : inner ℝ n (coneMap θ (vec3 c0 s0 (-σ * ρ))) = R - C * (σ * ρ) := by
      have h2 : inner ℝ n (coneMap θ (vec3 c0 s0 (-σ * ρ))) =
          aParam * n 0 * c0 + n 1 * s0 + C * (-σ * ρ) := by
        simp only [C, coneMap_apply, inner_space_eq, vec3_zero, vec3_one, vec3_two]; ring
      have h3 : aParam * n 0 * c0 + n 1 * s0 = R := by
        simp only [c0, s0]; field_simp [hR_pos.ne']; linarith
      linarith
    have h4 : C * (σ * ρ) = R := by rw [← hRC]; exact mul_div_cancel₀ R hC
    rw [h1, h4, sub_self, mul_zero]
  let pull : Space → Plane2 := fun v => vec2 (inner ℝ e₁ v) (inner ℝ e₂ v)
  let p2 : Plane2 := pull p_eq
  let q2 : Plane2 := pull q_hat
  have hφ0_p : φ0 p2 = p_eq := planeIso_zero_pull hn he₁ he₂ h12 hn1 hn2 hnp
  have hφ0_q : φ0 q2 = q_hat := planeIso_zero_pull hn he₁ he₂ h12 hn1 hn2 hnq
  have hnorm_p_le : ‖p2‖ ≤ aParam := by
    have h1 : ‖p2‖ = ‖p_eq‖ := by
      have := φ0.isometry.dist_eq p2 0
      rw [dist_zero_right, dist_eq_norm, hφ0_p, show φ0 0 = 0 by simp [φ0, planeIso_apply],
        sub_zero] at this
      exact this.symm
    rw [h1, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [p_eq, coneMap_apply, vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs,
      mul_zero, add_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine Real.sqrt_le_iff.mpr ⟨aParam_pos.le, ?_⟩
    have ha2 : 1 ≤ aParam ^ 2 := by unfold aParam; norm_num
    nlinarith only [hc0s0, sq_nonneg c0, ha2]
  have hnorm_q_le : ‖q2‖ ≤ t * aParam + (1 - t) * HParam := by
    have h1 : ‖q2‖ = ‖q_hat‖ := by
      have := φ0.isometry.dist_eq q2 0
      rw [dist_zero_right, dist_eq_norm, hφ0_q, show φ0 0 = 0 by simp [φ0, planeIso_apply],
        sub_zero] at this
      exact this.symm
    rw [h1]
    have hsplit : coneMap θ (vec3 c0 s0 (-σ * ρ)) =
        vec3 (aParam * c0) s0 0 + (-σ * ρ) • vec3 0 (HParam * Real.cos θ) (-HParam * Real.sin θ) := by
      ext i; fin_cases i <;> simp [coneMap_apply] <;> ring
    have hna : ‖vec3 (aParam * c0) s0 0‖ ≤ aParam := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs, abs_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      refine Real.sqrt_le_iff.mpr ⟨aParam_pos.le, ?_⟩
      have ha2 : 1 ≤ aParam ^ 2 := by unfold aParam; norm_num
      nlinarith only [hc0s0, sq_nonneg s0, ha2]
    have hnb : ‖(-σ * ρ) • vec3 0 (HParam * Real.cos θ) (-HParam * Real.sin θ)‖ = ρ * HParam := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
      have hσabs : |σ| = 1 := by by_cases hCp : 0 < C <;> simp [σ, hCp]
      rw [hσabs, one_mul, abs_of_pos hρ_pos]
      congr 1
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs, abs_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      have hcs : (HParam * Real.cos θ) ^ 2 + (-HParam * Real.sin θ) ^ 2 = HParam ^ 2 := by
        linear_combination HParam ^ 2 * Real.cos_sq_add_sin_sq θ
      rw [hcs, Real.sqrt_sq HParam_pos.le]
    calc ‖q_hat‖ = t * ‖coneMap θ (vec3 c0 s0 (-σ * ρ))‖ := by
          simp only [q_hat, norm_smul, Real.norm_of_nonneg ht0.le]
      _ ≤ t * (‖vec3 (aParam * c0) s0 0‖ +
            ‖(-σ * ρ) • vec3 0 (HParam * Real.cos θ) (-HParam * Real.sin θ)‖) := by
          rw [hsplit]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) ht0.le
      _ ≤ t * (aParam + ρ * HParam) := by rw [hnb]; nlinarith only [hna, ht0]
      _ = t * aParam + (1 - t) * HParam := by rw [mul_add, ← mul_assoc, htρ]
  -- Parameterize every point p ∈ T₀ as s_perp • p2 + τ • q2 with |τ| ≤ 1 and |s_perp| ≤ sFn t √(1 - |τ|)
  have hparam : ∀ p ∈ T₀, ∃ s_perp τ : ℝ, |τ| ≤ 1 ∧ |s_perp| ≤ sFn t √(1 - |τ|) ∧
      p = s_perp • p2 + τ • q2 := by
    intro p hp
    rcases hp.1 with ⟨u, hu, hcu⟩
    have hmem0 : inner ℝ n (coneMap θ u) = 0 := by
      rw [hcu]; exact (mem_mkPlane_iff n hn 0 _).mp hp.2
    set x_par := c0 * u 0 + s0 * u 1
    set s_perp := -s0 * u 0 + c0 * u 1
    have hu2_eq : u 2 = -σ * ρ * x_par := by
      have h1 : inner ℝ n (coneMap θ u) = R * x_par + C * u 2 := by
        have h2 : inner ℝ n (coneMap θ u) = aParam * n 0 * u 0 + n 1 * u 1 + C * u 2 := by
          simp only [C, coneMap_apply, inner_space_eq, vec3_zero, vec3_one, vec3_two]; ring
        have h3 : R * x_par = aParam * n 0 * u 0 + n 1 * u 1 := by
          simp only [x_par, c0, s0]; field_simp [hR_pos.ne']
        linarith
      have h4 : C * u 2 = -R * x_par := by linarith
      have h5 : u 2 = -(R / C) * x_par := by
        have := congrArg (fun z => z / C) h4
        rw [mul_div_cancel_left₀ _ hC] at this
        rw [this]; ring
      rw [h5, hRC]; ring
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = x_par ^ 2 + s_perp ^ 2 := by
      have h1 : (c0 * u 0 + s0 * u 1) ^ 2 + (-s0 * u 0 + c0 * u 1) ^ 2 =
          (c0 ^ 2 + s0 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
      rw [hc0s0, one_mul] at h1; exact h1.symm
    have hu2_abs : |u 2| = ρ * |x_par| := by
      rw [hu2_eq, abs_mul, abs_mul, abs_neg, abs_of_pos hρ_pos]
      have hσabs : |σ| = 1 := by by_cases hCp : 0 < C <;> simp [σ, hCp]
      rw [hσabs, one_mul]
    have hineq : √(x_par ^ 2 + s_perp ^ 2) + ρ * |x_par| ≤ 1 := by
      rw [← hu_sq, ← hu2_abs]; exact hu
    set τ := (1 + ρ) * x_par
    have hτ_le : |τ| ≤ 1 := by
      have h1 : |x_par| ≤ √(x_par ^ 2 + s_perp ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg s_perp])
      rw [show τ = (1 + ρ) * x_par from rfl, abs_mul, abs_of_pos (by linarith only [hρ_pos])]
      linarith only [h1, hineq]
    have hxpar_eq : x_par = t * τ := by
      simp only [t, τ]; field_simp [(by linarith only [hρ_pos] : (1 : ℝ) + ρ ≠ 0)]
    have hs_le : |s_perp| ≤ sFn t √(1 - |τ|) := by
      have hrad1 : 0 ≤ 1 - |τ| := by linarith only [hτ_le]
      have hw2 : √(1 - |τ|) ^ 2 = 1 - |τ| := Real.sq_sqrt hrad1
      have hrhs_nn : 0 ≤ 1 - (1 - t) * |τ| := by nlinarith only [ht0, ht1, hτ_le, abs_nonneg τ]
      have hsq1 : (t * τ) ^ 2 + s_perp ^ 2 ≤ (1 - (1 - t) * |τ|) ^ 2 := by
        have h1 : √((t * τ) ^ 2 + s_perp ^ 2) ≤ 1 - (1 - t) * |τ| := by
          have h2 : ρ * |x_par| = (1 - t) * |τ| := by
            rw [hxpar_eq, abs_mul, abs_of_pos ht0, ← mul_assoc, mul_comm ρ t, htρ]
          rw [h2, hxpar_eq] at hineq
          linarith only [hineq]
        exact (Real.sqrt_le_iff.mp h1).2
      have hsq2 : s_perp ^ 2 ≤ (1 - |τ|) * (2 * t - (2 * t - 1) * (1 - |τ|)) := by
        have hτ2 : |τ| ^ 2 = τ ^ 2 := sq_abs τ
        have hid : (1 - |τ|) * (2 * t - (2 * t - 1) * (1 - |τ|)) =
            (1 - (1 - t) * |τ|) ^ 2 - t ^ 2 * |τ| ^ 2 := by ring
        have hmul : (t * τ) ^ 2 = t ^ 2 * |τ| ^ 2 := by rw [mul_pow, hτ2]
        rw [hid]; linarith only [hsq1, hmul]
      have hsFn_sq : sFn t √(1 - |τ|) ^ 2 = (1 - |τ|) * (2 * t - (2 * t - 1) * (1 - |τ|)) := by
        unfold sFn
        rw [mul_pow, hw2, Real.sq_sqrt (by nlinarith only [ht0, ht1, hτ_le, abs_nonneg τ])]
      have hsFn_nn : 0 ≤ sFn t √(1 - |τ|) := by
        unfold sFn; positivity
      have habs_sq : |s_perp| ^ 2 ≤ sFn t √(1 - |τ|) ^ 2 := by rw [sq_abs, hsFn_sq]; exact hsq2
      nlinarith only [habs_sq, abs_nonneg s_perp, hsFn_nn]
    have hφ_eq : φ0 (s_perp • p2 + τ • q2) = φ0 p := by
      have hlin : φ0 (s_perp • p2 + τ • q2) = s_perp • p_eq + τ • q_hat := by
        have h1 : φ0 (s_perp • p2 + τ • q2) = s_perp • φ0 p2 + τ • φ0 q2 := by
          ext i; simp only [φ0, planeIso_apply, zero_smul, zero_add, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]; ring
        rw [h1, hφ0_p, hφ0_q]
      rw [hlin, ← hcu]
      have hu0_eq : u 0 = x_par * c0 - s_perp * s0 := by
        have h1 : (c0 * u 0 + s0 * u 1) * c0 - (-s0 * u 0 + c0 * u 1) * s0 =
            (c0 ^ 2 + s0 ^ 2) * u 0 := by ring
        rw [hc0s0, one_mul] at h1; exact h1.symm
      have hu1_eq : u 1 = x_par * s0 + s_perp * c0 := by
        have h1 : (c0 * u 0 + s0 * u 1) * s0 + (-s0 * u 0 + c0 * u 1) * c0 =
            (c0 ^ 2 + s0 ^ 2) * u 1 := by ring
        rw [hc0s0, one_mul] at h1; exact h1.symm
      have hτt : τ * t = x_par := by rw [hxpar_eq]; ring
      ext i; fin_cases i
      · simp [p_eq, q_hat, coneMap_apply]; rw [hu0_eq, ← hτt]; ring
      · simp [p_eq, q_hat, coneMap_apply]; rw [hu1_eq, hu2_eq, ← hτt]; ring
      · simp [p_eq, q_hat, coneMap_apply]; rw [hu2_eq, ← hτt]; ring
    exact ⟨s_perp, τ, hτ_le, hs_le, (φ0.isometry.injective hφ_eq).symm⟩
  -- Define the 4 smooth arcs using sFn t and sDeriv t!
  let γ : Fin 4 → ℝ → Plane2 := ![
    fun u => sFn t u • p2 + (1 - u ^ 2) • q2,
    fun u => sFn t (1 - u) • p2 - (1 - (1 - u) ^ 2) • q2,
    fun u => (-sFn t u) • p2 - (1 - u ^ 2) • q2,
    fun u => (-sFn t (1 - u)) • p2 + (1 - (1 - u) ^ 2) • q2]
  let γ' : Fin 4 → ℝ → Plane2 := ![
    fun u => sDeriv t u • p2 - (2 * u) • q2,
    fun u => (-sDeriv t (1 - u)) • p2 - (2 * (1 - u)) • q2,
    fun u => (-sDeriv t u) • p2 + (2 * u) • q2,
    fun u => sDeriv t (1 - u) • p2 + (2 * (1 - u)) • q2]
  have hderiv : ∀ j : Fin 4, ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (γ j) (γ' j u) u := by
    intro j u hu
    have hs1 : HasDerivAt (sFn t) (sDeriv t u) u := hasDerivAt_sFn ht0 ht1.le hu.1 hu.2
    have h1u_in : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1u : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hs1u : HasDerivAt (fun x : ℝ => sFn t (1 - x)) (-sDeriv t (1 - u)) u :=
      ((hasDerivAt_sFn ht0 ht1.le h1u_in.1 h1u_in.2).comp u h1u).congr_deriv (by ring)
    have hq1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * u)) u := by
      have := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
      exact this.congr_deriv (by ring)
    have hq1u : HasDerivAt (fun x : ℝ => 1 - (1 - x) ^ 2) (2 * (1 - u)) u := by
      have := (hasDerivAt_const u (1 : ℝ)).sub ((h1u.pow 2))
      exact this.congr_deriv (by ring)
    fin_cases j
    · have h := (hs1.smul_const p2).add (hq1.smul_const q2)
      exact h.congr_deriv (by simp [γ', sub_eq_add_neg])
    · have h := (hs1u.smul_const p2).sub (hq1u.smul_const q2)
      exact h.congr_deriv (by simp [γ'])
    · have h := (hs1.neg.smul_const p2).sub (hq1.smul_const q2)
      exact h.congr_deriv (by simp [γ'])
    · have h := (hs1u.neg.smul_const p2).add (hq1u.smul_const q2)
      exact h.congr_deriv (by simp [γ'])
  have hsd_cont : ContinuousOn (sDeriv t) (Icc 0 1) := by
    unfold sDeriv
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro u hu; exact (Real.sqrt_pos.mpr (sRad_pos ht0 ht1.le hu.1 hu.2)).ne'
  have hcont' : ∀ j : Fin 4, ContinuousOn (γ' j) (Icc 0 1) := by
    have h1u_maps : MapsTo (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsd1u : ContinuousOn (fun x => sDeriv t (1 - x)) (Icc 0 1) :=
      hsd_cont.comp (by fun_prop) h1u_maps
    intro j; fin_cases j
    · exact (hsd_cont.smul continuousOn_const).sub ((by fun_prop : ContinuousOn (fun u : ℝ => 2 * u) (Icc 0 1)).smul continuousOn_const)
    · exact (hsd1u.neg.smul continuousOn_const).sub ((by fun_prop : ContinuousOn (fun u : ℝ => 2 * (1 - u)) (Icc 0 1)).smul continuousOn_const)
    · exact (hsd_cont.neg.smul continuousOn_const).add ((by fun_prop : ContinuousOn (fun u : ℝ => 2 * u) (Icc 0 1)).smul continuousOn_const)
    · exact (hsd1u.smul continuousOn_const).add ((by fun_prop : ContinuousOn (fun u : ℝ => 2 * (1 - u)) (Icc 0 1)).smul continuousOn_const)
  have hs0_val : sFn t 0 = 0 := by simp [sFn]
  have hs1_val : sFn t 1 = 1 := by simp [sFn]
  have hloop0 : γ 0 1 = γ 1 0 := by simp [γ, hs1_val]
  have hloop1 : γ 1 1 = γ 2 0 := by simp [γ, hs0_val]
  have hloop2 : γ 2 1 = γ 3 0 := by simp [γ, hs1_val]
  have hloop3 : γ 3 1 = γ 0 0 := by simp [γ, hs0_val]
  have hdom : ∀ p ∈ T₀, ∀ u : Plane2, ‖u‖ = 1 →
      ∃ (j : Fin 4) (w : ℝ), w ∈ Icc 0 1 ∧ inner ℝ u p ≤ inner ℝ u (γ j w) := by
    intro p hp u _
    obtain ⟨s_perp, τ, hτ_le, hs_le, rfl⟩ := hparam p hp
    set w := √(1 - |τ|)
    have hw_in : w ∈ Icc (0 : ℝ) 1 := by
      refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [abs_nonneg τ]⟩⟩
    have h1w_in : 1 - w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw_in.2], by linarith [hw_in.1]⟩
    have hw2 : 1 - w ^ 2 = |τ| := by
      rw [Real.sq_sqrt (by linarith)]; ring
    by_cases hp_sign : 0 ≤ inner ℝ u p2 <;> by_cases hτ0 : 0 ≤ τ
    · refine ⟨0, w, hw_in, ?_⟩
      simp only [γ, Matrix.cons_val_zero, inner_add_right, inner_smul_right, hw2, abs_of_nonneg hτ0]
      have : s_perp ≤ sFn t w := le_trans (le_abs_self s_perp) hs_le
      nlinarith only [this, hp_sign]
    · push Not at hτ0
      refine ⟨1, 1 - w, h1w_in, ?_⟩
      simp only [γ, Matrix.cons_val_one, Matrix.cons_val_zero, sub_sub_cancel,
        inner_sub_right, inner_add_right, inner_smul_right, hw2, abs_of_neg hτ0]
      have : s_perp ≤ sFn t w := le_trans (le_abs_self s_perp) hs_le
      nlinarith only [this, hp_sign]
    · push Not at hp_sign
      refine ⟨3, 1 - w, h1w_in, ?_⟩
      simp only [γ, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        sub_sub_cancel, inner_add_right, inner_smul_right, hw2, abs_of_nonneg hτ0]
      have : -sFn t w ≤ s_perp := by linarith only [(abs_le.mp hs_le).1]
      nlinarith only [this, hp_sign]
    · push Not at hp_sign hτ0
      refine ⟨2, w, hw_in, ?_⟩
      simp only [γ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        inner_sub_right, inner_add_right, inner_smul_right, hw2, abs_of_neg hτ0]
      have : -sFn t w ≤ s_perp := by linarith only [(abs_le.mp hs_le).1]
      nlinarith only [this, hp_sign]
  have hsup := support_integral_le_four_arcs hT0_comp hT0_ne γ γ' hderiv hcont'
    hloop0 hloop1 hloop2 hloop3 hdom
  -- Reverse Arc 1 and Arc 3, pair opposite signs using √(X - Y) + √(X + Y) ≤ 2 √X, apply perim_integral_lt!
  have hrev1 : ∫ u in (0 : ℝ)..1, ‖γ' 1 u‖ =
      ∫ u in (0 : ℝ)..1, ‖(-sDeriv t u) • p2 - (2 * u) • q2‖ := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun u => ‖(-sDeriv t u) • p2 - (2 * u) • q2‖) (1 : ℝ)
    simpa [γ'] using h
  have hrev3 : ∫ u in (0 : ℝ)..1, ‖γ' 3 u‖ =
      ∫ u in (0 : ℝ)..1, ‖sDeriv t u • p2 + (2 * u) • q2‖ := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun u => ‖sDeriv t u • p2 + (2 * u) • q2‖) (1 : ℝ)
    simpa [γ'] using h
  have hnorm2_eq : ∀ u : ℝ, ‖γ' 2 u‖ = ‖sDeriv t u • p2 - (2 * u) • q2‖ := by
    intro u; simp only [γ', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← norm_neg]; congr 1; simp [neg_smul]; abel
  have hnorm1_eq : ∀ u : ℝ, ‖(-sDeriv t u) • p2 - (2 * u) • q2‖ = ‖sDeriv t u • p2 + (2 * u) • q2‖ := by
    intro u; rw [← norm_neg]; congr 1; simp [neg_smul]; abel
  have hsum_eq : ∑ j : Fin 4, ∫ u in (0 : ℝ)..1, ‖γ' j u‖ =
      2 * ((∫ u in (0 : ℝ)..1, ‖sDeriv t u • p2 - (2 * u) • q2‖) +
        (∫ u in (0 : ℝ)..1, ‖sDeriv t u • p2 + (2 * u) • q2‖)) := by
    rw [Fin.sum_univ_four, hrev1, hrev3]
    simp_rw [hnorm2_eq, hnorm1_eq]
    change (∫ u in (0 : ℝ)..1, ‖sDeriv t u • p2 - (2 * u) • q2‖) +
        (∫ u in (0 : ℝ)..1, ‖sDeriv t u • p2 + (2 * u) • q2‖) +
        (∫ u in (0 : ℝ)..1, ‖sDeriv t u • p2 - (2 * u) • q2‖) +
        (∫ u in (0 : ℝ)..1, ‖sDeriv t u • p2 + (2 * u) • q2‖) = _
    ring
  set q := t * aParam + (1 - t) * HParam
  have hpair_pt : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖sDeriv t u • p2 - (2 * u) • q2‖ + ‖sDeriv t u • p2 + (2 * u) • q2‖ ≤
        2 * √(sDeriv t u ^ 2 * aParam ^ 2 + (2 * u) ^ 2 * q ^ 2) := by
    intro u _
    have h1 : ‖sDeriv t u • p2 - (2 * u) • q2‖ =
        √((sDeriv t u ^ 2 * ‖p2‖ ^ 2 + (2 * u) ^ 2 * ‖q2‖ ^ 2) -
          2 * sDeriv t u * (2 * u) * inner ℝ p2 q2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      congr 1; ring
    have h2 : ‖sDeriv t u • p2 + (2 * u) • q2‖ =
        √((sDeriv t u ^ 2 * ‖p2‖ ^ 2 + (2 * u) ^ 2 * ‖q2‖ ^ 2) +
          2 * sDeriv t u * (2 * u) * inner ℝ p2 q2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      congr 1; ring
    have hcs : ‖sDeriv t u • p2 - (2 * u) • q2‖ + ‖sDeriv t u • p2 + (2 * u) • q2‖ ≤
        2 * √(sDeriv t u ^ 2 * ‖p2‖ ^ 2 + (2 * u) ^ 2 * ‖q2‖ ^ 2) := by
      rw [h1, h2]
      exact sqrt_sub_add_sqrt_add_le
        (by have := sq_nonneg ‖sDeriv t u • p2 - (2 * u) • q2‖; rw [norm_sub_sq_real, norm_smul,
              norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
              inner_smul_left, inner_smul_right, RCLike.conj_to_real] at this; linarith)
        (by have := sq_nonneg ‖sDeriv t u • p2 + (2 * u) • q2‖; rw [norm_add_sq_real, norm_smul,
              norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
              inner_smul_left, inner_smul_right, RCLike.conj_to_real] at this; linarith)
    have hp2 : ‖p2‖ ^ 2 ≤ aParam ^ 2 := sq_le_sq' (by linarith [norm_nonneg p2, aParam_pos]) hnorm_p_le
    have hq2 : ‖q2‖ ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith [norm_nonneg q2, ht0, ht1, aParam_pos, HParam_pos]) hnorm_q_le
    have hrad_le : √(sDeriv t u ^ 2 * ‖p2‖ ^ 2 + (2 * u) ^ 2 * ‖q2‖ ^ 2) ≤
        √(sDeriv t u ^ 2 * aParam ^ 2 + (2 * u) ^ 2 * q ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith only [hp2, hq2, sq_nonneg (sDeriv t u), sq_nonneg (2 * u)])
    linarith
  have hc_minus : IntervalIntegrable (fun u => ‖sDeriv t u • p2 - (2 * u) • q2‖) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
    exact ((hsd_cont.smul continuousOn_const).sub ((by fun_prop : ContinuousOn (fun u : ℝ => 2 * u) (Icc 0 1)).smul continuousOn_const)).norm
  have hc_plus : IntervalIntegrable (fun u => ‖sDeriv t u • p2 + (2 * u) • q2‖) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
    exact ((hsd_cont.smul continuousOn_const).add ((by fun_prop : ContinuousOn (fun u : ℝ => 2 * u) (Icc 0 1)).smul continuousOn_const)).norm
  have hc_rhs : IntervalIntegrable (fun u => 2 * √(sDeriv t u ^ 2 * aParam ^ 2 + (2 * u) ^ 2 * q ^ 2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num)]
    exact continuousOn_const.mul (ContinuousOn.sqrt (((hsd_cont.pow 2).mul continuousOn_const).add (by fun_prop)))
  have hpair_int : (∫ u in (0 : ℝ)..1, ‖sDeriv t u • p2 - (2 * u) • q2‖) +
      (∫ u in (0 : ℝ)..1, ‖sDeriv t u • p2 + (2 * u) • q2‖) ≤
      2 * ∫ u in (0 : ℝ)..1, √(sDeriv t u ^ 2 * aParam ^ 2 + (2 * u) ^ 2 * q ^ 2) := by
    rw [← intervalIntegral.integral_add hc_minus hc_plus, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num) (hc_minus.add hc_plus) hc_rhs hpair_pt
  have hkey := perim_integral_lt ht0 ht1.le
  have hlt : ∫ α in (0 : ℝ)..(2 * π), supportFn T₀ (unitVec2 α) <
      4 * √(aParam ^ 2 + HParam ^ 2) := by
    change ∫ α in (0 : ℝ)..(2 * π), supportFn T₀ (unitVec2 α) < _
    have hkey' : ∫ u in (0 : ℝ)..1, √(sDeriv t u ^ 2 * aParam ^ 2 + (2 * u) ^ 2 * q ^ 2) <
        √(aParam ^ 2 + HParam ^ 2) := by
      simpa only [aParam, HParam, q] using hkey
    linarith
  have hpos : 0 < 4 * √(aParam ^ 2 + HParam ^ 2) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith [pow_pos aParam_pos 2, sq_nonneg HParam]))
  exact lt_of_le_of_lt hbound ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt)

/-- Perimeter case 3: tilted plane with `0 < n 0 ^ 2 + n 1 ^ 2` and `C ≠ 0`, wrapper. -/
lemma perim_case_C_ne_zero {θ : ℝ} {n : Space} (hn : ‖n‖ = 1) (d : ℝ)
    (hr_sq : 0 < n 0 ^ 2 + n 1 ^ 2)
    (hC : HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ) ≠ 0)
    (hfin : Module.finrank ℝ (affineSpan ℝ (slice (KCone θ) (mkPlane n hn d))).direction = 2) :
    sectionPerimeter (KCone θ) (mkPlane n hn d) <
      ENNReal.ofReal (4 * √(aParam ^ 2 + HParam ^ 2)) := by
  obtain ⟨he₁, he₂, h12, hn1, hn2⟩ := orthoFrame_props hn hr_sq
  exact perim_case_C_ne_zero_frame hn d hr_sq he₁ he₂ h12 hn1 hn2 hC hfin

/-- Unique maximum perimeter of `KCone θ` is achieved at `planeQ θ` for all `θ ∈ (0, π/2]`. -/
lemma KCone_uniqueMax_perimeter {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) (hsin : Real.sin θ ≠ 0) :
    UniqueMax (sectionPerimeter (KCone θ)) (planeQ θ) := by
  intro H hHne
  rw [sectionPerimeter_KCone_planeQ hsin]
  by_cases hfin : Module.finrank ℝ (affineSpan ℝ (slice (KCone θ) H)).direction = 2
  · obtain ⟨n, hn, d, rfl⟩ := plane_exists_normal H
    by_cases hhr : n 0 = 0 ∧ n 1 = 0
    · exact perim_case_horiz hsin hn d hhr.1 hhr.2 hfin
    · have hr_sq : 0 < n 0 ^ 2 + n 1 ^ 2 := by
        by_contra hle; push Not at hle
        exact hhr ⟨by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)],
                   by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]⟩
      by_cases hC0 : HParam * (n 1 * Real.cos θ - n 2 * Real.sin θ) = 0
      · exact perim_case_C_zero hθ hsin hn d hr_sq hC0 hHne hfin
      · exact perim_case_C_ne_zero hn d hr_sq hC0 hfin
  · rw [sectionPerimeter_eq_of_finrank_ne_two hfin]
    exact ediam_slice_KCone_lt θ H

-- ============================================================================
-- SECTION 6: THE θ = 0 CASE (FLAT OCTAHEDRON `KOct`) AND FINAL SOLUTION
-- ============================================================================

/-- Product-set bridge for `euclideanHausdorffMeasure_two_affine_image`. -/
lemma euclideanHausdorffMeasure_two_affine_prod (v₀ : Space) (f : Plane2 →ₗ[ℝ] Space)
    (s : Set (ℝ × ℝ)) :
    μHE[2] ((fun p : ℝ × ℝ => v₀ + f (vec2 p.1 p.2)) '' s) =
      ENNReal.ofReal f.normDet * volume s := by
  have h : (fun p : ℝ × ℝ => v₀ + f (vec2 p.1 p.2)) '' s =
      (fun q : Plane2 => v₀ + f q) '' (plane2EquivProd ⁻¹' s) := by
    ext x; constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      refine ⟨vec2 a b, ?_, rfl⟩
      simpa [plane2EquivProd] using hab
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(q 0, q 1), hq, ?_⟩
      dsimp only; congr 2; ext i; fin_cases i <;> rfl
  rw [h, euclideanHausdorffMeasure_two_affine_image, volume_plane2_preimage]

/-- Exact volume of the unit diamond `{(x, y) | |x| + |y| ≤ 1}` in `ℝ × ℝ` is `2`. -/
lemma volume_diamond_eq :
    volume {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1} = ENNReal.ofReal 2 := by
  let D : Set (ℝ × ℝ) := {p | |p.1| + |p.2| ≤ 1}
  have hDcl : IsClosed D := isClosed_le (continuous_fst.abs.add continuous_snd.abs) continuous_const
  rw [Measure.volume_eq_prod, Measure.prod_apply hDcl.measurableSet]
  have hinner : ∀ s : ℝ, volume (Prod.mk s ⁻¹' D) =
      if |s| ≤ 1 then ENNReal.ofReal (2 * (1 - |s|)) else 0 := by
    intro s
    by_cases hs : |s| ≤ 1
    · rw [if_pos hs]
      have hset : Prod.mk s ⁻¹' D = Icc (-(1 - |s|)) (1 - |s|) := by
        ext w; simp only [mem_preimage, D, Set.mem_ofPred_eq, mem_Icc]
        constructor
        · intro h; exact ⟨by linarith [neg_le_abs w], by linarith [le_abs_self w]⟩
        · intro h; linarith [abs_le.mpr h]
      rw [hset, Real.volume_Icc]; congr 1; ring
    · rw [if_neg hs]
      have hemp : Prod.mk s ⁻¹' D = ∅ := by
        ext w; simp only [mem_preimage, D, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hs (by linarith [abs_nonneg w])
      rw [hemp, measure_empty]
  simp_rw [hinner]
  have hsplit : (∫⁻ s : ℝ, if |s| ≤ 1 then ENNReal.ofReal (2 * (1 - |s|)) else 0) =
      ∫⁻ s in Icc (-1 : ℝ) 1, ENNReal.ofReal (2 * (1 - |s|)) := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; ext s
    by_cases hs : |s| ≤ 1
    · have hmem : s ∈ Icc (-1 : ℝ) 1 := abs_le.mp hs
      simp [hs, hmem]
    · have hnmem : s ∉ Icc (-1 : ℝ) 1 := fun h => hs (abs_le.mpr h)
      simp [hs, hnmem]
  rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal
    (by exact (continuous_const.mul (continuous_const.sub continuous_abs)).integrableOn_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
      change 0 ≤ 2 * (1 - |s|)
      have : |s| ≤ 1 := abs_le.mpr hs; linarith)]
  have hint : ∫ s in Icc (-1 : ℝ) 1, (2 * (1 - |s|)) = 2 := by
    have h1 : ∫ s in Ioc (-1 : ℝ) 1, (2 * (1 - |s|)) = ∫ s in (-1 : ℝ)..1, (2 * (1 - |s|)) :=
      (intervalIntegral.integral_of_le (μ := volume) (by norm_num)).symm
    rw [setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm, h1]
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (f := fun s : ℝ => 2 * (1 - |s|))
      ((continuous_const.mul (continuous_const.sub continuous_abs)).intervalIntegrable (-1) 0)
      ((continuous_const.mul (continuous_const.sub continuous_abs)).intervalIntegrable 0 1)
    rw [← hsp]
    have hL : ∫ s in (-1 : ℝ)..0, 2 * (1 - |s|) = 1 := by
      have hcg : ∫ s in (-1 : ℝ)..0, 2 * (1 - |s|) = ∫ s in (-1 : ℝ)..0, (2 + 2 * s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by norm_num)] at hs; rw [abs_of_nonpos hs.2]; ring
      rw [hcg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => 2 * s + s ^ 2)
        (f' := fun s : ℝ => 2 + 2 * s) (a := -1) (b := 0)
        (fun s _ => by
          have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
          have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
          exact h1.add h2)
        ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      rw [hftc]; norm_num
    have hR : ∫ s in (0 : ℝ)..1, 2 * (1 - |s|) = 1 := by
      have hcg : ∫ s in (0 : ℝ)..1, 2 * (1 - |s|) = ∫ s in (0 : ℝ)..1, (2 - 2 * s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by norm_num)] at hs; rw [abs_of_nonneg hs.1]; ring
      rw [hcg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => 2 * s - s ^ 2)
        (f' := fun s : ℝ => 2 - 2 * s) (a := 0) (b := 1)
        (fun s _ => by
          have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
          have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
          exact h1.sub h2)
        ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      rw [hftc]; norm_num
    linarith
  rw [hint]

/-- Central-symmetry Steiner symmetrization bound in `ℝ × ℝ`: if `Sd` is compact convex and
    `(p - q) / 2 ∈ S0` for all `p, q ∈ Sd` with `S0` measurable convex, then `volume Sd ≤ volume S0`. -/
lemma volume_prod_shift_le {Sd S0 : Set (ℝ × ℝ)} (hSd_comp : IsCompact Sd)
    (hSd_conv : Convex ℝ Sd) (hS0_meas : MeasurableSet S0) (hS0_conv : Convex ℝ S0)
    (hmid : ∀ p ∈ Sd, ∀ q ∈ Sd, ((p.1 - q.1) / 2, (p.2 - q.2) / 2) ∈ S0) :
    volume Sd ≤ volume S0 := by
  rcases Sd.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨pMin, hpMin_mem, hpMin⟩ := hSd_comp.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨pMax, hpMax_mem, hpMax⟩ := hSd_comp.exists_isMaxOn hne continuous_snd.continuousOn
  set yMin := pMin.2
  set yMax := pMax.2
  have hle_y : yMin ≤ yMax := hpMin hpMax_mem
  by_cases heq : yMin = yMax
  · have hsub : Sd ⊆ Set.univ ×ˢ ({yMin} : Set ℝ) := fun p hp =>
      ⟨trivial, Set.mem_singleton_iff.mpr (le_antisymm (heq ▸ hpMax hp) (hpMin hp))⟩
    calc volume Sd ≤ volume (Set.univ ×ˢ ({yMin} : Set ℝ)) := measure_mono hsub
      _ = volume (Set.univ : Set ℝ) * volume ({yMin} : Set ℝ) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
      _ = 0 := by rw [Real.volume_singleton, mul_zero]
      _ ≤ volume S0 := bot_le
  have hlt_y : yMin < yMax := lt_of_le_of_ne hle_y heq
  set y0 := (yMin + yMax) / 2
  set h := (yMax - yMin) / 2
  have hh_pos : 0 < h := by simp only [h]; linarith
  let F : Set (ℝ × ℝ) → ℝ → Set ℝ := fun S y => {u | (u, y) ∈ S}
  have hvol_Sd : volume Sd = ∫⁻ y : ℝ, volume (F Sd y) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hSd_comp.isClosed.measurableSet]
    rfl
  have hvol_S0 : volume S0 = ∫⁻ y : ℝ, volume (F S0 y) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS0_meas]
    rfl
  have hmeas_F : Measurable (fun y : ℝ => volume (F Sd y)) :=
    measurable_measure_prodMk_right hSd_comp.isClosed.measurableSet
  have hmeas_F0 : Measurable (fun y : ℝ => volume (F S0 y)) :=
    measurable_measure_prodMk_right hS0_meas
  have hF_comp : ∀ y : ℝ, IsCompact (F Sd y) := by
    intro y
    have hcl : IsClosed (F Sd y) :=
      hSd_comp.isClosed.preimage (continuous_id.prodMk continuous_const)
    have hbd : Bornology.IsBounded (F Sd y) := by
      have hsub : F Sd y ⊆ Prod.fst '' Sd := fun u hu => ⟨(u, y), hu, rfl⟩
      exact (hSd_comp.image continuous_fst).isBounded.subset hsub
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hF_ne : ∀ y ∈ Icc yMin yMax, (F Sd y).Nonempty := by
    intro y hy
    set lam := (y - yMin) / (yMax - yMin)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith [hy.1]) (by linarith)
    have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hy.2])
    have hmem := hSd_conv hpMin_mem hpMax_mem (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
    refine ⟨(1 - lam) * pMin.1 + lam * pMax.1, ?_⟩
    have hy_eq : (1 - lam) * pMin.2 + lam * pMax.2 = y := by
      simp only [lam, yMin, yMax]; field_simp [(by linarith : pMax.2 - pMin.2 ≠ 0)]; ring
    have hpair : ((1 - lam) * pMin.1 + lam * pMax.1, y) = (1 - lam) • pMin + lam • pMax := by
      ext
      · simp [smul_eq_mul]
      · simp [smul_eq_mul, hy_eq]
    change ((1 - lam) * pMin.1 + lam * pMax.1, y) ∈ Sd
    rw [hpair]; exact hmem
  have hF0_conv : ∀ t : ℝ, Convex ℝ (F S0 t) := by
    intro t u hu v hv a b ha hb hab
    have h1 := hS0_conv hu hv ha hb hab
    have ht : a * t + b * t = t := by linear_combination t * hab
    simpa [F, Prod.smul_mk, smul_eq_mul, ht] using h1
  have hpt : ∀ t : ℝ, t ≠ -h → t ≠ h →
      volume (F Sd (y0 + t)) + volume (F Sd (y0 - t)) ≤ 2 * volume (F S0 t) := by
    intro t htn htp
    by_cases ht_in : t ∈ Ioo (-h) h
    · have hp_in : y0 + t ∈ Icc yMin yMax := ⟨by simp only [y0, h] at ht_in ⊢; linarith [ht_in.1],
        by simp only [y0, h] at ht_in ⊢; linarith [ht_in.2]⟩
      have hm_in : y0 - t ∈ Icc yMin yMax := ⟨by simp only [y0, h] at ht_in ⊢; linarith [ht_in.2],
        by simp only [y0, h] at ht_in ⊢; linarith [ht_in.1]⟩
      obtain ⟨aMin, haMin_mem, haMin⟩ := (hF_comp (y0 + t)).exists_isMinOn (hF_ne _ hp_in) continuousOn_id
      obtain ⟨aMax, haMax_mem, haMax⟩ := (hF_comp (y0 + t)).exists_isMaxOn (hF_ne _ hp_in) continuousOn_id
      obtain ⟨bMin, hbMin_mem, hbMin⟩ := (hF_comp (y0 - t)).exists_isMinOn (hF_ne _ hm_in) continuousOn_id
      obtain ⟨bMax, hbMax_mem, hbMax⟩ := (hF_comp (y0 - t)).exists_isMaxOn (hF_ne _ hm_in) continuousOn_id
      have hA_le : volume (F Sd (y0 + t)) ≤ ENNReal.ofReal (aMax - aMin) := by
        calc volume (F Sd (y0 + t)) ≤ volume (Icc aMin aMax) :=
              measure_mono fun u hu => ⟨haMin hu, haMax hu⟩
          _ = ENNReal.ofReal (aMax - aMin) := Real.volume_Icc
      have hB_le : volume (F Sd (y0 - t)) ≤ ENNReal.ofReal (bMax - bMin) := by
        calc volume (F Sd (y0 - t)) ≤ volume (Icc bMin bMax) :=
              measure_mono fun u hu => ⟨hbMin hu, hbMax hu⟩
          _ = ENNReal.ofReal (bMax - bMin) := Real.volume_Icc
      have hc1 : (aMin - bMax) / 2 ∈ F S0 t := by
        have h1 := hmid (aMin, y0 + t) haMin_mem (bMax, y0 - t) hbMax_mem
        have ht_eq : (y0 + t - (y0 - t)) / 2 = t := by ring
        simpa [F, ht_eq] using h1
      have hc2 : (aMax - bMin) / 2 ∈ F S0 t := by
        have h1 := hmid (aMax, y0 + t) haMax_mem (bMin, y0 - t) hbMin_mem
        have ht_eq : (y0 + t - (y0 - t)) / 2 = t := by ring
        simpa [F, ht_eq] using h1
      have hC_ge : ENNReal.ofReal (((aMax - aMin) + (bMax - bMin)) / 2) ≤ volume (F S0 t) := by
        have hsub : Icc ((aMin - bMax) / 2) ((aMax - bMin) / 2) ⊆ F S0 t :=
          (hF0_conv t).ordConnected.out hc1 hc2
        calc ENNReal.ofReal (((aMax - aMin) + (bMax - bMin)) / 2)
            = ENNReal.ofReal ((aMax - bMin) / 2 - (aMin - bMax) / 2) := by congr 1; ring
          _ = volume (Icc ((aMin - bMax) / 2) ((aMax - bMin) / 2)) := Real.volume_Icc.symm
          _ ≤ volume (F S0 t) := measure_mono hsub
      have ha_nn : 0 ≤ aMax - aMin := by
        have hle : aMin ≤ aMax := haMin haMax_mem; linarith
      have hb_nn : 0 ≤ bMax - bMin := by
        have hle : bMin ≤ bMax := hbMin hbMax_mem; linarith
      calc volume (F Sd (y0 + t)) + volume (F Sd (y0 - t))
          ≤ ENNReal.ofReal (aMax - aMin) + ENNReal.ofReal (bMax - bMin) := add_le_add hA_le hB_le
        _ = ENNReal.ofReal ((aMax - aMin) + (bMax - bMin)) := (ENNReal.ofReal_add ha_nn hb_nn).symm
        _ = ENNReal.ofReal (2 * (((aMax - aMin) + (bMax - bMin)) / 2)) := by congr 1; ring
        _ = 2 * ENNReal.ofReal (((aMax - aMin) + (bMax - bMin)) / 2) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ 2 * volume (F S0 t) := mul_le_mul_right hC_ge 2
    · have hout : t < -h ∨ h < t := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht_in
        rcases ht_in with h1 | h2
        · exact Or.inl (lt_of_le_of_ne h1 htn)
        · exact Or.inr (lt_of_le_of_ne h2 htp.symm)
      have hemp1 : F Sd (y0 + t) = ∅ := by
        ext u; simp only [F, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hu
        have hlo : yMin ≤ y0 + t := hpMin hu
        have hhi : y0 + t ≤ yMax := hpMax hu
        simp only [y0, h] at hout hlo hhi
        rcases hout with h1 | h2 <;> linarith
      have hemp2 : F Sd (y0 - t) = ∅ := by
        ext u; simp only [F, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hu
        have hlo : yMin ≤ y0 - t := hpMin hu
        have hhi : y0 - t ≤ yMax := hpMax hu
        simp only [y0, h] at hout hlo hhi
        rcases hout with h1 | h2 <;> linarith
      rw [hemp1, hemp2, measure_empty, add_zero]; exact bot_le
  have hae : ∀ᵐ t ∂volume, volume (F Sd (y0 + t)) + volume (F Sd (y0 - t)) ≤ 2 * volume (F S0 t) := by
    have hnull : volume ({-h, h} : Set ℝ) = 0 := by
      have : ({-h, h} : Set ℝ) = {-h} ∪ {h} := rfl
      rw [this]
      exact measure_union_null Real.volume_singleton Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at ht
    exact hpt t ht.1 ht.2
  have hint1 : ∫⁻ t : ℝ, volume (F Sd (y0 + t)) = volume Sd := by
    rw [hvol_Sd]; exact lintegral_add_left_eq_self (fun y => volume (F Sd y)) y0
  have hint2 : ∫⁻ t : ℝ, volume (F Sd (y0 - t)) = volume Sd := by
    rw [hvol_Sd]; exact lintegral_sub_left_eq_self (fun y => volume (F Sd y)) y0
  have h2le : 2 * volume Sd ≤ 2 * volume S0 := by
    calc 2 * volume Sd = volume Sd + volume Sd := two_mul _
      _ = (∫⁻ t : ℝ, volume (F Sd (y0 + t))) + ∫⁻ t : ℝ, volume (F Sd (y0 - t)) := by rw [hint1, hint2]
      _ = ∫⁻ t : ℝ, (volume (F Sd (y0 + t)) + volume (F Sd (y0 - t))) :=
          (lintegral_add_left (hmeas_F.comp (measurable_const.add measurable_id)) _).symm
      _ ≤ ∫⁻ t : ℝ, (2 * volume (F S0 t)) := lintegral_mono_ae hae
      _ = 2 * ∫⁻ t : ℝ, volume (F S0 t) := lintegral_const_mul 2 hmeas_F0
      _ = 2 * volume S0 := by rw [hvol_S0]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2le

/-- Flat octahedron `KOct = {(x, y, z) | |x| + |y| + 20 * |z| ≤ 1}` for the `θ = 0` case. -/
def KOct : Set Space := {x | |x 0| + |x 1| + 20 * |x 2| ≤ 1}

lemma KOct_norm_le_one {x : Space} (hx : x ∈ KOct) : ‖x‖ ≤ 1 := by
  change |x 0| + |x 1| + 20 * |x 2| ≤ 1 at hx
  have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_sq_space]
    have h0 : x 0 ^ 2 = |x 0| ^ 2 := (sq_abs _).symm
    have h1 : x 1 ^ 2 = |x 1| ^ 2 := (sq_abs _).symm
    have h2 : x 2 ^ 2 = |x 2| ^ 2 := (sq_abs _).symm
    rw [h0, h1, h2]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  nlinarith [norm_nonneg x]

lemma KOct_compact : IsCompact KOct := by
  have hcl : IsClosed KOct := by
    have h0 : Continuous (fun x : Space => x 0) := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun x : Space => x 1) := PiLp.continuous_apply 2 _ 1
    have h2 : Continuous (fun x : Space => x 2) := PiLp.continuous_apply 2 _ 2
    exact isClosed_le ((h0.abs.add h1.abs).add (continuous_const.mul h2.abs)) continuous_const
  have hbd : Bornology.IsBounded KOct := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨1, fun x hx => by rw [Metric.mem_closedBall, dist_zero_right]; exact KOct_norm_le_one hx⟩
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

lemma KOct_convex : Convex ℝ KOct := by
  intro x hx y hy a b ha hb hab
  change |a * x 0 + b * y 0| + |a * x 1 + b * y 1| + 20 * |a * x 2 + b * y 2| ≤ 1
  change |x 0| + |x 1| + 20 * |x 2| ≤ 1 at hx
  change |y 0| + |y 1| + 20 * |y 2| ≤ 1 at hy
  have h0 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| := by
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| := by
    calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : |a * x 2 + b * y 2| ≤ a * |x 2| + b * |y 2| := by
    calc |a * x 2 + b * y 2| ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
      _ = a * |x 2| + b * |y 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith

lemma KOct_interior_nonempty : (interior KOct).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 40), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  change |x 0| + |x 1| + 20 * |x 2| ≤ 1
  have hle : ∀ i : Fin 3, |x i| ≤ ‖x‖ := fun i => by
    have := PiLp.norm_apply_le x i
    simpa [Real.norm_eq_abs] using this
  linarith [hle 0, hle 1, hle 2]

lemma KOct_neg_mem {x : Space} (hx : x ∈ KOct) : -x ∈ KOct := by
  change |-x 0| + |-x 1| + 20 * |-x 2| ≤ 1
  simpa [KOct, abs_neg] using hx

lemma atAngle_planeP_planeP : AtAngle planeP planeP 0 := by
  apply atAngle_mkPlane normalP normalP norm_normalP norm_normalP 0 0 0
  rw [real_inner_self_eq_norm_sq, norm_normalP, one_pow, abs_one, Real.cos_zero]

/-- Exact Euclidean area of `KOct ∩ planeP` is `2`. -/
lemma area_KOct_planeP : μHE[2] (slice KOct planeP) = ENNReal.ofReal 2 := by
  let v1 : Space := vec3 1 0 0
  let v2 : Space := vec3 0 1 0
  let E : Set (ℝ × ℝ) := {p | |p.1| + |p.2| ≤ 1}
  have himg : slice KOct planeP = (fun p : ℝ × ℝ => (0 : Space) + span2Map v1 v2 (vec2 p.1 p.2)) '' E := by
    ext x
    constructor
    · rintro ⟨hxK, hxP⟩
      have hx2 : x 2 = 0 := by simpa [planeP, mem_mkPlane_iff, normalP, inner_space_eq] using hxP
      refine ⟨(x 0, x 1), ?_, ?_⟩
      · change |x 0| + |x 1| ≤ 1
        change |x 0| + |x 1| + 20 * |x 2| ≤ 1 at hxK
        rw [hx2, abs_zero, mul_zero, add_zero] at hxK; exact hxK
      · ext i; fin_cases i <;> simp [span2Map, v1, v2, hx2]
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      refine ⟨?_, ?_⟩
      · change |a| + |b| ≤ 1 at hab
        change |(0 + span2Map v1 v2 (vec2 a b)) 0| + |(0 + span2Map v1 v2 (vec2 a b)) 1| +
          20 * |(0 + span2Map v1 v2 (vec2 a b)) 2| ≤ 1
        simp [span2Map, v1, v2]; exact hab
      · simp [planeP, mem_mkPlane_iff, normalP, inner_space_eq, span2Map, v1, v2]
  have hdet : (span2Map v1 v2).normDet = 1 := by
    rw [normDet_span2Map, norm_sq_space, norm_sq_space]
    simp [v1, v2, inner_space_eq]
  rw [himg, euclideanHausdorffMeasure_two_affine_prod, hdet, ENNReal.ofReal_one, one_mul,
    volume_diamond_eq]

/-- Exact perimeter of `KOct ∩ planeP` is `4 * √2`. -/
lemma sectionPerimeter_KOct_planeP :
    sectionPerimeter KOct planeP = ENNReal.ofReal (4 * √2) := by
  let e₁ : Space := vec3 1 0 0
  let e₂ : Space := vec3 0 1 0
  have he₁ : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [e₂]
  have h12 : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, inner_space_eq]
  have hn1 : inner ℝ normalP e₁ = 0 := by simp [normalP, e₁, inner_space_eq]
  have hn2 : inner ℝ normalP e₂ = 0 := by simp [normalP, e₂, inner_space_eq]
  let φ := planeIso normalP e₁ e₂ 0 he₁ he₂ h12
  let T := φ ⁻¹' (slice KOct planeP)
  have hT_eq : T = {p : Plane2 | |p 0| / 1 + |p 1| / 1 ≤ 1} := by
    ext p
    have hφp : φ p = vec3 (p 0) (p 1) 0 := by
      ext i; fin_cases i <;> simp [φ, planeIso_apply, e₁, e₂]
    have hmemP : inner ℝ normalP (φ p) = 0 := by
      rw [hφp, inner_space_eq, normalP]; simp
    change φ p ∈ KOct ∧ inner ℝ normalP (φ p) = 0 ↔ |p 0| / 1 + |p 1| / 1 ≤ 1
    rw [and_iff_left hmemP]
    simp [KOct, hφp]
  have hspan_top : affineSpan ℝ T = ⊤ := by
    rw [hT_eq]
    have h0 : (0 : Plane2) ∈ {p : Plane2 | |p 0| / 1 + |p 1| / 1 ≤ 1} := by simp
    have h1 : vec2 1 0 ∈ {p : Plane2 | |p 0| / 1 + |p 1| / 1 ≤ 1} := by simp
    have h2 : vec2 0 1 ∈ {p : Plane2 | |p 0| / 1 + |p 1| / 1 ≤ 1} := by simp
    have hdir : (affineSpan ℝ {p : Plane2 | |p 0| / 1 + |p 1| / 1 ≤ 1}).direction = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hv1 : vec2 1 0 ∈ (affineSpan ℝ {p : Plane2 | |p 0| / 1 + |p 1| / 1 ≤ 1}).direction := by
        simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ h1) (subset_affineSpan ℝ _ h0)
      have hv2 : vec2 0 1 ∈ (affineSpan ℝ {p : Plane2 | |p 0| / 1 + |p 1| / 1 ≤ 1}).direction := by
        simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ h2) (subset_affineSpan ℝ _ h0)
      have hv_eq : v = v 0 • vec2 1 0 + v 1 • vec2 0 1 := by ext i; fin_cases i <;> simp
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)
    refine eq_top_iff.mpr fun p _ => ?_
    have hv : p -ᵥ (0 : Plane2) ∈ (affineSpan ℝ {p : Plane2 | |p 0| / 1 + |p 1| / 1 ≤ 1}).direction := by
      rw [hdir]; trivial
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ _ h0)
  have hfin : Module.finrank ℝ (affineSpan ℝ (slice KOct planeP)).direction = 2 := by
    have hrange : Set.range φ = planeP.val := planeIso_range norm_normalP 0 he₁ he₂ h12 hn1 hn2
    have himg : φ.toAffineMap '' T = slice KOct planeP := by
      change φ '' T = slice KOct planeP
      rw [Set.image_preimage_eq_inter_range, hrange]
      exact Set.inter_eq_left.mpr Set.inter_subset_right
    rw [← himg, ← AffineSubspace.map_span φ.toAffineMap T, AffineSubspace.map_direction]
    change Module.finrank ℝ ((affineSpan ℝ T).direction.map φ.linearIsometry.toLinearMap) = 2
    have heq := (Submodule.equivMapOfInjective φ.linearIsometry.toLinearMap
      φ.linearIsometry.injective (affineSpan ℝ T).direction).finrank_eq
    rw [← heq, hspan_top, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨_, _, _, hperim⟩ :=
    sectionPerimeter_eq_frontier_of_planeIso KOct_compact KOct_convex
      norm_normalP 0 he₁ he₂ h12 hn1 hn2 hfin
  change sectionPerimeter KOct planeP = μH[1] (frontier T) at hperim
  rw [hperim, hT_eq, hausdorffMeasure_one_rhombus zero_lt_one zero_lt_one]
  congr 2; norm_num

/-- Central-symmetry area monotonicity for `KOct`: `μHE[2] (slice KOct (mkPlane n hn d)) ≤
    μHE[2] (slice KOct (mkPlane n hn 0))`. -/
lemma area_KOct_shift_le {n e₁ e₂ : Space} (hn : ‖n‖ = 1) (d : ℝ)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (hn1 : inner ℝ n e₁ = 0) (hn2 : inner ℝ n e₂ = 0) :
    μHE[2] (slice KOct (mkPlane n hn d)) ≤ μHE[2] (slice KOct (mkPlane n hn 0)) := by
  let φd := planeIso n e₁ e₂ d he₁ he₂ h12
  let φ0 := planeIso n e₁ e₂ 0 he₁ he₂ h12
  let Sd : Set (ℝ × ℝ) := {p | φd (vec2 p.1 p.2) ∈ slice KOct (mkPlane n hn d)}
  let S0 : Set (ℝ × ℝ) := {p | φ0 (vec2 p.1 p.2) ∈ slice KOct (mkPlane n hn 0)}
  have himg_d : slice KOct (mkPlane n hn d) =
      (fun p : ℝ × ℝ => d • n + span2Map e₁ e₂ (vec2 p.1 p.2)) '' Sd := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ Set.range φd := by
        rw [planeIso_range hn d he₁ he₂ h12 hn1 hn2]; exact hx.2
      rcases hmem with ⟨q, hq⟩
      refine ⟨(q 0, q 1), ?_, ?_⟩
      · change φd (vec2 (q 0) (q 1)) ∈ slice KOct (mkPlane n hn d)
        have hqeq : vec2 (q 0) (q 1) = q := by ext i; fin_cases i <;> simp
        rw [hqeq, hq]; exact hx
      · rw [← hq, planeIso_apply]; ext i; simp [span2Map]; ring
    · rintro ⟨p, hp, rfl⟩
      have heq : d • n + span2Map e₁ e₂ (vec2 p.1 p.2) = φd (vec2 p.1 p.2) := by
        rw [planeIso_apply]; ext i; simp [span2Map]; ring
      change d • n + span2Map e₁ e₂ (vec2 p.1 p.2) ∈ slice KOct (mkPlane n hn d)
      rw [heq]; exact hp
  have himg_0 : slice KOct (mkPlane n hn 0) =
      (fun p : ℝ × ℝ => (0 : Space) + span2Map e₁ e₂ (vec2 p.1 p.2)) '' S0 := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ Set.range φ0 := by
        rw [planeIso_range hn 0 he₁ he₂ h12 hn1 hn2]; exact hx.2
      rcases hmem with ⟨q, hq⟩
      refine ⟨(q 0, q 1), ?_, ?_⟩
      · change φ0 (vec2 (q 0) (q 1)) ∈ slice KOct (mkPlane n hn 0)
        have hqeq : vec2 (q 0) (q 1) = q := by ext i; fin_cases i <;> simp
        rw [hqeq, hq]; exact hx
      · rw [← hq, planeIso_apply]; ext i; simp [span2Map]
    · rintro ⟨p, hp, rfl⟩
      have heq : (0 : Space) + span2Map e₁ e₂ (vec2 p.1 p.2) = φ0 (vec2 p.1 p.2) := by
        rw [planeIso_apply]; ext i; simp [span2Map]
      change (0 : Space) + span2Map e₁ e₂ (vec2 p.1 p.2) ∈ slice KOct (mkPlane n hn 0)
      rw [heq]; exact hp
  have hdet : (span2Map e₁ e₂).normDet = 1 := by
    rw [normDet_span2Map, he₁, he₂, h12]
    norm_num
  rw [himg_d, himg_0, euclideanHausdorffMeasure_two_affine_prod,
    euclideanHausdorffMeasure_two_affine_prod, hdet, ENNReal.ofReal_one, one_mul, one_mul]
  have hcont_d : Continuous (fun p : ℝ × ℝ => φd (vec2 p.1 p.2)) := by
    have h1 : (fun p : ℝ × ℝ => φd (vec2 p.1 p.2)) = fun p => d • n + p.1 • e₁ + p.2 • e₂ := by
      ext p i; simp [φd, planeIso_apply]
    rw [h1]
    exact (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hcont_0 : Continuous (fun p : ℝ × ℝ => φ0 (vec2 p.1 p.2)) := by
    have h1 : (fun p : ℝ × ℝ => φ0 (vec2 p.1 p.2)) = fun p => p.1 • e₁ + p.2 • e₂ := by
      ext p i; simp [φ0, planeIso_apply]
    rw [h1]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hSd_comp : IsCompact Sd := by
    have hcl_sl : IsClosed (slice KOct (mkPlane n hn d)) :=
      KOct_compact.isClosed.inter (mkPlane n hn d).val.closed_of_finiteDimensional
    have hcl : IsClosed Sd := hcl_sl.preimage hcont_d
    have hbd : Bornology.IsBounded Sd := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
      refine ⟨1 + |d|, fun p hp => ?_⟩
      have hnorm : ‖φd (vec2 p.1 p.2)‖ ≤ 1 := KOct_norm_le_one hp.1
      have hdist : ‖vec2 p.1 p.2‖ ≤ 1 + |d| := by
        have h1 := φd.isometry.dist_eq (vec2 p.1 p.2) 0
        rw [dist_zero_right, dist_eq_norm] at h1
        have hφ0 : φd 0 = d • n := by simp [φd, planeIso_apply]
        rw [hφ0] at h1
        calc ‖vec2 p.1 p.2‖ = ‖φd (vec2 p.1 p.2) - d • n‖ := h1.symm
          _ ≤ ‖φd (vec2 p.1 p.2)‖ + ‖d • n‖ := norm_sub_le _ _
          _ ≤ 1 + |d| := by rw [norm_smul, Real.norm_eq_abs, hn, mul_one]; linarith
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have hsq : p.1 ^ 2 + p.2 ^ 2 = ‖vec2 p.1 p.2‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
        simp [Real.norm_eq_abs, sq_abs]
      have hp1 : |p.1| ≤ ‖vec2 p.1 p.2‖ := by
        have : |p.1| ^ 2 ≤ ‖vec2 p.1 p.2‖ ^ 2 := by rw [sq_abs]; linarith [sq_nonneg p.2]
        nlinarith [abs_nonneg p.1, norm_nonneg (vec2 p.1 p.2)]
      have hp2 : |p.2| ≤ ‖vec2 p.1 p.2‖ := by
        have : |p.2| ^ 2 ≤ ‖vec2 p.1 p.2‖ ^ 2 := by rw [sq_abs]; linarith [sq_nonneg p.1]
        nlinarith [abs_nonneg p.2, norm_nonneg (vec2 p.1 p.2)]
      exact max_le (le_trans (by simpa using hp1) hdist) (le_trans (by simpa using hp2) hdist)
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hSd_conv : Convex ℝ Sd := by
    intro p hp q hq a b ha hb hab
    have h1 := (KOct_convex.inter (mkPlane n hn d).val.convex) hp hq ha hb hab
    have heq : φd (vec2 (a * p.1 + b * q.1) (a * p.2 + b * q.2)) =
        a • φd (vec2 p.1 p.2) + b • φd (vec2 q.1 q.2) := by
      ext i; simp only [φd, planeIso_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vec2_zero, vec2_one]
      linear_combination -(d * n i) * hab
    change φd (vec2 (a * p.1 + b * q.1) (a * p.2 + b * q.2)) ∈ slice KOct (mkPlane n hn d)
    rw [heq]; exact h1
  have hS0_cl : IsClosed S0 :=
    (KOct_compact.isClosed.inter (mkPlane n hn 0).val.closed_of_finiteDimensional).preimage hcont_0
  have hS0_conv : Convex ℝ S0 := by
    intro p hp q hq a b ha hb hab
    have h1 := (KOct_convex.inter (mkPlane n hn 0).val.convex) hp hq ha hb hab
    have heq : φ0 (vec2 (a * p.1 + b * q.1) (a * p.2 + b * q.2)) =
        a • φ0 (vec2 p.1 p.2) + b • φ0 (vec2 q.1 q.2) := by
      ext i; simp only [φ0, planeIso_apply, zero_smul, zero_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, vec2_zero, vec2_one]; ring
    change φ0 (vec2 (a * p.1 + b * q.1) (a * p.2 + b * q.2)) ∈ slice KOct (mkPlane n hn 0)
    rw [heq]; exact h1
  have hmid : ∀ p ∈ Sd, ∀ q ∈ Sd, ((p.1 - q.1) / 2, (p.2 - q.2) / 2) ∈ S0 := by
    intro p hp q hq
    have hK : (1 / 2 : ℝ) • φd (vec2 p.1 p.2) + (1 / 2 : ℝ) • (-φd (vec2 q.1 q.2)) ∈ KOct :=
      KOct_convex hp.1 (KOct_neg_mem hq.1) (by norm_num) (by norm_num) (by norm_num)
    have heq : φ0 (vec2 ((p.1 - q.1) / 2) ((p.2 - q.2) / 2)) =
        (1 / 2 : ℝ) • φd (vec2 p.1 p.2) + (1 / 2 : ℝ) • (-φd (vec2 q.1 q.2)) := by
      ext i; simp only [φ0, φd, planeIso_apply, zero_smul, zero_add, PiLp.add_apply,
        PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]; ring
    refine ⟨by rw [heq]; exact hK, ?_⟩
    rw [SetLike.mem_coe, mem_mkPlane_iff, planeIso_apply, zero_smul, zero_add,
      inner_add_right, inner_smul_right, inner_smul_right, hn1, hn2]; ring
  exact volume_prod_shift_le hSd_comp hSd_conv hS0_cl.measurableSet hS0_conv hmid

/-- Algebraic perimeter inequality for the tilted hexagon of `KOct` (`A ≥ 0, B ≥ 0, A + B > 0`). -/
lemma oct_perim_algebraic_lt {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) :
    let u := 1 / (1 + A)
    let v := 1 / (1 + B)
    let s := A / (A + B)
    let a := A / (1 + A)
    let b := B / (1 + B)
    √(u ^ 2 + v ^ 2) + √((1 - s) ^ 2 + (s - v) ^ 2) + √((u - (1 - s)) ^ 2 + s ^ 2) +
      (a + b) / 10 < 2 * √2 := by
  intro u v s a b
  have h1A : 0 < 1 + A := by linarith
  have h1B : 0 < 1 + B := by linarith
  have ha_eq : a = 1 - u := by simp only [a, u]; field_simp [h1A.ne']; ring
  have hb_eq : b = 1 - v := by simp only [b, v]; field_simp [h1B.ne']; ring
  have ha0 : 0 ≤ a := div_nonneg hA h1A.le
  have hb0 : 0 ≤ b := div_nonneg hB h1B.le
  have ha1 : a < 1 := (div_lt_one h1A).mpr (by linarith)
  have hb1 : b < 1 := (div_lt_one h1B).mpr (by linarith)
  have hab_pos : 0 < a + b := by
    by_cases hA0 : A = 0
    · have hBp : 0 < B := by linarith
      have : 0 < b := div_pos hBp h1B
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have : 0 < a := div_pos hAp h1A
      linarith
  have hs0 : 0 ≤ s := div_nonneg hA hAB.le
  have hs1 : s ≤ 1 := (div_le_one hAB).mpr (by linarith)
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_gt : (1414 / 1000 : ℝ) < √2 := by
    refine (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsq2_lt : √2 < 1415 / 1000 := by
    refine (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hmax_lem : ∀ x c : ℝ, 0 ≤ x → 0 ≤ c → √(x ^ 2 + (x - c) ^ 2) ≤ max (√2 * x) c := by
    intro x c hx hc
    by_cases hcx : c ≤ 2 * x
    · refine le_trans ?_ (le_max_left _ _)
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith only [hsq2, hc, hcx]
    · refine le_trans ?_ (le_max_right _ _)
      refine Real.sqrt_le_iff.mpr ⟨hc, ?_⟩
      nlinarith only [hx, hcx]
  have he2 : √((1 - s) ^ 2 + (s - v) ^ 2) ≤ max (√2 * (1 - s)) b := by
    have heq : (s - v) ^ 2 = ((1 - s) - b) ^ 2 := by rw [hb_eq]; ring
    rw [heq]; exact hmax_lem (1 - s) b (by linarith) hb0
  have he3 : √((u - (1 - s)) ^ 2 + s ^ 2) ≤ max (√2 * s) a := by
    have heq : (u - (1 - s)) ^ 2 + s ^ 2 = s ^ 2 + (s - a) ^ 2 := by rw [ha_eq]; ring
    rw [heq]; exact hmax_lem s a hs0 ha0
  -- Helper for the asymmetric cases (True, False) and (False, True)
  have hasym : ∀ (P Q : ℝ), 0 ≤ P → 0 ≤ Q → 0 < P + Q →
      √2 * (P / (P + Q)) < P / (1 + P) →
      let x := 1 / (1 + P)
      let y := 1 / (1 + Q)
      √(x ^ 2 + y ^ 2) + √2 + (1 - x) + ((1 - x) + (1 - y)) / 10 < 2 * √2 := by
    intro P Q hP hQ hPQ hstrict x y
    have hP_pos : 0 < P := by
      by_contra hle; push Not at hle
      have hP0 : P = 0 := le_antisymm hle hP
      rw [hP0, zero_div, mul_zero, zero_div] at hstrict; linarith
    have h1P : 0 < 1 + P := by linarith
    have h1Q : 0 < 1 + Q := by linarith
    have hx0 : 0 < x := div_pos zero_lt_one h1P
    have hy0 : 0 < y := div_pos zero_lt_one h1Q
    have hx1 : x ≤ 1 := (div_le_one h1P).mpr (by linarith)
    have hPQ_ge : √2 * (1 + P) < P + Q := by
      have h1 : √2 * P / (P + Q) < P / (1 + P) := by linarith [show √2 * (P / (P + Q)) = √2 * P / (P + Q) by ring]
      rw [div_lt_div_iff₀ hPQ h1P] at h1
      nlinarith only [h1, hP_pos]
    have hQ_ge : 14 / 10 + (4 / 10) * P < Q := by nlinarith only [hPQ_ge, hsq2_gt, hP]
    have h1Q_ge : 24 / 10 + (4 / 10) * P < 1 + Q := by linarith
    have hy_le : y ≤ 5 / 12 := by
      simp only [y]; rw [div_le_iff₀ h1Q]; nlinarith only [h1Q_ge, hP]
    have hxy_rel : y * (4 / 10 + 2 * x) ≤ x := by
      have hxP : P * x = 1 - x := by simp only [x]; field_simp [h1P.ne']; ring
      have h1 : (24 / 10 + (4 / 10) * P) * x ≤ (1 + Q) * x :=
        mul_le_mul_of_nonneg_right h1Q_ge.le hx0.le
      have h1' : (24 / 10) * x + (4 / 10) * (P * x) ≤ (1 + Q) * x := by linarith
      rw [hxP] at h1'
      have h2 : (4 / 10 + 2 * x) ≤ (1 + Q) * x := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hy0.le
      have hyQ : y * ((1 + Q) * x) = x := by simp only [y]; field_simp [h1Q.ne']
      linarith
    have hq_pos : 0 < (45 / 1000 + (47 / 100) * x) * (4 / 10 + 2 * x) - (37 / 100) * x := by
      nlinarith only [sq_nonneg (x - 46 / 940)]
    have h37 : (37 / 100) * y < 45 / 1000 + (47 / 100) * x := by
      have hmul : (37 / 100) * y * (4 / 10 + 2 * x) < (45 / 1000 + (47 / 100) * x) * (4 / 10 + 2 * x) := by
        have : (37 / 100) * y * (4 / 10 + 2 * x) ≤ (37 / 100) * x := by nlinarith only [hxy_rel]
        linarith
      nlinarith only [hmul, hx0]
    have hsq_lt : x ^ 2 + y ^ 2 < (214 / 1000 + (11 / 10) * x + (1 / 10) * y) ^ 2 := by
      have h99 : (99 / 100) * y ^ 2 ≤ (4125 / 10000) * y := by nlinarith only [hy0, hy_le]
      nlinarith only [h99, h37, hx0, hy0, sq_nonneg x, sq_nonneg y]
    have hrhs_pos : 0 < 214 / 1000 + (11 / 10) * x + (1 / 10) * y := by positivity
    have hrt_lt : √(x ^ 2 + y ^ 2) < 214 / 1000 + (11 / 10) * x + (1 / 10) * y :=
      (Real.sqrt_lt' hrhs_pos).mpr hsq_lt
    linarith only [hrt_lt, hsq2_gt]
  by_cases h1 : b ≤ √2 * (1 - s) <;> by_cases h2 : a ≤ √2 * s
  · -- Case (True, True)
    rw [max_eq_left h1] at he2
    rw [max_eq_left h2] at he3
    have he1 : √(u ^ 2 + v ^ 2) ≤ √2 - (a + b) / (2 * √2) := by
      have hrhs_nn : 0 ≤ √2 - (a + b) / (2 * √2) := by
        rw [sub_nonneg, div_le_iff₀ (by positivity)]
        nlinarith only [hsq2, ha1, hb1]
      refine Real.sqrt_le_iff.mpr ⟨hrhs_nn, ?_⟩
      have huv : u ^ 2 + v ^ 2 = (1 - a) ^ 2 + (1 - b) ^ 2 := by rw [ha_eq, hb_eq]; ring
      rw [huv]
      have hlin : (1 - a) ^ 2 + (1 - b) ^ 2 ≤ 2 - (a + b) := by
        nlinarith only [ha0, hb0, ha1, hb1]
      have hsq_rhs : (√2 - (a + b) / (2 * √2)) ^ 2 = 2 - (a + b) + ((a + b) / (2 * √2)) ^ 2 := by
        have hsq2_ne : (√2 : ℝ) ≠ 0 := by positivity
        field_simp [hsq2_ne]; nlinarith only [hsq2]
      linarith only [hlin, hsq_rhs, sq_nonneg ((a + b) / (2 * √2))]
    have hcoeff : (a + b) / 10 < (a + b) / (2 * √2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hab_pos, hsq2_lt]
    linarith only [he1, he2, he3, hcoeff]
  · -- Case (True, False): √2 * s < a
    push Not at h2
    rw [max_eq_left h1] at he2
    rw [max_eq_right h2.le] at he3
    have hle2 : √2 * (1 - s) ≤ √2 := by nlinarith only [hs0, hsq2_gt]
    have hmain := hasym A B hA hB hAB h2
    dsimp only at hmain
    rw [← ha_eq, ← hb_eq] at hmain
    linarith only [he2, he3, hle2, hmain]
  · -- Case (False, True): √2 * (1 - s) < b
    push Not at h1
    rw [max_eq_right h1.le] at he2
    rw [max_eq_left h2] at he3
    have hle3 : √2 * s ≤ √2 := by nlinarith only [hs1, hsq2_gt]
    have hBA : B + A ≠ 0 := by linarith
    have h1s : 1 - s = B / (B + A) := by simp only [s]; field_simp [hAB.ne', hBA]; ring
    have hstrictB : √2 * (B / (B + A)) < B / (1 + B) := by rwa [← h1s]
    have hmain := hasym B A hB hA (by linarith) hstrictB
    dsimp only at hmain
    rw [← ha_eq, ← hb_eq, add_comm (v ^ 2) (u ^ 2)] at hmain
    linarith only [he2, he3, hle3, hmain]
  · -- Case (False, False)
    push Not at h1 h2
    rw [max_eq_right h1.le] at he2
    rw [max_eq_right h2.le] at he3
    have he1 : √(u ^ 2 + v ^ 2) ≤ u + v := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith only [show 0 ≤ u by positivity, show 0 ≤ v by positivity]
    linarith only [he1, he2, he3, ha_eq, hb_eq, ha1, hb1, hsq2_gt]

/-- Six-triangle decomposition of the 2D hexagon `{(x, y) | |x| + |y| + |A*x + B*y| ≤ 1}`. -/
lemma oct_hexagon_cover {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) :
    let p1 : ℝ × ℝ := (1 / (1 + A), 0)
    let p2 : ℝ × ℝ := (0, 1 / (1 + B))
    let p3 : ℝ × ℝ := (-B / (A + B), A / (A + B))
    let tri : (ℝ × ℝ) → (ℝ × ℝ) → Set (ℝ × ℝ) := fun q1 q2 =>
      (fun w : ℝ × ℝ => (w.1 * q1.1 + w.2 * q2.1, w.1 * q1.2 + w.2 * q2.2)) ''
        {w : ℝ × ℝ | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1}
    ∀ p : ℝ × ℝ, |p.1| + |p.2| + |A * p.1 + B * p.2| ≤ 1 →
      p ∈ tri p1 p2 ∨ p ∈ tri p2 p3 ∨ p ∈ tri p3 (-p1) ∨
      p ∈ tri (-p1) (-p2) ∨ p ∈ tri (-p2) (-p3) ∨ p ∈ tri (-p3) p1 := by
  intro p1 p2 p3 tri
  have h1A : 0 < 1 + A := by linarith
  have h1B : 0 < 1 + B := by linarith
  have hhalf : ∀ x y : ℝ, |x| + |y| + |A * x + B * y| ≤ 1 → 0 ≤ y →
      (x, y) ∈ tri p1 p2 ∨ (x, y) ∈ tri p2 p3 ∨ (x, y) ∈ tri p3 (-p1) := by
    intro x y hxy hy
    by_cases hx : 0 ≤ x
    · left
      refine ⟨((1 + A) * x, (1 + B) * y), ⟨by nlinarith, by nlinarith, ?_⟩, ?_⟩
      · have hAxBy : 0 ≤ A * x + B * y := by nlinarith
        rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hAxBy] at hxy; linarith
      · ext
        · simp only [p1, p2, mul_zero, add_zero]; field_simp [h1A.ne']
        · simp only [p1, p2, mul_zero, zero_add]; field_simp [h1B.ne']
    · push Not at hx
      by_cases hABxy : 0 ≤ A * x + B * y
      · right; left
        have hB_pos : 0 < B := by nlinarith
        set s := (1 + B) * (A * x + B * y) / B
        set t := -(A + B) * x / B
        have ht0 : 0 ≤ t := div_nonneg (by nlinarith) hB_pos.le
        have hs0 : 0 ≤ s := div_nonneg (by nlinarith) hB_pos.le
        have hst1 : s + t ≤ 1 := by
          rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_nonneg hABxy] at hxy
          simp only [s, t]; rw [← add_div, div_le_one hB_pos]; nlinarith only [hxy, hB_pos]
        refine ⟨(s, t), ⟨hs0, ht0, hst1⟩, ?_⟩
        ext
        · simp only [p2, p3, mul_zero, zero_add, t]; field_simp [hB_pos.ne', hAB.ne']
        · simp only [p2, p3, s, t]; field_simp [h1B.ne', hB_pos.ne', hAB.ne']; ring
      · push Not at hABxy
        right; right
        have hA_pos : 0 < A := by nlinarith
        set t := (A + B) * y / A
        set s := -(1 + A) * (A * x + B * y) / A
        have ht0 : 0 ≤ t := div_nonneg (by nlinarith) hA_pos.le
        have hs0 : 0 ≤ s := div_nonneg (by nlinarith) hA_pos.le
        have hts1 : t + s ≤ 1 := by
          rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_neg hABxy] at hxy
          simp only [t, s]; rw [← add_div, div_le_one hA_pos]; nlinarith only [hxy, hA_pos]
        refine ⟨(t, s), ⟨ht0, hs0, hts1⟩, ?_⟩
        ext
        · simp only [p3, p1, Prod.fst_neg, t, s]; field_simp [hA_pos.ne', hAB.ne', h1A.ne']; ring
        · simp only [p3, p1, Prod.snd_neg, neg_zero, mul_zero, add_zero, t]; field_simp [hA_pos.ne', hAB.ne']
  intro ⟨x, y⟩ hxy
  by_cases hy : 0 ≤ y
  · rcases hhalf x y hxy hy with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · push Not at hy
    have hneg : |-x| + |-y| + |A * (-x) + B * (-y)| ≤ 1 := by
      rw [abs_neg, abs_neg, show A * (-x) + B * (-y) = -(A * x + B * y) by ring, abs_neg]; exact hxy
    rcases hhalf (-x) (-y) hneg (by linarith) with ⟨w, hw, hweq⟩ | ⟨w, hw, hweq⟩ | ⟨w, hw, hweq⟩
    · right; right; right; left
      refine ⟨w, hw, ?_⟩
      have h1 := congrArg Prod.fst hweq; have h2 := congrArg Prod.snd hweq
      ext <;> simp only [Prod.fst_neg, Prod.snd_neg] at * <;> linarith
    · right; right; right; right; left
      refine ⟨w, hw, ?_⟩
      have h1 := congrArg Prod.fst hweq; have h2 := congrArg Prod.snd hweq
      ext <;> simp only [Prod.fst_neg, Prod.snd_neg] at * <;> linarith
    · right; right; right; right; right
      refine ⟨w, hw, ?_⟩
      have h1 := congrArg Prod.fst hweq; have h2 := congrArg Prod.snd hweq
      ext <;> simp only [Prod.fst_neg, Prod.snd_neg] at * <;> linarith

/-- Tilted-plane area bound for `KOct` with `0 ≤ n 0, 0 ≤ n 1, 0 < n 2`. -/
lemma KOct_tilted_pos_area {n : Space} (hn : ‖n‖ = 1)
    (hn0 : 0 ≤ n 0) (hn1 : 0 ≤ n 1) (hn2 : 0 < n 2) (h01 : 0 < n 0 + n 1) :
    μHE[2] (slice KOct (mkPlane n hn 0)) < ENNReal.ofReal 2 := by
  set A := 20 * n 0 / n 2
  set B := 20 * n 1 / n 2
  have hA : 0 ≤ A := div_nonneg (by linarith) hn2.le
  have hB : 0 ≤ B := div_nonneg (by linarith) hn2.le
  have hAB : 0 < A + B := by
    have : A + B = 20 * (n 0 + n 1) / n 2 := by simp only [A, B]; ring
    rw [this]; positivity
  have h1A : 0 < 1 + A := by linarith
  have h1B : 0 < 1 + B := by linarith
  let D : Set (ℝ × ℝ) := {p | |p.1| + |p.2| + |A * p.1 + B * p.2| ≤ 1}
  let p1 : ℝ × ℝ := (1 / (1 + A), 0)
  let p2 : ℝ × ℝ := (0, 1 / (1 + B))
  let p3 : ℝ × ℝ := (-B / (A + B), A / (A + B))
  let tri : (ℝ × ℝ) → (ℝ × ℝ) → Set (ℝ × ℝ) := fun q1 q2 =>
    (fun w : ℝ × ℝ => (w.1 * q1.1 + w.2 * q2.1, w.1 * q1.2 + w.2 * q2.2)) ''
      {w : ℝ × ℝ | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1}
  let v1 : Space := vec3 1 0 (-n 0 / n 2)
  let v2 : Space := vec3 0 1 (-n 1 / n 2)
  have himg : slice KOct (mkPlane n hn 0) =
      (fun p : ℝ × ℝ => (0 : Space) + span2Map v1 v2 (vec2 p.1 p.2)) '' D := by
    ext x
    constructor
    · rintro ⟨hxK, hxP⟩
      have hxP' : n 0 * x 0 + n 1 * x 1 + n 2 * x 2 = 0 := by
        simpa [mem_mkPlane_iff, inner_space_eq] using hxP
      have hx2 : x 2 = -(n 0 * x 0 + n 1 * x 1) / n 2 := by
        field_simp [hn2.ne']; linarith
      refine ⟨(x 0, x 1), ?_, ?_⟩
      · change |x 0| + |x 1| + |A * x 0 + B * x 1| ≤ 1
        change |x 0| + |x 1| + 20 * |x 2| ≤ 1 at hxK
        have heq : 20 * |x 2| = |A * x 0 + B * x 1| := by
          rw [hx2, abs_div, abs_neg, abs_of_pos hn2]
          have : A * x 0 + B * x 1 = 20 * (n 0 * x 0 + n 1 * x 1) / n 2 := by simp only [A, B]; ring
          rw [this, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_of_pos hn2]; ring
        linarith
      · ext i; fin_cases i
        · simp [span2Map, v1, v2]
        · simp [span2Map, v1, v2]
        · simp [span2Map, v1, v2, hx2]; ring
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      change |x| + |y| + |A * x + B * y| ≤ 1 at hxy
      refine ⟨?_, ?_⟩
      · change |(0 + span2Map v1 v2 (vec2 x y)) 0| + |(0 + span2Map v1 v2 (vec2 x y)) 1| +
          20 * |(0 + span2Map v1 v2 (vec2 x y)) 2| ≤ 1
        simp only [zero_add, span2Map, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one, v1, v2, vec3_zero, vec3_one, vec3_two,
          mul_one, mul_zero, add_zero, zero_add]
        have heq : 20 * |x * (-n 0 / n 2) + y * (-n 1 / n 2)| = |A * x + B * y| := by
          have h1 : 20 * (x * (-n 0 / n 2) + y * (-n 1 / n 2)) = -(A * x + B * y) := by
            simp only [A, B]; ring
          rw [← abs_of_pos (by norm_num : (0 : ℝ) < 20), ← abs_mul, h1, abs_neg]
        linarith
      · simp only [SetLike.mem_coe, mem_mkPlane_iff, inner_space_eq, zero_add, span2Map,
          LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          vec2_zero, vec2_one, v1, v2, vec3_zero, vec3_one, vec3_two]
        field_simp [hn2.ne']; ring
  have hdet : (span2Map v1 v2).normDet = 1 / n 2 := by
    rw [normDet_span2Map, norm_sq_space, norm_sq_space]
    have hsq := norm_sq_space n; rw [hn, one_pow] at hsq
    have hval : (v1 0 ^ 2 + v1 1 ^ 2 + v1 2 ^ 2) * (v2 0 ^ 2 + v2 1 ^ 2 + v2 2 ^ 2) -
        inner ℝ v1 v2 ^ 2 = (1 / n 2) ^ 2 := by
      simp only [v1, v2, inner_space_eq, vec3_zero, vec3_one, vec3_two]
      field_simp [hn2.ne']; linear_combination -n 2 ^ 2 * hsq
    rw [hval, Real.sqrt_sq (by positivity)]
  have hvol_simplex : volume {w : ℝ × ℝ | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1} = ENNReal.ofReal (1 / 2) := by
    let Δ : Set (ℝ × ℝ) := {w | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1}
    have hΔcl : IsClosed Δ :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    rw [Measure.volume_eq_prod, Measure.prod_apply hΔcl.measurableSet]
    have hinner : ∀ s : ℝ, volume (Prod.mk s ⁻¹' Δ) =
        if s ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - s) else 0 := by
      intro s
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · rw [if_pos hs]
        have hset : Prod.mk s ⁻¹' Δ = Icc 0 (1 - s) := by
          ext t; simp only [mem_preimage, Δ, Set.mem_ofPred_eq, mem_Icc]
          exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hs.1, h.1, by linarith [h.2]⟩⟩
        rw [hset, Real.volume_Icc, sub_zero]
      · rw [if_neg hs]
        have hemp : Prod.mk s ⁻¹' Δ = ∅ := by
          ext t; simp only [mem_preimage, Δ, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro h; exact hs ⟨h.1, by linarith [h.2.1, h.2.2]⟩
        rw [hemp, measure_empty]
    simp_rw [hinner]
    have hsp : (∫⁻ s : ℝ, if s ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - s) else 0) =
        ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (1 - s) := by
      rw [← lintegral_indicator measurableSet_Icc]
      congr 1; ext s; by_cases hs : s ∈ Icc (0 : ℝ) 1 <;> simp [hs]
    rw [hsp, ← ofReal_integral_eq_lintegral_ofReal
      (by exact (continuous_const.sub continuous_id).integrableOn_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
        change 0 ≤ 1 - s; exact sub_nonneg.mpr hs.2)]
    congr 1
    rw [setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm,
      ← intervalIntegral.integral_of_le (μ := volume) (by norm_num)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => s - s ^ 2 / 2)
      (f' := fun s : ℝ => 1 - s) (a := 0) (b := 1)
      (fun s _ => by
        have h1 := hasDerivAt_id s
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s :=
          ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
        exact h1.sub h2)
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)
    rw [hftc]; norm_num
  have hvol_tri : ∀ q1 q2 : ℝ × ℝ,
      volume (tri q1 q2) = ENNReal.ofReal (|q1.1 * q2.2 - q1.2 * q2.1| / 2) := by
    intro q1 q2
    let e1 : Space := vec3 1 0 0
    let e2 : Space := vec3 0 1 0
    let u1 : Space := vec3 q1.1 q1.2 0
    let u2 : Space := vec3 q2.1 q2.2 0
    have hdet_id : (span2Map e1 e2).normDet = 1 := by
      rw [normDet_span2Map, norm_sq_space, norm_sq_space]; simp [e1, e2, inner_space_eq]
    have hdet_q : (span2Map u1 u2).normDet = |q1.1 * q2.2 - q1.2 * q2.1| := by
      rw [normDet_span2Map, norm_sq_space, norm_sq_space]
      simp only [u1, u2, inner_space_eq, vec3_zero, vec3_one, vec3_two]
      rw [show (q1.1 ^ 2 + q1.2 ^ 2 + 0 ^ 2) * (q2.1 ^ 2 + q2.2 ^ 2 + 0 ^ 2) -
          (q1.1 * q2.1 + q1.2 * q2.2 + 0 * 0) ^ 2 = (q1.1 * q2.2 - q1.2 * q2.1) ^ 2 by ring,
        Real.sqrt_sq_eq_abs]
    have himg_eq : (fun p : ℝ × ℝ => (0 : Space) + span2Map e1 e2 (vec2 p.1 p.2)) '' tri q1 q2 =
        (fun w : ℝ × ℝ => (0 : Space) + span2Map u1 u2 (vec2 w.1 w.2)) ''
          {w : ℝ × ℝ | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1} := by
      ext x; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        refine ⟨w, hw, ?_⟩
        ext i; fin_cases i <;> simp [span2Map, e1, e2, u1, u2] <;> ring
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(w.1 * q1.1 + w.2 * q2.1, w.1 * q1.2 + w.2 * q2.2), ⟨w, hw, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [span2Map, e1, e2, u1, u2] <;> ring
    have hmeas := congrArg (μHE[2]) himg_eq
    rw [euclideanHausdorffMeasure_two_affine_prod, euclideanHausdorffMeasure_two_affine_prod,
      hdet_id, ENNReal.ofReal_one, one_mul, hdet_q, hvol_simplex,
      ← ENNReal.ofReal_mul (abs_nonneg _)] at hmeas
    rw [hmeas]; congr 1; ring
  have hD_sub : D ⊆ tri p1 p2 ∪ tri p2 p3 ∪ tri p3 (-p1) ∪
      tri (-p1) (-p2) ∪ tri (-p2) (-p3) ∪ tri (-p3) p1 := by
    intro p hp
    rcases oct_hexagon_cover hA hB hAB p hp with h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hvol_D : volume D ≤ ENNReal.ofReal (2 * (A + B + A * B) / ((1 + A) * (1 + B) * (A + B))) := by
    have hd1 : |p1.1 * p2.2 - p1.2 * p2.1| = 1 / ((1 + A) * (1 + B)) := by
      simp only [p1, p2, zero_mul, sub_zero]
      rw [abs_of_pos (by positivity), one_div_mul_one_div]
    have hd2 : |p2.1 * p3.2 - p2.2 * p3.1| = B / ((1 + B) * (A + B)) := by
      simp only [p2, p3, zero_mul, zero_sub]
      rw [show -(1 / (1 + B) * (-B / (A + B))) = B / ((1 + B) * (A + B)) by field_simp [h1B.ne', hAB.ne'],
        abs_of_nonneg (by positivity)]
    have hd3 : |p3.1 * (-p1).2 - p3.2 * (-p1).1| = A / ((1 + A) * (A + B)) := by
      simp only [p3, p1, Prod.fst_neg, Prod.snd_neg, neg_zero, mul_zero, zero_sub]
      rw [show -(A / (A + B) * -(1 / (1 + A))) = A / ((1 + A) * (A + B)) by field_simp [h1A.ne', hAB.ne'],
        abs_of_nonneg (by positivity)]
    have hneg_det : ∀ q1 q2 : ℝ × ℝ, |(-q1).1 * (-q2).2 - (-q1).2 * (-q2).1| = |q1.1 * q2.2 - q1.2 * q2.1| := by
      intro q1 q2; simp only [Prod.fst_neg, Prod.snd_neg]; congr 1; ring
    have hsum_eq : (1 / ((1 + A) * (1 + B)) / 2 + B / ((1 + B) * (A + B)) / 2 +
        A / ((1 + A) * (A + B)) / 2) +
        (1 / ((1 + A) * (1 + B)) / 2 + B / ((1 + B) * (A + B)) / 2 +
        A / ((1 + A) * (A + B)) / 2) = 2 * (A + B + A * B) / ((1 + A) * (1 + B) * (A + B)) := by
      field_simp [h1A.ne', h1B.ne', hAB.ne']; ring
    have hle6 : ∀ a b c d e f : Set (ℝ × ℝ),
        volume (a ∪ b ∪ c ∪ d ∪ e ∪ f) ≤
          (volume a + volume b + volume c) + (volume d + volume e + volume f) := by
      intro a b c d e f
      calc volume (a ∪ b ∪ c ∪ d ∪ e ∪ f)
          ≤ volume (a ∪ b ∪ c ∪ d ∪ e) + volume f := measure_union_le _ _
        _ ≤ volume (a ∪ b ∪ c ∪ d) + volume e + volume f := add_le_add_left (measure_union_le _ _) _
        _ ≤ volume (a ∪ b ∪ c) + volume d + volume e + volume f :=
            add_le_add_left (add_le_add_left (measure_union_le _ _) _) _
        _ ≤ volume (a ∪ b) + volume c + volume d + volume e + volume f :=
            add_le_add_left (add_le_add_left (add_le_add_left (measure_union_le _ _) _) _) _
        _ ≤ volume a + volume b + volume c + volume d + volume e + volume f :=
            add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (measure_union_le _ _) _) _) _) _
        _ = (volume a + volume b + volume c) + (volume d + volume e + volume f) := by ac_rfl
    have hv1 := hvol_tri p1 p2; rw [hd1] at hv1
    have hv2 := hvol_tri p2 p3; rw [hd2] at hv2
    have hv3 := hvol_tri p3 (-p1); rw [hd3] at hv3
    have hv4 := hvol_tri (-p1) (-p2); rw [hneg_det, hd1] at hv4
    have hv5 := hvol_tri (-p2) (-p3); rw [hneg_det, hd2] at hv5
    have hv6 : volume (tri (-p3) p1) = ENNReal.ofReal (A / ((1 + A) * (A + B)) / 2) := by
      rw [hvol_tri]
      have := hneg_det p3 (-p1); rw [neg_neg] at this; rw [this, hd3]
    have hnn1 : 0 ≤ 1 / ((1 + A) * (1 + B)) / 2 := by positivity
    have hnn2 : 0 ≤ B / ((1 + B) * (A + B)) / 2 := by positivity
    have hnn3 : 0 ≤ A / ((1 + A) * (A + B)) / 2 := by positivity
    have hhalf_sum : ENNReal.ofReal (1 / ((1 + A) * (1 + B)) / 2) +
        ENNReal.ofReal (B / ((1 + B) * (A + B)) / 2) +
        ENNReal.ofReal (A / ((1 + A) * (A + B)) / 2) =
        ENNReal.ofReal (1 / ((1 + A) * (1 + B)) / 2 + B / ((1 + B) * (A + B)) / 2 +
          A / ((1 + A) * (A + B)) / 2) := by
      rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (by linarith) hnn3]
    calc volume D ≤ (volume (tri p1 p2) + volume (tri p2 p3) + volume (tri p3 (-p1))) +
          (volume (tri (-p1) (-p2)) + volume (tri (-p2) (-p3)) + volume (tri (-p3) p1)) :=
          le_trans (measure_mono hD_sub) (hle6 _ _ _ _ _ _)
      _ = ENNReal.ofReal (2 * (A + B + A * B) / ((1 + A) * (1 + B) * (A + B))) := by
          rw [hv1, hv2, hv3, hv4, hv5, hv6, hhalf_sum,
            ← ENNReal.ofReal_add (by linarith) (by linarith), hsum_eq]
  rw [himg, euclideanHausdorffMeasure_two_affine_prod, hdet]
  have hnum_lt : (1 / n 2) * (2 * (A + B + A * B) / ((1 + A) * (1 + B) * (A + B))) < 2 := by
    have h1 : (A + B + A * B) / ((1 + A) * (1 + B) * (A + B)) ≤ 1 / (1 + (A + B) / 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [sq_nonneg A, sq_nonneg B, hA, hB]
    have hden_gt : 1 < n 2 * (1 + (A + B) / 2) := by
      have heq : n 2 * (1 + (A + B) / 2) = n 2 + 10 * (n 0 + n 1) := by
        simp only [A, B]; field_simp [hn2.ne']; ring
      rw [heq]
      have hsq := norm_sq_space n; rw [hn, one_pow] at hsq
      have hn2_lt : n 2 < 1 := by
        by_contra hge; push Not at hge
        have : n 0 ^ 2 + n 1 ^ 2 = 0 := by nlinarith only [hsq, hge, sq_nonneg (n 0), sq_nonneg (n 1)]
        have : n 0 = 0 ∧ n 1 = 0 := ⟨by nlinarith only [this, sq_nonneg (n 1)], by nlinarith only [this, sq_nonneg (n 0)]⟩
        linarith
      have hsum_ge : 1 - n 2 ≤ n 0 + n 1 := by
        have : (1 - n 2) ^ 2 ≤ (n 0 + n 1) ^ 2 := by nlinarith only [hsq, hn0, hn1, hn2, hn2_lt]
        nlinarith only [this, hn0, hn1, hn2_lt]
      linarith
    have h2 : (1 / n 2) * (2 * (A + B + A * B) / ((1 + A) * (1 + B) * (A + B))) ≤
        2 / (n 2 * (1 + (A + B) / 2)) := by
      have hrew : (1 / n 2) * (2 * (A + B + A * B) / ((1 + A) * (1 + B) * (A + B))) =
          (2 / n 2) * ((A + B + A * B) / ((1 + A) * (1 + B) * (A + B))) := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / n 2)
      have hrew2 : (2 / n 2) * (1 / (1 + (A + B) / 2)) = 2 / (n 2 * (1 + (A + B) / 2)) := by
        field_simp [hn2.ne', (by positivity : (1 + (A + B) / 2) ≠ 0)]
      linarith
    have h3 : 2 / (n 2 * (1 + (A + B) / 2)) < 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  calc ENNReal.ofReal (1 / n 2) * volume D
      ≤ ENNReal.ofReal (1 / n 2) * ENNReal.ofReal (2 * (A + B + A * B) / ((1 + A) * (1 + B) * (A + B))) :=
        mul_le_mul_right hvol_D _
    _ = ENNReal.ofReal ((1 / n 2) * (2 * (A + B + A * B) / ((1 + A) * (1 + B) * (A + B)))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ < ENNReal.ofReal 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hnum_lt

/-- Tilted-plane perimeter support integral bound for `KOct` with `0 ≤ n 0, 0 ≤ n 1, 0 < n 2`. -/
lemma KOct_tilted_pos_perim {n e₁ e₂ : Space} (hn : ‖n‖ = 1)
    (hn0 : 0 ≤ n 0) (hn1 : 0 ≤ n 1) (hn2 : 0 < n 2) (h01 : 0 < n 0 + n 1)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (hne1 : inner ℝ n e₁ = 0) (hne2 : inner ℝ n e₂ = 0) :
    let T₀ := (planeIso n e₁ e₂ 0 he₁ he₂ h12) ⁻¹' (slice KOct (mkPlane n hn 0))
    ∫ α in (0 : ℝ)..(2 * π), supportFn T₀ (unitVec2 α) < 4 * √2 := by
  intro T₀
  set A := 20 * n 0 / n 2
  set B := 20 * n 1 / n 2
  have hA : 0 ≤ A := div_nonneg (by linarith) hn2.le
  have hB : 0 ≤ B := div_nonneg (by linarith) hn2.le
  have hAB : 0 < A + B := by
    have : A + B = 20 * (n 0 + n 1) / n 2 := by simp only [A, B]; ring
    rw [this]; positivity
  have h1A : 0 < 1 + A := by linarith
  have h1B : 0 < 1 + B := by linarith
  let D : Set (ℝ × ℝ) := {p | |p.1| + |p.2| + |A * p.1 + B * p.2| ≤ 1}
  let p1 : ℝ × ℝ := (1 / (1 + A), 0)
  let p2 : ℝ × ℝ := (0, 1 / (1 + B))
  let p3 : ℝ × ℝ := (-B / (A + B), A / (A + B))
  let tri : (ℝ × ℝ) → (ℝ × ℝ) → Set (ℝ × ℝ) := fun q1 q2 =>
    (fun w : ℝ × ℝ => (w.1 * q1.1 + w.2 * q2.1, w.1 * q1.2 + w.2 * q2.2)) ''
      {w : ℝ × ℝ | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1}
  let φ0 := planeIso n e₁ e₂ 0 he₁ he₂ h12
  have hT0_comp : IsCompact T₀ := by
    have hcl : IsClosed (slice KOct (mkPlane n hn 0)) :=
      KOct_compact.isClosed.inter (mkPlane n hn 0).val.closed_of_finiteDimensional
    exact φ0.isometry.isClosedEmbedding.isCompact_preimage
      (KOct_compact.of_isClosed_subset hcl Set.inter_subset_left)
  have hT0_ne : T₀.Nonempty := by
    have hφ00 : φ0 0 = 0 := by simp [φ0, planeIso_apply]
    refine ⟨0, ?_, ?_⟩
    · rw [hφ00]; simp [KOct]
    · rw [SetLike.mem_coe, mem_mkPlane_iff, hφ00, inner_zero_right]
  let lift : ℝ × ℝ → Space := fun q => vec3 q.1 q.2 (-(n 0 * q.1 + n 1 * q.2) / n 2)
  have hlift_n : ∀ q : ℝ × ℝ, inner ℝ n (lift q) = 0 := by
    intro q; simp only [lift, inner_space_eq, vec3_zero, vec3_one, vec3_two]
    field_simp [hn2.ne']; ring
  let pull : Space → Plane2 := fun v => vec2 (inner ℝ e₁ v) (inner ℝ e₂ v)
  let V : ℕ → Plane2 := fun k =>
    if k = 0 then pull (lift p1)
    else if k = 1 then pull (lift p2)
    else if k = 2 then pull (lift p3)
    else if k = 3 then pull (lift (-p1))
    else if k = 4 then pull (lift (-p2))
    else if k = 5 then pull (lift (-p3))
    else pull (lift p1)
  have hV_loop : V 6 = V 0 := by simp [V]
  have hφ0_lift : ∀ q : ℝ × ℝ, φ0 (pull (lift q)) = lift q := fun q =>
    planeIso_zero_pull hn he₁ he₂ h12 hne1 hne2 (hlift_n q)
  have hlift_comb : ∀ (w1 w2 : ℝ) (q1 q2 : ℝ × ℝ),
      pull (lift (w1 * q1.1 + w2 * q2.1, w1 * q1.2 + w2 * q2.2)) =
      w1 • pull (lift q1) + w2 • pull (lift q2) := by
    intro w1 w2 q1 q2
    apply φ0.isometry.injective
    have hlin : φ0 (w1 • pull (lift q1) + w2 • pull (lift q2)) = w1 • lift q1 + w2 • lift q2 := by
      have h1 : φ0 (w1 • pull (lift q1) + w2 • pull (lift q2)) =
          w1 • φ0 (pull (lift q1)) + w2 • φ0 (pull (lift q2)) := by
        ext i; simp only [φ0, planeIso_apply, zero_smul, zero_add, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      rw [h1, hφ0_lift, hφ0_lift]
    rw [hφ0_lift, hlin]
    ext i; fin_cases i <;> simp [lift] <;> ring
  have hdom : ∀ p ∈ T₀, ∀ u : Plane2, ‖u‖ = 1 →
      ∃ k ∈ Finset.range 6, inner ℝ u p ≤ inner ℝ u (V k) + 0 := by
    intro p hp u _
    have hx_mem : φ0 p ∈ slice KOct (mkPlane n hn 0) := hp
    have hxP : n 0 * (φ0 p) 0 + n 1 * (φ0 p) 1 + n 2 * (φ0 p) 2 = 0 := by
      simpa [mem_mkPlane_iff, inner_space_eq] using hx_mem.2
    have hlift_eq : lift ((φ0 p) 0, (φ0 p) 1) = φ0 p := by
      ext i; fin_cases i
      · simp [lift]
      · simp [lift]
      · simp [lift]; field_simp [hn2.ne']; linarith
    have hp_pull : p = pull (lift ((φ0 p) 0, (φ0 p) 1)) := by
      apply φ0.isometry.injective; rw [hφ0_lift, hlift_eq]
    have hD_mem : ((φ0 p) 0, (φ0 p) 1) ∈ D := by
      change |(φ0 p) 0| + |(φ0 p) 1| + |A * (φ0 p) 0 + B * (φ0 p) 1| ≤ 1
      have hxK : |(φ0 p) 0| + |(φ0 p) 1| + 20 * |(φ0 p) 2| ≤ 1 := hx_mem.1
      have hx2 : (φ0 p) 2 = -(n 0 * (φ0 p) 0 + n 1 * (φ0 p) 1) / n 2 := by
        field_simp [hn2.ne']; linarith
      have heq : 20 * |(φ0 p) 2| = |A * (φ0 p) 0 + B * (φ0 p) 1| := by
        rw [hx2, abs_div, abs_neg, abs_of_pos hn2]
        have : A * (φ0 p) 0 + B * (φ0 p) 1 = 20 * (n 0 * (φ0 p) 0 + n 1 * (φ0 p) 1) / n 2 := by
          simp only [A, B]; ring
        rw [this, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_of_pos hn2]; ring
      linarith
    have htri_dom : ∀ (q1 q2 : ℝ × ℝ) (k1 k2 k3 : ℕ),
        k1 ∈ Finset.range 6 → k2 ∈ Finset.range 6 → k3 ∈ Finset.range 6 →
        V k1 = pull (lift q1) → V k2 = pull (lift q2) → V k3 = -V k1 →
        ((φ0 p) 0, (φ0 p) 1) ∈ tri q1 q2 →
        ∃ k ∈ Finset.range 6, inner ℝ u p ≤ inner ℝ u (V k) + 0 := by
      intro q1 q2 k1 k2 k3 hk1 hk2 hk3 hV1 hV2 hV3 ⟨w, ⟨hw1, hw2, hw12⟩, hweq⟩
      have hp_comb : p = w.1 • V k1 + w.2 • V k2 := by
        rw [hp_pull, ← hweq, hlift_comb, hV1, hV2]
      have hmax0 : 0 ≤ max (max (inner ℝ u (V k1)) (inner ℝ u (V k2))) (inner ℝ u (V k3)) := by
        have hsum : inner ℝ u (V k1) + inner ℝ u (V k3) = 0 := by rw [hV3, inner_neg_right]; ring
        have h1 := le_trans (le_max_left (inner ℝ u (V k1)) (inner ℝ u (V k2))) (le_max_left _ (inner ℝ u (V k3)))
        have h3 := le_max_right (max (inner ℝ u (V k1)) (inner ℝ u (V k2))) (inner ℝ u (V k3))
        linarith
      have hle_M : inner ℝ u p ≤ max (max (inner ℝ u (V k1)) (inner ℝ u (V k2))) (inner ℝ u (V k3)) := by
        rw [hp_comb, inner_add_right, inner_smul_right, inner_smul_right]
        set M := max (max (inner ℝ u (V k1)) (inner ℝ u (V k2))) (inner ℝ u (V k3))
        have h1 : inner ℝ u (V k1) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
        have h2 : inner ℝ u (V k2) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
        nlinarith only [hw1, hw2, hw12, hmax0, h1, h2]
      rcases le_total (max (inner ℝ u (V k1)) (inner ℝ u (V k2))) (inner ℝ u (V k3)) with hM | hM
      · rw [max_eq_right hM] at hle_M; exact ⟨k3, hk3, by linarith⟩
      · rw [max_eq_left hM] at hle_M
        rcases le_total (inner ℝ u (V k1)) (inner ℝ u (V k2)) with h12' | h12'
        · rw [max_eq_right h12'] at hle_M; exact ⟨k2, hk2, by linarith⟩
        · rw [max_eq_left h12'] at hle_M; exact ⟨k1, hk1, by linarith⟩
    have hpull_neg : ∀ q : ℝ × ℝ, pull (lift (-q)) = -pull (lift q) := by
      intro q; apply φ0.isometry.injective
      have h1 : φ0 (-pull (lift q)) = -φ0 (pull (lift q)) := by
        ext i; simp only [φ0, planeIso_apply, zero_smul, zero_add, PiLp.neg_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hφ0_lift, h1, hφ0_lift]
      ext i; fin_cases i <;> simp [lift] <;> ring
    rcases oct_hexagon_cover hA hB hAB _ hD_mem with h | h | h | h | h | h
    · exact htri_dom p1 p2 0 1 3 (by decide) (by decide) (by decide) (by simp [V]) (by simp [V]) (by simp [V, hpull_neg]) h
    · exact htri_dom p2 p3 1 2 4 (by decide) (by decide) (by decide) (by simp [V]) (by simp [V]) (by simp [V, hpull_neg]) h
    · exact htri_dom p3 (-p1) 2 3 5 (by decide) (by decide) (by decide) (by simp [V]) (by simp [V]) (by simp [V, hpull_neg]) h
    · exact htri_dom (-p1) (-p2) 3 4 0 (by decide) (by decide) (by decide) (by simp [V]) (by simp [V]) (by simp [V, hpull_neg]) h
    · exact htri_dom (-p2) (-p3) 4 5 1 (by decide) (by decide) (by decide) (by simp [V]) (by simp [V]) (by simp [V, hpull_neg]) h
    · exact htri_dom (-p3) p1 5 0 2 (by decide) (by decide) (by decide) (by simp [V]) (by simp [V]) (by simp [V, hpull_neg]) h
  have hpoly := support_integral_le_polygon_eps hT0_comp hT0_ne V hV_loop hdom
  rw [mul_zero, zero_add] at hpoly
  -- Each edge norm in Plane2 equals the 3D norm of lift q2 - lift q1, bounded by √(Δx^2 + Δy^2) + |Δz|!
  have hedge : ∀ q1 q2 : ℝ × ℝ,
      ‖pull (lift q2) - pull (lift q1)‖ ≤
        √((q2.1 - q1.1) ^ 2 + (q2.2 - q1.2) ^ 2) +
          |(-(n 0 * q2.1 + n 1 * q2.2) / n 2) - (-(n 0 * q1.1 + n 1 * q1.2) / n 2)| := by
    intro q1 q2
    have hiso : ‖pull (lift q2) - pull (lift q1)‖ = ‖lift q2 - lift q1‖ := by
      have := φ0.isometry.dist_eq (pull (lift q2)) (pull (lift q1))
      rw [dist_eq_norm, dist_eq_norm, hφ0_lift, hφ0_lift] at this
      exact this.symm
    rw [hiso, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [lift, PiLp.sub_apply, vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    set dx := q2.1 - q1.1; set dy := q2.2 - q1.2
    set dz := -(n 0 * q2.1 + n 1 * q2.2) / n 2 - -(n 0 * q1.1 + n 1 * q1.2) / n 2
    have hsq1 : √(dx ^ 2 + dy ^ 2) ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
    have hsq2 : |dz| ^ 2 = dz ^ 2 := sq_abs dz
    nlinarith only [hsq1, hsq2, mul_nonneg (Real.sqrt_nonneg (dx ^ 2 + dy ^ 2)) (abs_nonneg dz)]
  have hnorm_sym : ∀ q1 q2 : ℝ × ℝ,
      ‖pull (lift (-q2)) - pull (lift (-q1))‖ = ‖pull (lift q2) - pull (lift q1)‖ := by
    intro q1 q2
    have h1 := φ0.isometry.dist_eq (pull (lift (-q2))) (pull (lift (-q1)))
    have h2 := φ0.isometry.dist_eq (pull (lift q2)) (pull (lift q1))
    rw [dist_eq_norm, dist_eq_norm, hφ0_lift, hφ0_lift] at h1 h2
    rw [← h1, ← h2, ← norm_neg]; congr 1
    ext i; fin_cases i <;> simp [lift] <;> ring
  have hsum6 : ∑ k ∈ Finset.range 6, ‖V (k + 1) - V k‖ =
      2 * (‖pull (lift p2) - pull (lift p1)‖ +
           ‖pull (lift p3) - pull (lift p2)‖ +
           ‖pull (lift (-p1)) - pull (lift p3)‖) := by
    repeat rw [Finset.sum_range_succ]
    rw [Finset.sum_range_zero, zero_add]
    simp only [V, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
      show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
      show (4 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega,
      show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega,
      show (6 : ℕ) ≠ 0 by omega, show (6 : ℕ) ≠ 1 by omega, show (6 : ℕ) ≠ 2 by omega,
      show (6 : ℕ) ≠ 3 by omega, show (6 : ℕ) ≠ 4 by omega, show (6 : ℕ) ≠ 5 by omega,
      ↓reduceIte]
    have h4 := hnorm_sym p1 p2
    have h5 := hnorm_sym p2 p3
    have h6 : ‖pull (lift p1) - pull (lift (-p3))‖ = ‖pull (lift (-p1)) - pull (lift p3)‖ := by
      have := hnorm_sym p3 (-p1); rwa [neg_neg] at this
    linarith
  have hz1 : -(n 0 * p1.1 + n 1 * p1.2) / n 2 = -(A / (1 + A)) / 20 := by
    simp only [p1, A, mul_zero, add_zero]; field_simp [hn2.ne', h1A.ne']
  have hz2 : -(n 0 * p2.1 + n 1 * p2.2) / n 2 = -(B / (1 + B)) / 20 := by
    simp only [p2, B, mul_zero, zero_add]; field_simp [hn2.ne', h1B.ne']
  have hz3 : -(n 0 * p3.1 + n 1 * p3.2) / n 2 = 0 := by
    simp only [p3, A, B]; field_simp [hn2.ne', hAB.ne']; ring
  have hz_neg1 : -(n 0 * (-p1).1 + n 1 * (-p1).2) / n 2 = (A / (1 + A)) / 20 := by
    simp only [p1, Prod.fst_neg, Prod.snd_neg, neg_zero, A, mul_zero, add_zero]; field_simp [hn2.ne', h1A.ne']
  have he12 := hedge p1 p2; rw [hz1, hz2] at he12
  have he23 := hedge p2 p3; rw [hz2, hz3] at he23
  have he34 := hedge p3 (-p1); rw [hz3, hz_neg1] at he34
  have hxy1 : (p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2 = (1 / (1 + A)) ^ 2 + (1 / (1 + B)) ^ 2 := by
    simp only [p1, p2]; ring
  have hxy2 : (p3.1 - p2.1) ^ 2 + (p3.2 - p2.2) ^ 2 =
      (1 - A / (A + B)) ^ 2 + (A / (A + B) - 1 / (1 + B)) ^ 2 := by
    simp only [p2, p3]
    have h1 : -B / (A + B) - 0 = -(1 - A / (A + B)) := by field_simp [hAB.ne']; ring
    rw [h1, neg_sq]
  have hxy3 : ((-p1).1 - p3.1) ^ 2 + ((-p1).2 - p3.2) ^ 2 =
      (1 / (1 + A) - (1 - A / (A + B))) ^ 2 + (A / (A + B)) ^ 2 := by
    simp only [p1, p3, Prod.fst_neg, Prod.snd_neg, neg_zero]
    have h1 : -(1 / (1 + A)) - -B / (A + B) = -(1 / (1 + A) - (1 - A / (A + B))) := by
      field_simp [h1A.ne', hAB.ne']; ring
    rw [h1, neg_sq]; ring
  rw [hxy1] at he12; rw [hxy2] at he23; rw [hxy3] at he34
  have hdz_sum : |-(B / (1 + B)) / 20 - -(A / (1 + A)) / 20| +
      |0 - -(B / (1 + B)) / 20| + |(A / (1 + A)) / 20 - 0| ≤
      (A / (1 + A) + B / (1 + B)) / 10 := by
    have ha0 : 0 ≤ A / (1 + A) := div_nonneg hA h1A.le
    have hb0 : 0 ≤ B / (1 + B) := div_nonneg hB h1B.le
    have h1 : |-(B / (1 + B)) / 20 - -(A / (1 + A)) / 20| ≤ (A / (1 + A) + B / (1 + B)) / 20 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |0 - -(B / (1 + B)) / 20| = (B / (1 + B)) / 20 := by
      rw [zero_sub, neg_div, neg_neg, abs_of_nonneg (by linarith)]
    have h3 : |(A / (1 + A)) / 20 - 0| = (A / (1 + A)) / 20 := by
      rw [sub_zero, abs_of_nonneg (by linarith)]
    linarith
  have halg := oct_perim_algebraic_lt hA hB hAB
  dsimp only at halg
  linarith

/-- Sign-flip linear isometry equivalence of `Space` preserving `KOct`. -/
noncomputable def signFlipIso (s0 s1 s2 : ℝ) (h0 : s0 ^ 2 = 1) (h1 : s1 ^ 2 = 1) (h2 : s2 ^ 2 = 1) :
    Space ≃ₗᵢ[ℝ] Space where
  toFun x := vec3 (s0 * x 0) (s1 * x 1) (s2 * x 2)
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  invFun x := vec3 (s0 * x 0) (s1 * x 1) (s2 * x 2)
  left_inv x := by
    ext i; fin_cases i
    · change s0 * (s0 * x 0) = x 0; linear_combination x 0 * h0
    · change s1 * (s1 * x 1) = x 1; linear_combination x 1 * h1
    · change s2 * (s2 * x 2) = x 2; linear_combination x 2 * h2
  right_inv x := by
    ext i; fin_cases i
    · change s0 * (s0 * x 0) = x 0; linear_combination x 0 * h0
    · change s1 * (s1 * x 1) = x 1; linear_combination x 1 * h1
    · change s2 * (s2 * x 2) = x 2; linear_combination x 2 * h2
  norm_map' x := by
    have hsq : ‖vec3 (s0 * x 0) (s1 * x 1) (s2 * x 2)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_space, norm_sq_space]
      simp only [vec3_zero, vec3_one, vec3_two, mul_pow, h0, h1, h2, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Unique maximum area of `KOct` is achieved at `planeP`. -/
lemma KOct_uniqueMax_area : UniqueMax (sectionArea KOct) planeP := by
  intro H hHne
  rw [sectionArea_lt_iff_euclidean, area_KOct_planeP]
  obtain ⟨n, hn, d, rfl⟩ := plane_exists_normal H
  by_cases hhr : n 0 = 0 ∧ n 1 = 0
  · -- Horizontal plane with d ≠ 0
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hsq := norm_sq_space n; rw [hn, one_pow, hhr.1, hhr.2] at hsq
      have hn2 : n 2 ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hn2 with h1 | h1
      · have heq : n = normalP := by ext i; fin_cases i <;> simp [normalP, hhr.1, hhr.2, h1]
        exact hHne ((mkPlane_eq_iff _ _ _ _ _ _).mpr (Or.inl ⟨heq, hd0⟩))
      · have heq : n = -normalP := by ext i; fin_cases i <;> simp [normalP, hhr.1, hhr.2, h1]
        exact hHne ((mkPlane_eq_iff _ _ _ _ _ _).mpr (Or.inr ⟨heq, by linarith⟩))
    have hn2_abs : |n 2| = 1 := by
      have hsq := norm_sq_space n; rw [hn, one_pow, hhr.1, hhr.2] at hsq
      have : |n 2| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (n 2)]
    let v1 : Space := vec3 1 0 0
    let v2 : Space := vec3 0 1 0
    by_cases hd20 : 1 ≤ 20 * |d|
    · have hsub : slice KOct (mkPlane n hn d) ⊆ {d • n} := by
        intro x ⟨hxK, hxP⟩
        have hx2 : n 2 * x 2 = d := by simpa [mem_mkPlane_iff, inner_space_eq, hhr.1, hhr.2] using hxP
        have habs2 : |x 2| = |d| := by
          have := congrArg abs hx2; rw [abs_mul, hn2_abs, one_mul] at this; exact this
        change |x 0| + |x 1| + 20 * |x 2| ≤ 1 at hxK
        have hx0 : x 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
        have hx1 : x 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
        rw [Set.mem_singleton_iff]
        ext i; fin_cases i
        · simp [hhr.1, hx0]
        · simp [hhr.2, hx1]
        · change x 2 = (d • n) 2
          simp only [PiLp.smul_apply, smul_eq_mul]
          have hn22 : n 2 ^ 2 = 1 := by rw [← sq_abs, hn2_abs]; norm_num
          linear_combination n 2 * hx2 - x 2 * hn22
      have hsing_img : ({d • n} : Set Space) =
          (fun p : ℝ × ℝ => d • n + span2Map v1 v2 (vec2 p.1 p.2)) '' ({(0 : ℝ)} ×ˢ {(0 : ℝ)}) := by
        ext x; simp [span2Map, v1, v2]
      calc μHE[2] (slice KOct (mkPlane n hn d)) ≤ μHE[2] ({d • n} : Set Space) := measure_mono hsub
        _ = ENNReal.ofReal (span2Map v1 v2).normDet * volume ({(0 : ℝ)} ×ˢ {(0 : ℝ)}) := by
            rw [hsing_img, euclideanHausdorffMeasure_two_affine_prod]
        _ = 0 := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero, mul_zero]
        _ < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr (by norm_num)
    · push Not at hd20
      set r := 1 - 20 * |d|
      have hr0 : 0 < r := by linarith
      have hr1 : r < 1 := by linarith [abs_pos.mpr hd_ne]
      let E : Set (ℝ × ℝ) := {p | |p.1| + |p.2| ≤ 1}
      have himg : slice KOct (mkPlane n hn d) ⊆
          (fun p : ℝ × ℝ => d • n + span2Map (r • v1) (r • v2) (vec2 p.1 p.2)) '' E := by
        intro x ⟨hxK, hxP⟩
        have hx2 : n 2 * x 2 = d := by simpa [mem_mkPlane_iff, inner_space_eq, hhr.1, hhr.2] using hxP
        have habs2 : |x 2| = |d| := by
          have := congrArg abs hx2; rw [abs_mul, hn2_abs, one_mul] at this; exact this
        change |x 0| + |x 1| + 20 * |x 2| ≤ 1 at hxK
        refine ⟨(x 0 / r, x 1 / r), ?_, ?_⟩
        · change |x 0 / r| + |x 1 / r| ≤ 1
          rw [abs_div, abs_div, abs_of_pos hr0, ← add_div, div_le_one hr0]; linarith
        · ext i; fin_cases i
          · change (d • n + span2Map (r • v1) (r • v2) (vec2 (x 0 / r) (x 1 / r))) 0 = x 0
            simp [span2Map, v1, v2, hhr.1]; rw [div_mul_cancel₀ _ hr0.ne']
          · change (d • n + span2Map (r • v1) (r • v2) (vec2 (x 0 / r) (x 1 / r))) 1 = x 1
            simp [span2Map, v1, v2, hhr.2]; rw [div_mul_cancel₀ _ hr0.ne']
          · change (d • n + span2Map (r • v1) (r • v2) (vec2 (x 0 / r) (x 1 / r))) 2 = x 2
            simp only [span2Map, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, v1, v2, vec3_two, mul_zero, add_zero]
            have hn22 : n 2 ^ 2 = 1 := by rw [← sq_abs, hn2_abs]; norm_num
            linear_combination -n 2 * hx2 + x 2 * hn22
      have hdet : (span2Map (r • v1) (r • v2)).normDet = r ^ 2 := by
        rw [normDet_span2Map, norm_sq_space, norm_sq_space]
        simp only [v1, v2, inner_smul_left, inner_smul_right, inner_space_eq, PiLp.smul_apply,
          smul_eq_mul, vec3_zero, vec3_one, vec3_two, RCLike.conj_to_real]
        rw [show ((r * 1) ^ 2 + (r * 0) ^ 2 + (r * 0) ^ 2) * ((r * 0) ^ 2 + (r * 1) ^ 2 + (r * 0) ^ 2) -
            (r * (r * (1 * 0 + 0 * 1 + 0 * 0))) ^ 2 = (r ^ 2) ^ 2 by ring,
          Real.sqrt_sq (sq_nonneg r)]
      calc μHE[2] (slice KOct (mkPlane n hn d))
          ≤ μHE[2] ((fun p : ℝ × ℝ => d • n + span2Map (r • v1) (r • v2) (vec2 p.1 p.2)) '' E) :=
            measure_mono himg
        _ = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal 2 := by
            rw [euclideanHausdorffMeasure_two_affine_prod, hdet, volume_diamond_eq]
        _ = ENNReal.ofReal (r ^ 2 * 2) := (ENNReal.ofReal_mul (sq_nonneg r)).symm
        _ < ENNReal.ofReal 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by nlinarith)
  · -- Non-horizontal: reduce to d = 0 via central symmetry!
    have hr_sq : 0 < n 0 ^ 2 + n 1 ^ 2 := by
      by_contra hle; push Not at hle
      exact hhr ⟨by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)],
                 by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]⟩
    obtain ⟨he₁, he₂, h12, hne1, hne2⟩ := orthoFrame_props hn hr_sq
    refine lt_of_le_of_lt (area_KOct_shift_le hn d he₁ he₂ h12 hne1 hne2) ?_
    by_cases hn2 : n 2 = 0
    · -- Vertical plane (d = 0): slice inside [-1, 1] × [-1/20, 1/20] → area ≤ 1/5 < 2
      let v1 : Space := vec3 (-n 1) (n 0) 0
      let v2 : Space := vec3 0 0 1
      have hsq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
        have := norm_sq_space n; rw [hn, one_pow, hn2, zero_pow (by norm_num), add_zero] at this
        exact this.symm
      have hdet : (span2Map v1 v2).normDet = 1 := by
        rw [normDet_span2Map, norm_sq_space, norm_sq_space]
        simp only [v1, v2, inner_space_eq, vec3_zero, vec3_one, vec3_two]
        rw [show ((-n 1) ^ 2 + n 0 ^ 2 + 0 ^ 2) * (0 ^ 2 + 0 ^ 2 + 1 ^ 2) -
            (-n 1 * 0 + n 0 * 0 + 0 * 1) ^ 2 = 1 by linear_combination hsq, Real.sqrt_one]
      let R : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-(1 / 20 : ℝ)) (1 / 20)
      have himg : slice KOct (mkPlane n hn 0) ⊆
          (fun p : ℝ × ℝ => (0 : Space) + span2Map v1 v2 (vec2 p.1 p.2)) '' R := by
        intro x ⟨hxK, hxP⟩
        have hxP' : n 0 * x 0 + n 1 * x 1 = 0 := by
          simpa [mem_mkPlane_iff, inner_space_eq, hn2] using hxP
        set s := -n 1 * x 0 + n 0 * x 1
        refine ⟨(s, x 2), ?_, ?_⟩
        · change s ∈ Icc (-1 : ℝ) 1 ∧ x 2 ∈ Icc (-(1 / 20 : ℝ)) (1 / 20)
          change |x 0| + |x 1| + 20 * |x 2| ≤ 1 at hxK
          have hs_le : |s| ≤ 1 := by
            have hs2 : s ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
              have : (-n 1 * x 0 + n 0 * x 1) ^ 2 + (n 0 * x 0 + n 1 * x 1) ^ 2 =
                  (n 0 ^ 2 + n 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
              rw [hxP', hsq] at this; linarith
            have hx2_le : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
              rw [← sq_abs (x 0), ← sq_abs (x 1)]
              nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
            have : |s| ^ 2 ≤ 1 := by rw [sq_abs]; linarith
            nlinarith [abs_nonneg s]
          have hx2_le : |x 2| ≤ 1 / 20 := by linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
          exact ⟨abs_le.mp hs_le, abs_le.mp hx2_le⟩
        · ext i; fin_cases i
          · change (0 + span2Map v1 v2 (vec2 s (x 2))) 0 = x 0
            simp only [span2Map, LinearMap.coe_mk, AddHom.coe_mk, zero_add, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one, v1, v2, vec3_zero, mul_zero, add_zero]
            linear_combination -n 0 * hxP' + x 0 * hsq
          · change (0 + span2Map v1 v2 (vec2 s (x 2))) 1 = x 1
            simp only [span2Map, LinearMap.coe_mk, AddHom.coe_mk, zero_add, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one, v1, v2, vec3_one, mul_zero, add_zero]
            linear_combination -n 1 * hxP' + x 1 * hsq
          · simp [span2Map, v1, v2]
      calc μHE[2] (slice KOct (mkPlane n hn 0))
          ≤ μHE[2] ((fun p : ℝ × ℝ => (0 : Space) + span2Map v1 v2 (vec2 p.1 p.2)) '' R) :=
            measure_mono himg
        _ = volume R := by rw [euclideanHausdorffMeasure_two_affine_prod, hdet, ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal (1 / 5) := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; norm_num
        _ < ENNReal.ofReal 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    · -- Tilted plane (n 2 ≠ 0, 0 < n 0 ^ 2 + n 1 ^ 2): sign-flip to n 0 ≥ 0, n 1 ≥ 0, n 2 > 0!
      set s0 : ℝ := if 0 ≤ n 0 then 1 else -1
      set s1 : ℝ := if 0 ≤ n 1 then 1 else -1
      set s2 : ℝ := if 0 ≤ n 2 then 1 else -1
      have hs0 : s0 ^ 2 = 1 := by by_cases h : 0 ≤ n 0 <;> simp [s0, h]
      have hs1 : s1 ^ 2 = 1 := by by_cases h : 0 ≤ n 1 <;> simp [s1, h]
      have hs2 : s2 ^ 2 = 1 := by by_cases h : 0 ≤ n 2 <;> simp [s2, h]
      let Φ := signFlipIso s0 s1 s2 hs0 hs1 hs2
      let n' : Space := Φ n
      have hn' : ‖n'‖ = 1 := by rw [Φ.norm_map, hn]
      have hn'0 : n' 0 = |n 0| := by
        by_cases h : 0 ≤ n 0
        · simp [n', Φ, signFlipIso, s0, h, abs_of_nonneg h]
        · simp [n', Φ, signFlipIso, s0, h, abs_of_neg (not_le.mp h)]
      have hn'1 : n' 1 = |n 1| := by
        by_cases h : 0 ≤ n 1
        · simp [n', Φ, signFlipIso, s1, h, abs_of_nonneg h]
        · simp [n', Φ, signFlipIso, s1, h, abs_of_neg (not_le.mp h)]
      have hn'2 : n' 2 = |n 2| := by
        by_cases h : 0 ≤ n 2
        · simp [n', Φ, signFlipIso, s2, h, abs_of_nonneg h]
        · simp [n', Φ, signFlipIso, s2, h, abs_of_neg (not_le.mp h)]
      have hK_inv : ∀ x : Space, Φ x ∈ KOct ↔ x ∈ KOct := by
        intro x; change |s0 * x 0| + |s1 * x 1| + 20 * |s2 * x 2| ≤ 1 ↔ |x 0| + |x 1| + 20 * |x 2| ≤ 1
        have ha0 : |s0| = 1 := by by_cases h : 0 ≤ n 0 <;> simp [s0, h]
        have ha1 : |s1| = 1 := by by_cases h : 0 ≤ n 1 <;> simp [s1, h]
        have ha2 : |s2| = 1 := by by_cases h : 0 ≤ n 2 <;> simp [s2, h]
        simp [abs_mul, ha0, ha1, ha2]
      have hslice_eq : Φ '' slice KOct (mkPlane n hn 0) = slice KOct (mkPlane n' hn' 0) := by
        ext y; constructor
        · rintro ⟨x, ⟨hxK, hxP⟩, rfl⟩
          refine ⟨(hK_inv x).mpr hxK, ?_⟩
          rw [SetLike.mem_coe, mem_mkPlane_iff]
          simpa [n', Φ.inner_map_map] using (mem_mkPlane_iff n hn 0 x).mp hxP
        · rintro ⟨hyK, hyP⟩
          refine ⟨Φ.symm y, ⟨(hK_inv (Φ.symm y)).mp (by simpa using hyK), ?_⟩, Φ.apply_symm_apply y⟩
          rw [SetLike.mem_coe, mem_mkPlane_iff]
          have h1 := (mem_mkPlane_iff n' hn' 0 y).mp hyP
          rw [show y = Φ (Φ.symm y) from (Φ.apply_symm_apply y).symm, show n' = Φ n from rfl,
            Φ.inner_map_map] at h1
          exact h1
      have hmeas_eq : μHE[2] (slice KOct (mkPlane n hn 0)) = μHE[2] (slice KOct (mkPlane n' hn' 0)) := by
        rw [← hslice_eq, Φ.isometry.euclideanHausdorffMeasure_image]
      rw [hmeas_eq]
      have h01' : 0 < n' 0 + n' 1 := by
        rw [hn'0, hn'1]
        by_contra hle; push Not at hle
        have h0 : n 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (n 0), abs_nonneg (n 1)])
        have h1 : n 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (n 0), abs_nonneg (n 1)])
        exact hhr ⟨h0, h1⟩
      exact KOct_tilted_pos_area hn' (hn'0 ▸ abs_nonneg _) (hn'1 ▸ abs_nonneg _)
        (hn'2 ▸ abs_pos.mpr hn2) h01'

/-- Unique maximum perimeter of `KOct` is achieved at `planeP`. -/
lemma KOct_uniqueMax_perimeter : UniqueMax (sectionPerimeter KOct) planeP := by
  intro H hHne
  rw [sectionPerimeter_KOct_planeP]
  by_cases hfin : Module.finrank ℝ (affineSpan ℝ (slice KOct H)).direction = 2
  · obtain ⟨n, hn, d, rfl⟩ := plane_exists_normal H
    by_cases hhr : n 0 = 0 ∧ n 1 = 0
    · -- Horizontal plane with d ≠ 0
      have hd_ne : d ≠ 0 := by
        intro hd0
        have hsq := norm_sq_space n; rw [hn, one_pow, hhr.1, hhr.2] at hsq
        have hn2 : n 2 ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hn2 with h1 | h1
        · exact hHne ((mkPlane_eq_iff _ _ _ _ _ _).mpr (Or.inl ⟨by ext i; fin_cases i <;> simp [normalP, hhr.1, hhr.2, h1], hd0⟩))
        · exact hHne ((mkPlane_eq_iff _ _ _ _ _ _).mpr (Or.inr ⟨by ext i; fin_cases i <;> simp [normalP, hhr.1, hhr.2, h1], by linarith⟩))
      have hn2_abs : |n 2| = 1 := by
        have hsq := norm_sq_space n; rw [hn, one_pow, hhr.1, hhr.2] at hsq
        have : |n 2| ^ 2 = 1 := by rw [sq_abs]; linarith
        nlinarith [abs_nonneg (n 2)]
      let e₁ : Space := vec3 1 0 0
      let e₂ : Space := vec3 0 1 0
      have he₁ : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [e₁]
      have he₂ : ‖e₂‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [e₂]
      have h12 : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, inner_space_eq]
      have hne1 : inner ℝ n e₁ = 0 := by simp [e₁, inner_space_eq, hhr.1]
      have hne2 : inner ℝ n e₂ = 0 := by simp [e₂, inner_space_eq, hhr.2]
      obtain ⟨_, _, hTd_int, hperim⟩ :=
        sectionPerimeter_eq_frontier_of_planeIso KOct_compact KOct_convex
          hn d he₁ he₂ h12 hne1 hne2 hfin
      set φd := planeIso n e₁ e₂ d he₁ he₂ h12
      set Td := φd ⁻¹' (slice KOct (mkPlane n hn d))
      have hd20 : 20 * |d| < 1 := by
        by_contra hge; push Not at hge
        have hsub : Td ⊆ {0} := by
          intro p hp
          have hφp : φd p = vec3 (p 0) (p 1) (d * n 2) := by
            ext i; fin_cases i <;> simp [φd, planeIso_apply, e₁, e₂, hhr.1, hhr.2]
          have hxK : |p 0| + |p 1| + 20 * |d * n 2| ≤ 1 := by simpa [KOct, hφp] using hp.1
          rw [abs_mul, hn2_abs, mul_one] at hxK
          rw [Set.mem_singleton_iff]
          ext i; fin_cases i
          · change p 0 = 0; exact abs_eq_zero.mp (by linarith [abs_nonneg (p 0), abs_nonneg (p 1)])
          · change p 1 = 0; exact abs_eq_zero.mp (by linarith [abs_nonneg (p 0), abs_nonneg (p 1)])
        obtain ⟨p₀, hp₀⟩ := hTd_int
        have hsub_int := interior_mono hsub hp₀
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hsub_int
        have hball : Metric.ball p₀ ε ⊆ {0} := hball.trans interior_subset
        have h1 := hball (show p₀ + vec2 (ε / 2) 0 ∈ Metric.ball p₀ ε by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq,
            Fin.sum_univ_two]
          simp only [vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          rw [Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]; linarith)
        have h2 := hball (Metric.mem_ball_self hε)
        rw [Set.mem_singleton_iff] at h1 h2
        have h3 := congrArg (fun v : Plane2 => v 0) h1
        rw [h2] at h3; simp at h3; linarith
      set r := 1 - 20 * |d|
      have hr0 : 0 < r := by linarith
      have hr1 : r < 1 := by linarith [abs_pos.mpr hd_ne]
      have hTd_eq : Td = {p : Plane2 | |p 0| / r + |p 1| / r ≤ 1} := by
        ext p
        have hφp : φd p = vec3 (p 0) (p 1) (d * n 2) := by
          ext i; fin_cases i <;> simp [φd, planeIso_apply, e₁, e₂, hhr.1, hhr.2]
        have hmemP : inner ℝ n (φd p) = d := by
          rw [hφp, inner_space_eq, hhr.1, hhr.2]
          have hn22 : n 2 ^ 2 = 1 := by rw [← sq_abs, hn2_abs]; norm_num
          simp; linear_combination d * hn22
        change φd p ∈ KOct ∧ inner ℝ n (φd p) = d ↔ |p 0| / r + |p 1| / r ≤ 1
        rw [and_iff_left hmemP, hφp]
        change |p 0| + |p 1| + 20 * |d * n 2| ≤ 1 ↔ |p 0| / r + |p 1| / r ≤ 1
        rw [abs_mul, hn2_abs, mul_one, ← add_div, div_le_one hr0]
        constructor <;> intro h <;> linarith
      rw [hperim, hTd_eq, hausdorffMeasure_one_rhombus hr0 hr0]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      have hrt : √(r ^ 2 + r ^ 2) = r * √2 := by
        rw [show r ^ 2 + r ^ 2 = r ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
      rw [hrt]; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    · -- Non-horizontal plane: reduce to d = 0 via central symmetry!
      have hr_sq : 0 < n 0 ^ 2 + n 1 ^ 2 := by
        by_contra hle; push Not at hle
        exact hhr ⟨by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)],
                   by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]⟩
      by_cases hn2 : n 2 = 0
      · -- Vertical plane: T₀ ⊆ [-1, 1] × [-1/20, 1/20] → support integral ≤ 21 / 5 < 4 * √2
        let e₁ : Space := vec3 (-n 1) (n 0) 0
        let e₂ : Space := vec3 0 0 1
        have hsq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
          have := norm_sq_space n; rw [hn, one_pow, hn2, zero_pow (by norm_num), add_zero] at this
          exact this.symm
        have he₁ : ‖e₁‖ = 1 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
          simp [e₁, Real.norm_eq_abs, sq_abs, show n 1 ^ 2 + n 0 ^ 2 = 1 by linarith]
        have he₂ : ‖e₂‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [e₂]
        have h12 : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, inner_space_eq]
        have hne1 : inner ℝ n e₁ = 0 := by simp [e₁, inner_space_eq]; ring
        have hne2 : inner ℝ n e₂ = 0 := by simp [e₂, inner_space_eq, hn2]
        have hbound := sectionPerimeter_le_zero_support_integral KOct_compact KOct_convex
          (fun x hx => KOct_neg_mem hx) hn d he₁ he₂ h12 hne1 hne2 hfin
        let φ0 := planeIso n e₁ e₂ 0 he₁ he₂ h12
        let T₀ := φ0 ⁻¹' (slice KOct (mkPlane n hn 0))
        have hT0_comp : IsCompact T₀ := by
          have hcl : IsClosed (slice KOct (mkPlane n hn 0)) :=
            KOct_compact.isClosed.inter (mkPlane n hn 0).val.closed_of_finiteDimensional
          exact φ0.isometry.isClosedEmbedding.isCompact_preimage
            (KOct_compact.of_isClosed_subset hcl Set.inter_subset_left)
        have hT0_ne : T₀.Nonempty := by
          have hφ00 : φ0 0 = 0 := by simp [φ0, planeIso_apply]
          exact ⟨0, by rw [hφ00]; simp [KOct], by rw [SetLike.mem_coe, mem_mkPlane_iff, hφ00, inner_zero_right]⟩
        let V : ℕ → Plane2 := fun k =>
          if k = 0 then vec2 1 (1 / 20)
          else if k = 1 then vec2 (-1) (1 / 20)
          else if k = 2 then vec2 (-1) (-1 / 20)
          else if k = 3 then vec2 1 (-1 / 20)
          else vec2 1 (1 / 20)
        have hV_loop : V 4 = V 0 := by simp [V]
        have hdom : ∀ p ∈ T₀, ∀ u : Plane2, ‖u‖ = 1 →
            ∃ k ∈ Finset.range 4, inner ℝ u p ≤ inner ℝ u (V k) + 0 := by
          intro p hp u _
          have hφp : φ0 p = vec3 (-n 1 * p 0) (n 0 * p 0) (p 1) := by
            ext i; fin_cases i <;> simp [φ0, planeIso_apply, e₁, e₂] <;> ring
          have hxK : |-n 1 * p 0| + |n 0 * p 0| + 20 * |p 1| ≤ 1 := by simpa [KOct, hφp] using hp.1
          have hp0_le : |p 0| ≤ 1 := by
            have h1 : |p 0| ^ 2 ≤ (|-n 1 * p 0| + |n 0 * p 0|) ^ 2 := by
              rw [sq_abs]
              have : (|-n 1 * p 0| + |n 0 * p 0|) ^ 2 = (n 0 ^ 2 + n 1 ^ 2) * p 0 ^ 2 +
                  2 * |-n 1 * p 0| * |n 0 * p 0| := by
                have h2 : |-n 1 * p 0| ^ 2 = n 1 ^ 2 * p 0 ^ 2 := by rw [sq_abs]; ring
                have h3 : |n 0 * p 0| ^ 2 = n 0 ^ 2 * p 0 ^ 2 := by rw [sq_abs]; ring
                nlinarith
              rw [this, hsq, one_mul]
              nlinarith [abs_nonneg (-n 1 * p 0), abs_nonneg (n 0 * p 0)]
            have h2 : |-n 1 * p 0| + |n 0 * p 0| ≤ 1 := by linarith [abs_nonneg (p 1)]
            nlinarith [abs_nonneg (p 0), abs_nonneg (-n 1 * p 0), abs_nonneg (n 0 * p 0)]
          have hp1_le : |p 1| ≤ 1 / 20 := by linarith [abs_nonneg (-n 1 * p 0), abs_nonneg (n 0 * p 0)]
          by_cases hu0 : 0 ≤ u 0 <;> by_cases hu1 : 0 ≤ u 1
          · refine ⟨0, by decide, ?_⟩
            simp only [V, ↓reduceIte, add_zero, inner_plane2_eq, vec2_zero, vec2_one]
            nlinarith [(abs_le.mp hp0_le).2, (abs_le.mp hp1_le).2]
          · push Not at hu1; refine ⟨3, by decide, ?_⟩
            simp only [V, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, add_zero, inner_plane2_eq, vec2_zero, vec2_one]
            nlinarith [(abs_le.mp hp0_le).2, (abs_le.mp hp1_le).1]
          · push Not at hu0; refine ⟨1, by decide, ?_⟩
            simp only [V, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, add_zero, inner_plane2_eq,
              vec2_zero, vec2_one]
            nlinarith [(abs_le.mp hp0_le).1, (abs_le.mp hp1_le).2]
          · push Not at hu0 hu1; refine ⟨2, by decide, ?_⟩
            simp only [V, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
              add_zero, inner_plane2_eq, vec2_zero, vec2_one]
            nlinarith [(abs_le.mp hp0_le).1, (abs_le.mp hp1_le).1]
        have hpoly := support_integral_le_polygon_eps hT0_comp hT0_ne V hV_loop hdom
        rw [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hpoly
        have hn01 : ‖V 1 - V 0‖ = 2 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [V]; norm_num
        have hn12 : ‖V 2 - V 1‖ = 1 / 10 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [V]; norm_num
        have hn23 : ‖V 3 - V 2‖ = 2 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [V]; norm_num
        have hn34 : ‖V 4 - V 3‖ = 1 / 10 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [V]; norm_num
        rw [hn01, hn12, hn23, hn34] at hpoly
        have hlt : (21 / 5 : ℝ) < 4 * √2 := by
          have : (14 / 10 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
          linarith
        exact lt_of_le_of_lt hbound ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
      · -- Tilted plane (n 2 ≠ 0, 0 < n 0 ^ 2 + n 1 ^ 2): sign-flip to n' with n' 0 ≥ 0, n' 1 ≥ 0, n' 2 > 0!
        obtain ⟨he₁, he₂, h12, hne1, hne2⟩ := orthoFrame_props hn hr_sq
        have hbound := sectionPerimeter_le_zero_support_integral KOct_compact KOct_convex
          (fun x hx => KOct_neg_mem hx) hn d he₁ he₂ h12 hne1 hne2 hfin
        set s0 : ℝ := if 0 ≤ n 0 then 1 else -1
        set s1 : ℝ := if 0 ≤ n 1 then 1 else -1
        set s2 : ℝ := if 0 ≤ n 2 then 1 else -1
        have hs0 : s0 ^ 2 = 1 := by by_cases h : 0 ≤ n 0 <;> simp [s0, h]
        have hs1 : s1 ^ 2 = 1 := by by_cases h : 0 ≤ n 1 <;> simp [s1, h]
        have hs2 : s2 ^ 2 = 1 := by by_cases h : 0 ≤ n 2 <;> simp [s2, h]
        let Φ := signFlipIso s0 s1 s2 hs0 hs1 hs2
        let n' : Space := Φ n
        have hn' : ‖n'‖ = 1 := by rw [Φ.norm_map, hn]
        have hn'0 : n' 0 = |n 0| := by
          by_cases h : 0 ≤ n 0
          · simp [n', Φ, signFlipIso, s0, h, abs_of_nonneg h]
          · simp [n', Φ, signFlipIso, s0, h, abs_of_neg (not_le.mp h)]
        have hn'1 : n' 1 = |n 1| := by
          by_cases h : 0 ≤ n 1
          · simp [n', Φ, signFlipIso, s1, h, abs_of_nonneg h]
          · simp [n', Φ, signFlipIso, s1, h, abs_of_neg (not_le.mp h)]
        have hn'2 : n' 2 = |n 2| := by
          by_cases h : 0 ≤ n 2
          · simp [n', Φ, signFlipIso, s2, h, abs_of_nonneg h]
          · simp [n', Φ, signFlipIso, s2, h, abs_of_neg (not_le.mp h)]
        let e₁' : Space := Φ (vec3 (-n 1 / √(n 0 ^ 2 + n 1 ^ 2)) (n 0 / √(n 0 ^ 2 + n 1 ^ 2)) 0)
        let e₂' : Space := Φ (vec3 (n 0 * n 2 / √(n 0 ^ 2 + n 1 ^ 2)) (n 1 * n 2 / √(n 0 ^ 2 + n 1 ^ 2)) (-√(n 0 ^ 2 + n 1 ^ 2)))
        have he₁' : ‖e₁'‖ = 1 := by rw [Φ.norm_map]; exact he₁
        have he₂' : ‖e₂'‖ = 1 := by rw [Φ.norm_map]; exact he₂
        have h12' : inner ℝ e₁' e₂' = 0 := by rw [Φ.inner_map_map]; exact h12
        have hne1' : inner ℝ n' e₁' = 0 := by rw [Φ.inner_map_map]; exact hne1
        have hne2' : inner ℝ n' e₂' = 0 := by rw [Φ.inner_map_map]; exact hne2
        have h01' : 0 < n' 0 + n' 1 := by
          rw [hn'0, hn'1]
          by_contra hle; push Not at hle
          exact hhr ⟨abs_eq_zero.mp (by linarith [abs_nonneg (n 0), abs_nonneg (n 1)]),
                     abs_eq_zero.mp (by linarith [abs_nonneg (n 0), abs_nonneg (n 1)])⟩
        have hlt := KOct_tilted_pos_perim hn' (hn'0 ▸ abs_nonneg _) (hn'1 ▸ abs_nonneg _)
          (hn'2 ▸ abs_pos.mpr hn2) h01' he₁' he₂' h12' hne1' hne2'
        -- Show the two Plane2 preimages are IDENTICAL!
        have hTeq : (planeIso n _ _ 0 he₁ he₂ h12) ⁻¹' (slice KOct (mkPlane n hn 0)) =
            (planeIso n' e₁' e₂' 0 he₁' he₂' h12') ⁻¹' (slice KOct (mkPlane n' hn' 0)) := by
          ext p
          have hφ_eq : planeIso n' e₁' e₂' 0 he₁' he₂' h12' p =
              Φ (planeIso n _ _ 0 he₁ he₂ h12 p) := by
            simp only [planeIso_apply, zero_smul, zero_add, map_add, map_smul, e₁', e₂']
          have hK_inv : ∀ x : Space, Φ x ∈ KOct ↔ x ∈ KOct := by
            intro x; change |s0 * x 0| + |s1 * x 1| + 20 * |s2 * x 2| ≤ 1 ↔ |x 0| + |x 1| + 20 * |x 2| ≤ 1
            have ha0 : |s0| = 1 := by by_cases h : 0 ≤ n 0 <;> simp [s0, h]
            have ha1 : |s1| = 1 := by by_cases h : 0 ≤ n 1 <;> simp [s1, h]
            have ha2 : |s2| = 1 := by by_cases h : 0 ≤ n 2 <;> simp [s2, h]
            simp [abs_mul, ha0, ha1, ha2]
          change (planeIso n _ _ 0 he₁ he₂ h12 p ∈ KOct ∧ inner ℝ n (planeIso n _ _ 0 he₁ he₂ h12 p) = 0) ↔
            (planeIso n' e₁' e₂' 0 he₁' he₂' h12' p ∈ KOct ∧ inner ℝ n' (planeIso n' e₁' e₂' 0 he₁' he₂' h12' p) = 0)
          rw [hφ_eq, hK_inv, show n' = Φ n from rfl, Φ.inner_map_map]
        dsimp only at hbound hlt
        rw [hTeq] at hbound
        exact lt_of_le_of_lt hbound ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt)
  · -- Degenerate branch: 2 * ediam (slice KOct H) ≤ 4 < 4 * √2
    rw [sectionPerimeter_eq_of_finrank_ne_two hfin]
    have hdiam : Metric.ediam (slice KOct H) ≤ ENNReal.ofReal 2 := by
      rw [Metric.ediam_le_iff]
      intro x hx y hy
      rw [edist_dist, dist_eq_norm]
      apply ENNReal.ofReal_le_ofReal
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 1 + 1 := add_le_add (KOct_norm_le_one hx.1) (KOct_norm_le_one hy.1)
        _ = 2 := by norm_num
    have hmul : 2 * Metric.ediam (slice KOct H) ≤ ENNReal.ofReal 4 := by
      calc 2 * Metric.ediam (slice KOct H) ≤ 2 * ENNReal.ofReal 2 := mul_le_mul_right hdiam 2
        _ = ENNReal.ofReal 4 := by norm_num
    have hlt : (4 : ℝ) < 4 * √2 := by
      have : (1 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
    exact lt_of_le_of_lt hmul ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt)

end MO511000Proof

theorem OMA.solution : type_of% @OMA.S_mo_511000.main := by
  intro θ hθ
  by_cases hθ0 : θ = 0
  · subst hθ0
    exact ⟨MO511000Proof.KOct, MO511000Proof.planeP, MO511000Proof.planeP,
      MO511000Proof.KOct_compact, MO511000Proof.KOct_convex,
      MO511000Proof.KOct_interior_nonempty, MO511000Proof.KOct_uniqueMax_area,
      MO511000Proof.KOct_uniqueMax_perimeter, MO511000Proof.atAngle_planeP_planeP⟩
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
    have hsin : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [hθ.2, Real.pi_pos])).ne'
    exact ⟨MO511000Proof.KCone θ, MO511000Proof.planeP, MO511000Proof.planeQ θ,
      MO511000Proof.KCone_compact θ, MO511000Proof.KCone_convex θ,
      MO511000Proof.KCone_interior_nonempty hsin,
      MO511000Proof.KCone_uniqueMax_area hθ_pos hθ.2,
      MO511000Proof.KCone_uniqueMax_perimeter hθ hsin,
      MO511000Proof.atAngle_planeP_planeQ hθ.1 hθ.2⟩
