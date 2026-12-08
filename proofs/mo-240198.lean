import OMAStatements.S_mo_240198

-- Problem: On the omega-limit set of a trajectory converging to a submanifold
-- Upstream: formal-conjectures statements/mo-240198.lean:0 (declaration OMA.S_mo_240198.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Disprove OMA.S_mo_240198.main via an explicit spiral onto S^1 in R^2.

open Filter

private noncomputable def phi (s : ℝ) : ℝ :=
  if 1 ≤ s then s⁻¹ else 2 - s

private lemma hasDerivAt_phi (s : ℝ) :
    HasDerivAt phi (if 1 ≤ s then -(s ^ 2)⁻¹ else -1) s := by
  rcases lt_trichotomy 1 s with hs | rfl | hs
  · have h_ev : phi =ᶠ[nhds s] (fun x : ℝ => x⁻¹) := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      rw [phi, if_pos (le_of_lt (Set.mem_Ioi.mp hx))]
    have hd : HasDerivAt (fun x : ℝ => x⁻¹) (-(s ^ 2)⁻¹) s :=
      hasDerivAt_inv (by linarith)
    simpa [le_of_lt hs] using hd.congr_of_eventuallyEq h_ev
  · have hIci : HasDerivWithinAt phi (-1) (Set.Ici (1 : ℝ)) 1 := by
      have hd : HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(1 ^ 2 : ℝ)⁻¹) (Set.Ici (1 : ℝ)) 1 :=
        (hasDerivAt_inv one_ne_zero).hasDerivWithinAt
      rw [show (-1 : ℝ) = -(1 ^ 2 : ℝ)⁻¹ by norm_num]
      exact hd.congr (fun x hx => by rw [phi, if_pos (Set.mem_Ici.mp hx)]) (by rw [phi, if_pos le_rfl])
    have hIic : HasDerivWithinAt phi (-1) (Set.Iic (1 : ℝ)) 1 := by
      have hsub : HasDerivAt (fun x : ℝ => 2 - x) (0 - 1) (1 : ℝ) :=
        (hasDerivAt_const (1 : ℝ) (2 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
      rw [show (-1 : ℝ) = 0 - 1 by norm_num]
      refine hsub.hasDerivWithinAt.congr (fun x hx => ?_) (by rw [phi, if_pos le_rfl]; norm_num)
      rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hlt
      · rw [phi, if_pos le_rfl]; norm_num
      · rw [phi, if_neg (not_le.mpr hlt)]
    have hunion : HasDerivWithinAt phi (-1) (Set.Ici (1 : ℝ) ∪ Set.Iic 1) 1 :=
      hIci.union hIic
    rw [Set.Ici_union_Iic, hasDerivWithinAt_univ] at hunion
    simpa using hunion
  · have h_ev : phi =ᶠ[nhds s] (fun x : ℝ => 2 - x) := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      rw [phi, if_neg (not_le.mpr (Set.mem_Iio.mp hx))]
    have hsub : HasDerivAt (fun x : ℝ => 2 - x) (0 - 1) s :=
      (hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)
    rw [if_neg (not_le.mpr hs), show (-1 : ℝ) = 0 - 1 by norm_num]
    exact hsub.congr_of_eventuallyEq h_ev

private lemma contDiff_phi : ContDiff ℝ 1 phi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_phi s).differentiableAt, ?_⟩
  have hderiv : deriv phi = fun s : ℝ => if 1 ≤ s then -(s ^ 2)⁻¹ else -1 :=
    funext fun s => (hasDerivAt_phi s).deriv
  rw [hderiv, continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy 1 s with hs | rfl | hs
  · have h_ev : (fun x : ℝ => if 1 ≤ x then -(x ^ 2)⁻¹ else -1) =ᶠ[nhds s] fun x : ℝ => -(x ^ 2)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      rw [if_pos (le_of_lt (Set.mem_Ioi.mp hx))]
    have hca : ContinuousAt (fun x : ℝ => -(x ^ 2)⁻¹) s :=
      ((continuousAt_id.pow 2).inv₀ (by change s ^ 2 ≠ 0; positivity)).neg
    exact hca.congr_of_eventuallyEq h_ev
  · have hIci : ContinuousWithinAt (fun x : ℝ => if 1 ≤ x then -(x ^ 2)⁻¹ else -1) (Set.Ici 1) 1 := by
      have hca : ContinuousWithinAt (fun x : ℝ => -(x ^ 2)⁻¹) (Set.Ici 1) 1 :=
        (((continuousAt_id.pow 2).inv₀ (by change (1 : ℝ) ^ 2 ≠ 0; norm_num)).neg).continuousWithinAt
      exact hca.congr (fun x hx => if_pos (Set.mem_Ici.mp hx)) (by rw [if_pos le_rfl])
    have hIic : ContinuousWithinAt (fun x : ℝ => if 1 ≤ x then -(x ^ 2)⁻¹ else -1) (Set.Iic 1) 1 := by
      have hca : ContinuousWithinAt (fun _ : ℝ => (-1 : ℝ)) (Set.Iic 1) 1 :=
        continuousWithinAt_const
      refine hca.congr (fun x hx => ?_) (by rw [if_pos le_rfl]; norm_num)
      rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hlt
      · rw [if_pos le_rfl]; norm_num
      · rw [if_neg (not_le.mpr hlt)]
    have hunion := hIci.union hIic
    rw [Set.Ici_union_Iic, continuousWithinAt_univ] at hunion
    exact hunion
  · have h_ev : (fun x : ℝ => if 1 ≤ x then -(x ^ 2)⁻¹ else -1) =ᶠ[nhds s] fun _ : ℝ => (-1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      rw [if_neg (not_le.mpr (Set.mem_Iio.mp hx))]
    exact continuousAt_const.congr_of_eventuallyEq h_ev

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240198.main) := by
  intro h
  have h2 := h 2 1 (by norm_num)
  dsimp only at h2
  let E := EuclideanSpace ℝ (Fin 2)
  let F_E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  let e₁ : E := WithLp.toLp 2 ![0, 1]
  let f₀ : F_E := WithLp.toLp 2 ![1]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, Fin.sum_univ_two]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₁, Fin.sum_univ_two]
  have he_inner : inner ℝ e₀ e₁ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₀, e₁, dotProduct, Fin.sum_univ_two]
  have he_inner_comm : inner ℝ e₁ e₀ = 0 := by
    rw [real_inner_comm, he_inner]
  have hf₀_norm : ‖f₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [f₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro hc
    rw [hc, norm_zero] at he₀_norm
    norm_num at he₀_norm
  have hlin_norm : ∀ a b : ℝ, ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he₀_norm, he₁_norm, he_inner, he_inner_comm, starRingEnd_apply,
      star_trivial]
    ring
  have hlin_inner₀ : ∀ a b : ℝ, inner ℝ e₀ (a • e₀ + b • e₁) = a := by
    intro a b
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, he_inner]
    ring
  have hlin_inner₁ : ∀ a b : ℝ, inner ℝ e₁ (a • e₀ + b • e₁) = b := by
    intro a b
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm, he_inner_comm]
    ring
  have hF_decomp : ∀ w : F_E, w = (inner ℝ w f₀) • f₀ := by
    intro w
    ext i
    fin_cases i
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [f₀, dotProduct]
    change w.ofLp 0 = w.ofLp 0 * (!₂[1] : F_E).ofLp 0
    simp
  let ρ : E → ℝ := fun q => ‖q‖ ^ 2 - 1
  let J : E → E := fun q => -(inner ℝ e₁ q) • e₀ + (inner ℝ e₀ q) • e₁
  let X : E → E := fun q => -(ρ q ^ 2 * phi (‖q‖ ^ 2)) • q + ρ q • J q
  let S : Set E := Metric.sphere (0 : E) 1
  have h_norm_sq_cd : ContDiff ℝ ⊤ (fun q : E => ‖q‖ ^ 2) := contDiff_norm_sq ℝ
  have h_rho_cd : ContDiff ℝ ⊤ ρ := h_norm_sq_cd.sub contDiff_const
  have h_X_cd : ContDiff ℝ 1 X := by
    have h_phi_comp : ContDiff ℝ 1 (fun q : E => phi (‖q‖ ^ 2)) :=
      contDiff_phi.comp (h_norm_sq_cd.of_le le_top)
    have h_inner₀ : ContDiff ℝ 1 (fun q : E => inner ℝ e₀ q) :=
      ((innerSL ℝ e₀).contDiff).of_le le_top
    have h_inner₁ : ContDiff ℝ 1 (fun q : E => inner ℝ e₁ q) :=
      ((innerSL ℝ e₁).contDiff).of_le le_top
    have h_J_cd : ContDiff ℝ 1 J :=
      (h_inner₁.neg.smul contDiff_const).add (h_inner₀.smul contDiff_const)
    have h_rho1 : ContDiff ℝ 1 ρ := h_rho_cd.of_le le_top
    have h_coef : ContDiff ℝ 1 (fun q : E => -(ρ q ^ 2 * phi (‖q‖ ^ 2))) :=
      ((h_rho1.pow 2).mul h_phi_comp).neg
    exact (h_coef.smul contDiff_id).add (h_rho1.smul h_J_cd)
  have h_S_compact : IsCompact S := isCompact_sphere (0 : E) 1
  have h_S_mfld : ∀ p ∈ S, ∃ (U : Set E) (F : E → EuclideanSpace ℝ (Fin (2 - 1))) (g : E → ℝ),
      IsOpen U ∧ p ∈ U ∧ (∀ k : ℕ, ContDiffOn ℝ k F U) ∧
      (∀ k : ℕ, ContDiffOn ℝ k g U) ∧ Function.Surjective (fderiv ℝ F p) ∧
      (g p = 0 → Function.Surjective ((fderiv ℝ F p).prod (fderiv ℝ g p))) ∧
      (∀ q ∈ U, q ∈ S ↔ F q = 0 ∧ 0 ≤ g q) := by
    intro p hp
    have hp_norm : ‖p‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hp
    let F : E → F_E := fun q => (‖q‖ ^ 2 - 1) • f₀
    refine ⟨Set.univ, F, fun _ => (1 : ℝ), isOpen_univ, Set.mem_univ p, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      exact ((h_rho_cd.smul contDiff_const).of_le le_top).contDiffOn
    · intro k
      exact contDiffOn_const
    · have hF_deriv : HasFDerivAt F (((2 : ℕ) • innerSL ℝ p).smulRight f₀) p := by
        have h1 : HasFDerivAt (fun q : E => ‖q‖ ^ 2 - 1) ((2 : ℕ) • innerSL ℝ p) p := by
          have h0 : HasFDerivAt (fun q : E => ‖q‖ ^ 2 - 1) ((2 : ℕ) • innerSL ℝ p - 0) p :=
            (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) p)
          rwa [sub_zero] at h0
        exact h1.smul_const f₀
      rw [hF_deriv.fderiv]
      intro w
      refine ⟨((inner ℝ w f₀) / 2) • p, ?_⟩
      change (((2 : ℕ) • innerSL ℝ p) (((inner ℝ w f₀) / 2) • p)) • f₀ = w
      rw [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      change (2 * inner ℝ p (((inner ℝ w f₀) / 2) • p)) • f₀ = w
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hp_norm]
      have hmul : (2 : ℝ) * (inner ℝ w f₀ / 2 * 1 ^ 2) = inner ℝ w f₀ := by ring
      rw [hmul]
      exact (hF_decomp w).symm
    · intro hgp
      exact False.elim (one_ne_zero hgp)
    · intro q _
      have hf₀_ne : f₀ ≠ 0 := by
        intro hc
        rw [hc, norm_zero] at hf₀_norm
        norm_num at hf₀_norm
      simp only [S, Metric.mem_sphere, dist_zero_right, F, smul_eq_zero, hf₀_ne, or_false,
        zero_le_one, and_true, sub_eq_zero]
      constructor
      · intro hq
        rw [hq, one_pow]
      · intro hq
        nlinarith [norm_nonneg q]
  have h_S_orbits : ∀ p ∈ S, ∃ u : ℝ → E, u 0 = p ∧ ((∀ t, u t ∈ S) ∧ (∀ t, HasDerivAt u (X (u t)) t)) := by
    intro p hp
    have hp_norm : ‖p‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hp
    have hXp : X p = 0 := by
      have hρp : ρ p = 0 := by simp [ρ, hp_norm]
      simp [X, hρp]
    refine ⟨fun _ => p, rfl, fun _ => hp, fun t => ?_⟩
    rw [hXp]
    exact hasDerivAt_const t p
  let r : ℝ → ℝ := fun t => Real.sqrt (1 + (2 * t + 1)⁻¹)
  let θ : ℝ → ℝ := fun t => (1 / 2) * Real.log (2 * t + 1)
  let γ : ℝ → E := fun t => (r t * Real.cos (θ t)) • e₀ + (r t * Real.sin (θ t)) • e₁
  have h_γ_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (X (γ t)) (Set.Ici 0) t := by
    intro t ht
    have ht_nonneg : 0 ≤ t := ht
    have h2t1_pos : 0 < 2 * t + 1 := by linarith
    have hr_sq_pos : 0 < 1 + (2 * t + 1)⁻¹ := by positivity
    have hr_pos : 0 < r t := Real.sqrt_pos.mpr hr_sq_pos
    have hr_sq : r t ^ 2 = 1 + (2 * t + 1)⁻¹ := Real.sq_sqrt (le_of_lt hr_sq_pos)
    have hlin : HasDerivAt (fun s : ℝ => 2 * s + 1) 2 t := by
      have h0 := ((hasDerivAt_id t).const_mul (2 : ℝ)).add (hasDerivAt_const t (1 : ℝ))
      rwa [mul_one, add_zero] at h0
    have h_inner_deriv := (hasDerivAt_const t (1 : ℝ)).add (hlin.inv (ne_of_gt h2t1_pos))
    have hr_deriv : HasDerivAt r (-((2 * t + 1) ^ 2)⁻¹ / r t) t := by
      have hsq := h_inner_deriv.sqrt (ne_of_gt hr_sq_pos)
      dsimp only [r]
      rw [show (-((2 * t + 1) ^ 2)⁻¹ / Real.sqrt (1 + (2 * t + 1)⁻¹)) =
          (0 + -2 / (2 * t + 1) ^ 2) / (2 * Real.sqrt (1 + (2 * t + 1)⁻¹)) by field_simp; ring]
      exact hsq
    have hθ_deriv : HasDerivAt θ (2 * t + 1)⁻¹ t := by
      have hlog := (hlin.log (ne_of_gt h2t1_pos)).const_mul (1 / 2 : ℝ)
      dsimp only [θ]
      rw [show (2 * t + 1)⁻¹ = (1 / 2 : ℝ) * (2 / (2 * t + 1)) by field_simp]
      exact hlog
    have hcos_deriv : HasDerivAt (fun s => r s * Real.cos (θ s))
        (-((2 * t + 1) ^ 2)⁻¹ / r t * Real.cos (θ t) - r t * Real.sin (θ t) * (2 * t + 1)⁻¹) t := by
      rw [show (-((2 * t + 1) ^ 2)⁻¹ / r t * Real.cos (θ t) - r t * Real.sin (θ t) * (2 * t + 1)⁻¹) =
          (-((2 * t + 1) ^ 2)⁻¹ / r t) * Real.cos (θ t) + r t * (-Real.sin (θ t) * (2 * t + 1)⁻¹) by ring]
      exact hr_deriv.mul hθ_deriv.cos
    have hsin_deriv : HasDerivAt (fun s => r s * Real.sin (θ s))
        (-((2 * t + 1) ^ 2)⁻¹ / r t * Real.sin (θ t) + r t * Real.cos (θ t) * (2 * t + 1)⁻¹) t := by
      rw [show (-((2 * t + 1) ^ 2)⁻¹ / r t * Real.sin (θ t) + r t * Real.cos (θ t) * (2 * t + 1)⁻¹) =
          (-((2 * t + 1) ^ 2)⁻¹ / r t) * Real.sin (θ t) + r t * (Real.cos (θ t) * (2 * t + 1)⁻¹) by ring]
      exact hr_deriv.mul hθ_deriv.sin
    have hγ_d := (hcos_deriv.smul_const e₀).add (hsin_deriv.smul_const e₁)
    have hγ_norm_sq : ‖γ t‖ ^ 2 = 1 + (2 * t + 1)⁻¹ := by
      rw [hlin_norm]
      have hcs : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
      calc (r t * Real.cos (θ t)) ^ 2 + (r t * Real.sin (θ t)) ^ 2
          = r t ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
        _ = r t ^ 2 * 1 := by rw [hcs]
        _ = 1 + (2 * t + 1)⁻¹ := by rw [mul_one, hr_sq]
    have hρ_val : ρ (γ t) = (2 * t + 1)⁻¹ := by
      simp [ρ, hγ_norm_sq]
    have hφ_val : phi (‖γ t‖ ^ 2) = (r t ^ 2)⁻¹ := by
      have hge : 1 ≤ ‖γ t‖ ^ 2 := by
        rw [hγ_norm_sq]
        linarith [inv_pos.mpr h2t1_pos]
      rw [phi, if_pos hge, hγ_norm_sq, hr_sq]
    have hJ_val : J (γ t) = -(r t * Real.sin (θ t)) • e₀ + (r t * Real.cos (θ t)) • e₁ := by
      simp only [J, γ, hlin_inner₀, hlin_inner₁]
    have hX_eq : X (γ t) =
        (-((2 * t + 1) ^ 2)⁻¹ / r t * Real.cos (θ t) - r t * Real.sin (θ t) * (2 * t + 1)⁻¹) • e₀ +
        (-((2 * t + 1) ^ 2)⁻¹ / r t * Real.sin (θ t) + r t * Real.cos (θ t) * (2 * t + 1)⁻¹) • e₁ := by
      simp only [X, hρ_val, hφ_val, hJ_val, γ]
      have hr_ne : r t ≠ 0 := ne_of_gt hr_pos
      have h2t1_ne : 2 * t + 1 ≠ 0 := ne_of_gt h2t1_pos
      have hc₀ : -((2 * t + 1)⁻¹ ^ 2 * (r t ^ 2)⁻¹) * (r t * Real.cos (θ t)) +
          (2 * t + 1)⁻¹ * -(r t * Real.sin (θ t)) =
          -((2 * t + 1) ^ 2)⁻¹ / r t * Real.cos (θ t) - r t * Real.sin (θ t) * (2 * t + 1)⁻¹ := by
        field_simp
        ring
      have hc₁ : -((2 * t + 1)⁻¹ ^ 2 * (r t ^ 2)⁻¹) * (r t * Real.sin (θ t)) +
          (2 * t + 1)⁻¹ * (r t * Real.cos (θ t)) =
          -((2 * t + 1) ^ 2)⁻¹ / r t * Real.sin (θ t) + r t * Real.cos (θ t) * (2 * t + 1)⁻¹ := by
        field_simp
      rw [← hc₀, ← hc₁]
      module
    rw [← hX_eq] at hγ_d
    exact hγ_d.hasDerivWithinAt
  have hr_tendsto : Tendsto r atTop (nhds 1) := by
    have h2t1 : Tendsto (fun t : ℝ => 2 * t + 1) atTop atTop :=
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun t : ℝ => 1 + (2 * t + 1)⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp h2t1)
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp hinv
    rw [Real.sqrt_one] at hcomp
    exact hcomp
  have h_γ_dist : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∃ p ∈ S, dist (γ t) p < ε := by
    intro ε hε
    have h_ev : ∀ᶠ t in atTop, 0 ≤ t ∧ r t - 1 < ε := by
      refine (eventually_ge_atTop (0 : ℝ)).and ?_
      have hsub : Tendsto (fun t => r t - 1) atTop (nhds (1 - 1)) :=
        hr_tendsto.sub tendsto_const_nhds
      rw [sub_self] at hsub
      exact hsub.eventually (gt_mem_nhds hε)
    filter_upwards [h_ev] with t ⟨ht, hrt⟩
    let p : E := Real.cos (θ t) • e₀ + Real.sin (θ t) • e₁
    refine ⟨p, ?_, ?_⟩
    · have hp_sq : ‖p‖ ^ 2 = 1 := by
        rw [hlin_norm]
        exact Real.cos_sq_add_sin_sq (θ t)
      have hp_norm : ‖p‖ = 1 := by nlinarith [norm_nonneg p]
      simpa [S, Metric.mem_sphere, dist_zero_right] using hp_norm
    · have h2t1_pos : 0 < 2 * t + 1 := by linarith
      have hr_ge : 1 ≤ r t := by
        have h1 : (1 : ℝ) ≤ 1 + (2 * t + 1)⁻¹ := by linarith [inv_pos.mpr h2t1_pos]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + (2 * t + 1)⁻¹) := Real.sqrt_le_sqrt h1
      have hdiff : γ t - p = ((r t - 1) * Real.cos (θ t)) • e₀ + ((r t - 1) * Real.sin (θ t)) • e₁ := by
        simp only [γ, p]
        module
      have hdist_sq : dist (γ t) p ^ 2 = (r t - 1) ^ 2 := by
        rw [dist_eq_norm, hdiff, hlin_norm]
        have hcs : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
        calc ((r t - 1) * Real.cos (θ t)) ^ 2 + ((r t - 1) * Real.sin (θ t)) ^ 2
            = (r t - 1) ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
          _ = (r t - 1) ^ 2 := by rw [hcs, mul_one]
      have hdist : dist (γ t) p = r t - 1 := by
        nlinarith [dist_nonneg (x := γ t) (y := p), hr_ge]
      rw [hdist]
      exact hrt
  obtain ⟨u, ⟨huS, hu_deriv⟩, hu_lim⟩ := h2 X S h_X_cd h_S_compact h_S_mfld h_S_orbits γ h_γ_deriv h_γ_dist
  have hu_const : ∀ t, u t = u 0 := by
    have hderiv_zero : ∀ t, deriv u t = 0 := by
      intro t
      have hu_norm : ‖u t‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using huS t
      have hρu : ρ (u t) = 0 := by simp [ρ, hu_norm]
      have hXu : X (u t) = 0 := by simp [X, hρu]
      rw [(hu_deriv t).deriv, hXu]
    exact fun t => is_const_of_deriv_eq_zero (fun s => (hu_deriv s).differentiableAt) hderiv_zero t 0
  have h_u_lim_eq : ∀ (l : Filter ℝ) [l.NeBot], {p : E | ClusterPt p (Filter.map u l)} = {u 0} := by
    intro l _
    have hmap : Filter.map u l = pure (u 0) := by
      have : u = fun _ => u 0 := funext hu_const
      rw [this, Filter.map_const]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hmap]
    constructor
    · intro hp
      have : (nhds p ⊓ pure (u 0)).NeBot := hp
      exact tendsto_nhds_unique (f := id) inf_le_left (inf_le_right.trans (pure_le_nhds (u 0)))
    · rintro rfl
      exact neBot_of_le (le_inf (pure_le_nhds (u 0)) le_rfl)
  have he₀_in : e₀ ∈ {p : E | ClusterPt p (Filter.map γ atTop)} := by
    let a : ℕ → ℝ := fun k => (Real.exp (4 * (k : ℝ) * Real.pi) - 1) / 2
    have ha_atTop : Tendsto a atTop atTop := by
      have hexp : Tendsto (fun k : ℕ => Real.exp (4 * (k : ℝ) * Real.pi)) atTop atTop := by
        refine Real.tendsto_exp_atTop.comp ?_
        have h4pi : 0 < 4 * Real.pi := by positivity
        convert (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop h4pi using 1
        ext k
        ring
      have hlin := (hexp.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
      convert hlin using 1
      ext k
      simp only [a]
      ring
    have hγa : ∀ k : ℕ, γ (a k) = r (a k) • e₀ := by
      intro k
      have h2a1 : 2 * a k + 1 = Real.exp (4 * (k : ℝ) * Real.pi) := by
        simp [a]
        ring
      have hθa1 : θ (a k) = (k : ℝ) * (2 * Real.pi) := by
        simp [θ, h2a1, Real.log_exp]
        ring
      have hθa2 : θ (a k) = ((2 * k : ℕ) : ℝ) * Real.pi := by
        rw [hθa1]
        push_cast
        ring
      have hcos : Real.cos (θ (a k)) = 1 := by
        rw [hθa1, Real.cos_nat_mul_two_pi]
      have hsin : Real.sin (θ (a k)) = 0 := by
        rw [hθa2, Real.sin_nat_mul_pi]
      simp [γ, hcos, hsin]
    have h_tendsto : Tendsto (γ ∘ a) atTop (nhds e₀) := by
      have hr_a : Tendsto (fun k => r (a k)) atTop (nhds 1) := hr_tendsto.comp ha_atTop
      have hsm : Tendsto (fun k => r (a k) • e₀) atTop (nhds ((1 : ℝ) • e₀)) :=
        hr_a.smul_const e₀
      rw [one_smul] at hsm
      exact hsm.congr (fun k => (hγa k).symm)
    have hle1 : Filter.map (γ ∘ a) atTop ≤ Filter.map γ atTop := by
      rw [← Filter.map_map]
      exact Filter.map_mono ha_atTop
    have hle2 : Filter.map (γ ∘ a) atTop ≤ nhds e₀ := h_tendsto
    exact neBot_of_le (le_inf hle2 hle1)
  have hneg_e₀_in : -e₀ ∈ {p : E | ClusterPt p (Filter.map γ atTop)} := by
    let b : ℕ → ℝ := fun k => (Real.exp ((4 * (k : ℝ) + 2) * Real.pi) - 1) / 2
    have hb_atTop : Tendsto b atTop atTop := by
      have hexp : Tendsto (fun k : ℕ => Real.exp ((4 * (k : ℝ) + 2) * Real.pi)) atTop atTop := by
        refine Real.tendsto_exp_atTop.comp ?_
        have h4pi : 0 < 4 * Real.pi := by positivity
        have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop h4pi
        have ha := hm.atTop_add (tendsto_const_nhds (x := 2 * Real.pi))
        convert ha using 1
        ext k
        ring
      have hlin := (hexp.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
      convert hlin using 1
      ext k
      simp only [b]
      ring
    have hγb : ∀ k : ℕ, γ (b k) = -(r (b k)) • e₀ := by
      intro k
      have h2b1 : 2 * b k + 1 = Real.exp ((4 * (k : ℝ) + 2) * Real.pi) := by
        simp [b]
        ring
      have hθb1 : θ (b k) = (k : ℝ) * (2 * Real.pi) + Real.pi := by
        simp [θ, h2b1, Real.log_exp]
        ring
      have hθb2 : θ (b k) = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by
        rw [hθb1]
        push_cast
        ring
      have hcos : Real.cos (θ (b k)) = -1 := by
        rw [hθb1, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
      have hsin : Real.sin (θ (b k)) = 0 := by
        rw [hθb2, Real.sin_nat_mul_pi]
      simp [γ, hcos, hsin]
    have h_tendsto : Tendsto (γ ∘ b) atTop (nhds (-e₀)) := by
      have hr_b : Tendsto (fun k => -(r (b k))) atTop (nhds (-1)) :=
        (hr_tendsto.comp hb_atTop).neg
      have hsm : Tendsto (fun k => (-(r (b k))) • e₀) atTop (nhds ((-1 : ℝ) • e₀)) :=
        hr_b.smul_const e₀
      rw [neg_one_smul] at hsm
      exact hsm.congr (fun k => (hγb k).symm)
    have hle1 : Filter.map (γ ∘ b) atTop ≤ Filter.map γ atTop := by
      rw [← Filter.map_map]
      exact Filter.map_mono hb_atTop
    have hle2 : Filter.map (γ ∘ b) atTop ≤ nhds (-e₀) := h_tendsto
    exact neBot_of_le (le_inf hle2 hle1)
  have h_eq_sing : {p : E | ClusterPt p (Filter.map γ atTop)} = {u 0} := by
    rcases hu_lim with htop | hbot
    · rw [htop, h_u_lim_eq atTop]
    · rw [hbot, h_u_lim_eq atBot]
  rw [h_eq_sing] at he₀_in hneg_e₀_in
  have h1 : e₀ = u 0 := he₀_in
  have h2_eq : -e₀ = u 0 := hneg_e₀_in
  have h_eq_neg : e₀ = -e₀ := h1.trans h2_eq.symm
  have h_twice : (2 : ℝ) • e₀ = 0 := by
    calc (2 : ℝ) • e₀ = e₀ + e₀ := two_smul ℝ e₀
      _ = e₀ + -e₀ := by nth_rw 2 [h_eq_neg]
      _ = 0 := add_neg_cancel e₀
  rcases smul_eq_zero.mp h_twice with hzero | hzero
  · norm_num at hzero
  · exact he₀_ne hzero
