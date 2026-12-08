import OMAStatements.S_mo_427199

open Finset
open scoped BigOperators

namespace OMA.X_mo_427199

noncomputable section

/-- Augmented simplicial chains with coefficients modulo two. -/
abbrev Chain (A : Type*) := Finset A →₀ ZMod 2

private theorem add_self_binary (a : ZMod 2) : a + a = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h, zero_mul]

def simplex {A : Type*} (s : Finset A) : Chain A :=
  Finsupp.single s 1

def dSimplex {A : Type*} (s : Finset A) : Chain A := by
  classical
  exact ∑ x ∈ s, simplex (s.erase x)

def boundary {A : Type*} : Chain A →ₗ[ZMod 2] Chain A :=
  Finsupp.lsum ℕ (fun s => LinearMap.smulRight (LinearMap.id) (dSimplex s))

@[simp] theorem boundary_simplex {A : Type*} (s : Finset A) :
    boundary (simplex s) = dSimplex s := by
  simp [boundary, simplex]

private def coneSimplex {A : Type*} (v : A) (s : Finset A) : Chain A := by
  classical
  exact if v ∈ s then 0 else simplex (insert v s)

def cone {A : Type*} (v : A) : Chain A →ₗ[ZMod 2] Chain A :=
  Finsupp.lsum ℕ (fun s => LinearMap.smulRight (LinearMap.id) (coneSimplex v s))

@[simp] theorem cone_simplex {A : Type*} (v : A) (s : Finset A) :
    cone v (simplex s) = coneSimplex v s := by
  simp [cone, simplex]

theorem boundary_cone_simplex {A : Type*} (v : A) (s : Finset A) :
    boundary (cone v (simplex s)) + cone v (boundary (simplex s)) = simplex s := by
  classical
  simp only [boundary_simplex, cone_simplex]
  by_cases h : v ∈ s
  · rw [show coneSimplex v s = 0 by simp [coneSimplex, h], map_zero, zero_add]
    simp only [dSimplex, map_sum, cone_simplex]
    rw [Finset.sum_eq_single v]
    · simp [coneSimplex, insert_erase h]
    · intro x hx hxv
      simp [coneSimplex, mem_erase.mpr ⟨Ne.symm hxv, h⟩]
    · simp [h]
  · simp only [coneSimplex, h, if_false, boundary_simplex, dSimplex, map_sum, cone_simplex]
    rw [Finset.sum_insert h]
    simp only [erase_insert h]
    rw [add_assoc]
    have hzero : (∑ x ∈ s, simplex ((insert v s).erase x)) +
        (∑ x ∈ s, if v ∈ s.erase x then 0 else simplex (insert v (s.erase x))) = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro x hx
      rw [if_neg (fun h' => h (mem_of_mem_erase h'))]
      have hvx : v ≠ x := fun e => h (e ▸ hx)
      rw [Finset.erase_insert_of_ne hvx]
      ext t
      exact add_self_binary _
    rw [hzero, add_zero]

theorem boundary_cone {A : Type*} (v : A) (c : Chain A) :
    boundary (cone v c) + cone v (boundary c) = c := by
  have h : boundary.comp (cone v) + (cone v).comp boundary = LinearMap.id := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    exact boundary_cone_simplex v s
  exact DFunLike.congr_fun h c

theorem add_self_chain {A : Type*} (c : Chain A) : c + c = 0 := by
  ext s
  exact add_self_binary _

private theorem add_cancel_binary {A : Type*} {a b c : Chain A}
    (h : a + b = c) : a = c + b := by
  rw [← h, add_assoc, add_self_chain, add_zero]

theorem boundary_cone_eq {A : Type*} (v : A) (c : Chain A) :
    boundary (cone v c) = c + cone v (boundary c) :=
  add_cancel_binary (boundary_cone v c)

theorem boundary_squared_simplex {A : Type*} (s : Finset A) :
    boundary (boundary (simplex s)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dSimplex]
  | @insert v s hv ih =>
    rw [show simplex (insert v s) = cone v (simplex s) by simp [coneSimplex, hv]]
    rw [boundary_cone_eq, map_add, boundary_cone_eq, ih, map_zero, add_zero, add_self_chain]

theorem boundary_squared {A : Type*} (c : Chain A) :
    boundary (boundary c) = 0 := by
  have h : (boundary : Chain A →ₗ[ZMod 2] Chain A).comp boundary = 0 := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    exact boundary_squared_simplex s
  exact DFunLike.congr_fun h c

def subdivisionSimplex {A : Type*} (center : Finset A → A) (s : Finset A) : Chain A := by
  classical
  exact if s.Nonempty then
    cone (center s) (∑ x ∈ s.attach, subdivisionSimplex center (s.erase x.val))
  else simplex s
termination_by s.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem x.property

theorem subdivisionSimplex_empty {A : Type*} (center : Finset A → A) :
    subdivisionSimplex center ∅ = simplex ∅ := by
  rw [subdivisionSimplex]
  simp

theorem subdivisionSimplex_nonempty {A : Type*} (center : Finset A → A) (s : Finset A)
    (hs : s.Nonempty) :
    subdivisionSimplex center s =
      (by
        classical
        exact cone (center s) (∑ x ∈ s, subdivisionSimplex center (s.erase x))) := by
  classical
  rw [subdivisionSimplex]
  simp only [hs, if_true]
  congr 1
  exact Finset.sum_attach s (fun x : A => subdivisionSimplex center (s.erase x))

def subdivision {A : Type*} (center : Finset A → A) : Chain A →ₗ[ZMod 2] Chain A :=
  Finsupp.lsum ℕ (fun s => LinearMap.smulRight (LinearMap.id) (subdivisionSimplex center s))

@[simp] theorem subdivision_simplex {A : Type*} (center : Finset A → A) (s : Finset A) :
    subdivision center (simplex s) = subdivisionSimplex center s := by
  simp [subdivision, simplex]

theorem subdivision_cone_boundary {A : Type*} (center : Finset A → A) {s : Finset A}
    (hs : s.Nonempty) :
    subdivision center (simplex s) = cone (center s) (subdivision center (boundary (simplex s))) := by
  classical
  rw [boundary_simplex, dSimplex, map_sum, subdivision_simplex, subdivisionSimplex_nonempty center s hs]
  simp only [subdivision_simplex]

theorem boundary_subdivision_simplex {A : Type*} (center : Finset A → A) (s : Finset A) :
    boundary (subdivision center (simplex s)) = subdivision center (boundary (simplex s)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [subdivisionSimplex_empty, dSimplex, map_zero]
    rw [subdivision_cone_boundary center hs, boundary_cone_eq]
    have h : boundary (subdivision center (boundary (simplex s))) = 0 := by
      calc
        _ = subdivision center (boundary (boundary (simplex s))) := by
          simp only [boundary_simplex, dSimplex, map_sum]
          exact Finset.sum_congr rfl fun x hx => by
            simpa only [boundary_simplex, dSimplex, map_sum] using
              ih (s.erase x) (Finset.erase_ssubset hx)
        _ = 0 := by rw [boundary_squared, map_zero]
    rw [h, map_zero, add_zero]

theorem boundary_subdivision {A : Type*} (center : Finset A → A) (c : Chain A) :
    boundary (subdivision center c) = subdivision center (boundary c) := by
  have h : boundary.comp (subdivision center) = (subdivision center).comp boundary := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    exact boundary_subdivision_simplex center s
  exact DFunLike.congr_fun h c

def labelSimplex {A B : Type*} (f : A → B) (s : Finset A) : Chain B := by
  classical
  exact if Set.InjOn f (s : Set A) then simplex (s.image f) else 0

def label {A B : Type*} (f : A → B) : Chain A →ₗ[ZMod 2] Chain B :=
  Finsupp.lsum ℕ (fun s => LinearMap.smulRight (LinearMap.id) (labelSimplex f s))

@[simp] theorem label_simplex {A B : Type*} (f : A → B) (s : Finset A) :
    label f (simplex s) = labelSimplex f s := by
  simp [label, simplex]

theorem label_cone_simplex {A B : Type*} (f : A → B) (v : A) (s : Finset A) :
    label f (cone v (simplex s)) = cone (f v) (label f (simplex s)) := by
  classical
  simp only [label_simplex, cone_simplex, coneSimplex]
  by_cases hv : v ∈ s
  · by_cases hj : Set.InjOn f (s : Set A)
    · simp [hv, labelSimplex, hj, coneSimplex, Finset.mem_image_of_mem f hv]
    · simp [hv, labelSimplex, hj]
  · by_cases hj : Set.InjOn f (s : Set A)
    · by_cases hm : f v ∈ s.image f
      · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
        have hni : ¬ Set.InjOn f (↑(insert v s) : Set A) := by
          intro h
          exact hv ((h (by simp) (by simpa using Or.inr hx) he.symm) ▸ hx)
        rw [Finset.coe_insert] at hni
        simp [hv, labelSimplex, hj, hm, coneSimplex, hni]
      · have hi : Set.InjOn f (↑(insert v s) : Set A) := by
          rw [Finset.coe_insert]
          intro x hx y hy he
          rcases hx with (rfl | hx) <;> rcases hy with (rfl | hy)
          · rfl
          · exact (hm (Finset.mem_image.mpr ⟨y, hy, he.symm⟩)).elim
          · exact (hm (Finset.mem_image.mpr ⟨x, hx, he⟩)).elim
          · exact hj hx hy he
        rw [Finset.coe_insert] at hi
        simp [hv, labelSimplex, hj, hm, coneSimplex, hi]
    · have hni : ¬ Set.InjOn f (↑(insert v s) : Set A) :=
        fun h => hj (h.mono (by simp))
      rw [Finset.coe_insert] at hni
      simp [hv, labelSimplex, hj, hni]

theorem label_cone {A B : Type*} (f : A → B) (v : A) (c : Chain A) :
    label f (cone v c) = cone (f v) (label f c) := by
  have h : (label f).comp (cone v) = (cone (f v)).comp (label f) := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    exact label_cone_simplex f v s
  exact DFunLike.congr_fun h c

theorem boundary_label_simplex {A B : Type*} (f : A → B) (s : Finset A) :
    boundary (label f (simplex s)) = label f (boundary (simplex s)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [labelSimplex, dSimplex]
  | @insert v s hv ih =>
    rw [show simplex (insert v s) = cone v (simplex s) by simp [coneSimplex, hv]]
    rw [label_cone, boundary_cone_eq, boundary_cone_eq, map_add, label_cone, ih]

theorem boundary_label {A B : Type*} (f : A → B) (c : Chain A) :
    boundary (label f c) = label f (boundary c) := by
  have h : boundary.comp (label f) = (label f).comp boundary := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    exact boundary_label_simplex f s
  exact DFunLike.congr_fun h c

theorem mem_support_simplex {A : Type*} {s t : Finset A} :
    t ∈ (simplex s).support ↔ t = s := by
  simp [simplex]

theorem linear_support {A B : Type*} (F : Chain A →ₗ[ZMod 2] Chain B)
    {c : Chain A} {t : Finset B} (ht : t ∈ (F c).support) :
    ∃ s ∈ c.support, t ∈ (F (simplex s)).support := by
  classical
  by_contra! h
  have hf : F c = ∑ s ∈ c.support, c s • F (simplex s) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp [Finsupp.sum, simplex, ← map_smul]
  apply (Finsupp.mem_support_iff.mp ht)
  rw [hf, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  have hz : F (simplex s) t = 0 :=
    Finsupp.notMem_support_iff.mp (h s hs)
  simp [Finsupp.smul_apply, hz]

theorem linear_support_sum {I A : Type*} (s : Finset I) (f : I → Chain A)
    {t : Finset A} (ht : t ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, t ∈ (f i).support := by
  classical
  by_contra! h
  apply Finsupp.mem_support_iff.mp ht
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  exact Finsupp.notMem_support_iff.mp (h i hi)

theorem mem_subdivision_of_nonempty {A : Type*} (center : Finset A → A)
    {s t : Finset A} (hs : s.Nonempty) (ht : t ∈ (subdivisionSimplex center s).support) :
    ∃ x ∈ s, ∃ u ∈ (subdivisionSimplex center (by classical exact s.erase x)).support,
      center s ∉ u ∧ t = (by classical exact insert (center s) u) := by
  classical
  rw [subdivisionSimplex_nonempty center s hs] at ht
  obtain ⟨u, hu, hut⟩ := linear_support (cone (center s)) ht
  obtain ⟨x, hx, hxu⟩ := linear_support_sum _ _ hu
  by_cases hcu : center s ∈ u
  · simp [coneSimplex, hcu] at hut
  · exact ⟨x, hx, u, hxu, hcu, mem_support_simplex.mp (by simpa [coneSimplex, hcu] using hut)⟩

theorem subdivision_support_card {A : Type*} (center : Finset A → A)
    {s t : Finset A} (ht : t ∈ (subdivisionSimplex center s).support) :
    t.card = s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [subdivisionSimplex_empty, mem_support_simplex] at ht
      simp [ht]
    obtain ⟨x, hx, u, hu, hcu, rfl⟩ := mem_subdivision_of_nonempty center hs ht
    rw [Finset.card_insert_of_notMem hcu, ih _ (Finset.erase_ssubset hx) hu,
      Finset.card_erase_of_mem hx]
    have := Finset.card_pos.mpr hs
    omega

theorem subdivision_support_mem {A : Type*} (center : Finset A → A)
    {s t : Finset A} (ht : t ∈ (subdivisionSimplex center s).support) :
    ∀ p ∈ t, ∃ u ⊆ s, u.Nonempty ∧ p = center u := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [subdivisionSimplex_empty, mem_support_simplex] at ht
      simp [ht]
    obtain ⟨x, hx, u, hu, hcu, rfl⟩ := mem_subdivision_of_nonempty center hs ht
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨s, Finset.Subset.rfl, hs, rfl⟩
    · obtain ⟨w, hw, hne, he⟩ := ih _ (Finset.erase_ssubset hx) hu p hp
      exact ⟨w, hw.trans (Finset.erase_subset _ _), hne, he⟩

def refine {A : Type*} (center : Finset A → A) : ℕ → Chain A →ₗ[ZMod 2] Chain A
  | 0 => LinearMap.id
  | k + 1 => (subdivision center).comp (refine center k)

theorem boundary_refine {A : Type*} (center : Finset A → A) (k : ℕ) (c : Chain A) :
    boundary (refine center k c) = refine center k (boundary c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change boundary (subdivision center (refine center k c)) =
      subdivision center (refine center k (boundary c))
    rw [boundary_subdivision, ih]

theorem refine_support {A : Type*} (center : Finset A → A) (k : ℕ) (s : Finset A)
    (P : Set A) (hs : (s : Set A) ⊆ P)
    (hcenter : ∀ u : Finset A, u.Nonempty → (u : Set A) ⊆ P → center u ∈ P)
    {t : Finset A} (ht : t ∈ (refine center k (simplex s)).support) :
    t.card = s.card ∧ (t : Set A) ⊆ P := by
  induction k generalizing t with
  | zero =>
    change t ∈ (simplex s).support at ht
    rwa [mem_support_simplex.mp ht, eq_self, true_and]
  | succ k ih =>
    change t ∈ (subdivision center (refine center k (simplex s))).support at ht
    obtain ⟨u, hu, hut⟩ := linear_support (subdivision center) ht
    rw [subdivision_simplex] at hut
    obtain ⟨huc, hup⟩ := ih hu
    refine ⟨(subdivision_support_card center hut).trans huc, ?_⟩
    intro a ha
    obtain ⟨w, hw, hne, rfl⟩ := subdivision_support_mem center hut a ha
    exact hcenter w hne (fun _ hx => hup (hw hx))

theorem mem_label_support {A B : Type*} (f : A → B) {s : Finset A} {t : Finset B}
    (ht : t ∈ (label f (simplex s)).support) :
    Set.InjOn f (s : Set A) ∧ t = (by classical exact s.image f) := by
  classical
  rw [label_simplex, labelSimplex] at ht
  split at ht
  · exact ⟨‹_›, mem_support_simplex.mp ht⟩
  · simp at ht

theorem boundary_simplex_ne_zero {A : Type*} {s : Finset A} (hs : s.Nonempty) :
    boundary (simplex s) ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := hs
  intro h
  have hv := congrArg (fun c : Chain A => c (s.erase x)) h
  simp only [boundary_simplex, dSimplex, Finsupp.finsetSum_apply, Finsupp.zero_apply] at hv
  rw [Finset.sum_eq_single x] at hv
  · simp [simplex] at hv
  · intro y hy hyx
    have hne : s.erase x ≠ s.erase y := by
      intro he
      exact (Finset.notMem_erase y s) (he ▸ (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    simp [simplex, hne]
  · exact fun h => (h hx).elim

theorem support_single_smul {A : Type*} (c : Chain A) (s : Finset A)
    (h : ∀ t ∈ c.support, t = s) : c = c s • simplex s := by
  classical
  ext t
  by_cases ht : t = s
  · simp [simplex, ht]
  · have hzero : c t = 0 := Finsupp.notMem_support_iff.mp (fun hc => ht (h t hc))
    simp [simplex, hzero, Ne.symm ht]

/-- A labeling that respects every face has odd degree modulo two. -/
theorem label_refine_face {A B : Type*} (center : Finset A → A) (k : ℕ)
    (g : B ↪ A) (carrier : Finset B → Set A) (f : A → B)
    (hvertex : ∀ s, (↑(s.map g) : Set A) ⊆ carrier s)
    (hcenter : ∀ s (u : Finset A), u.Nonempty → (u : Set A) ⊆ carrier s → center u ∈ carrier s)
    (hlabel : ∀ s p, p ∈ carrier s → f p ∈ s)
    (s : Finset B) :
    label f (refine center k (simplex (s.map g))) = simplex s := by
  classical
  have he (j : ℕ) : refine center j (simplex ∅) = simplex ∅ := by
    induction j with
    | zero => rfl
    | succ j ih => simp [refine, ih, subdivisionSimplex_empty]
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [he, labelSimplex]
    let c := label f (refine center k (simplex (s.map g)))
    have hsupport : ∀ t ∈ c.support, t = s := by
      intro t ht
      obtain ⟨u, hu, hut⟩ := linear_support (label f) ht
      obtain ⟨hinj, rfl⟩ := mem_label_support f hut
      obtain ⟨hcard, hmem⟩ := refine_support center k (s.map g) (carrier s)
        (hvertex s) (hcenter s) hu
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
        exact hlabel s p (hmem hp)
      · rw [Finset.card_image_iff.mpr hinj, hcard, Finset.card_map]
    have hb : boundary c = boundary (simplex s) := by
      dsimp only [c]
      rw [boundary_label, boundary_refine, boundary_simplex, dSimplex, Finset.sum_map]
      simp only [map_sum, boundary_simplex, dSimplex]
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.map_erase]
      exact ih _ (Finset.erase_ssubset hx)
    change c = simplex s
    by_cases hcs : c s = 0
    · have hc : c = 0 := by rw [support_single_smul c s hsupport, hcs, zero_smul]
      exact (boundary_simplex_ne_zero hs (hb.symm.trans (by simp [hc]))).elim
    · have hcs' : c s = 1 := by
        have hf : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        exact (hf _).resolve_left hcs
      rw [support_single_smul c s hsupport, hcs', one_smul]

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mean (s : Finset E) : E :=
  (s.card : ℝ)⁻¹ • ∑ x ∈ s, x

theorem mean_mem_convex {K : Set E} (hK : Convex ℝ K) {s : Finset E}
    (hs : s.Nonempty) (h : (s : Set E) ⊆ K) : mean s ∈ K := by
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hm := hK.centerMass_mem (t := s) (w := fun _ => (1 : ℝ)) (z := id)
    (fun _ _ => zero_le_one) (by simpa using hp) (fun x hx => h hx)
  simpa [Finset.centerMass, mean] using hm

theorem scaled_sum_sub (s : Finset E) (hs : s.Nonempty) (x : E) :
    (s.card : ℝ)⁻¹ • (∑ y ∈ s, (y - x)) = mean s - x := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hn, one_smul, mean]

theorem norm_mean_sub_le {s : Finset E} (hs : s.Nonempty) {x : E} {D : ℝ}
    (h : ∀ y ∈ s, ‖y - x‖ ≤ D) : ‖mean s - x‖ ≤ D := by
  rw [← scaled_sum_sub s hs x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ∑ y ∈ s, ‖y - x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _y ∈ s, D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
    _ = D := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem mean_nested_dist {s t : Finset E} (ht : t.Nonempty)
    (hst : t ⊆ s) {D : ℝ} (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    dist (mean s) (mean t) ≤ ((s.card : ℝ) - t.card) / s.card * D := by
  classical
  have hs : s.Nonempty := ht.mono hst
  rw [dist_eq_norm, ← scaled_sum_sub s hs]
  have hz : ∑ y ∈ t, (y - mean t) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, mean, smul_smul]
    have hn : (t.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ht).ne'
    rw [mul_inv_cancel₀ hn, one_smul, sub_self]
  rw [← Finset.sum_sdiff hst, hz, add_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ∑ y ∈ s \ t, ‖y - mean t‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _y ∈ s \ t, D := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)
      intro y hy
      rw [norm_sub_rev]
      exact norm_mean_sub_le ht (fun x hx => by
        rw [← dist_eq_norm]
        exact h x (hst hx) y (Finset.mem_sdiff.mp hy).1)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hst,
        Nat.cast_sub (Finset.card_le_card hst)]
      ring

theorem subdivision_mesh (N : ℕ) (hN : 0 < N) {s t : Finset E} (hs : s.card ≤ N)
    (ht : t ∈ (subdivisionSimplex mean s).support) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ (1 - (N : ℝ)⁻¹) * D := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [subdivisionSimplex_empty, mem_support_simplex] at ht
      simp [ht]
    obtain ⟨i, hi, u, hu, hmu, rfl⟩ := mem_subdivision_of_nonempty mean hne ht
    have hr : 0 ≤ 1 - (N : ℝ)⁻¹ := by
      have hpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hone : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hinv := inv_le_one_of_one_le₀ hone
      linarith
    have hhead : ∀ z ∈ u, dist (mean s) z ≤ (1 - (N : ℝ)⁻¹) * D := by
      intro z hz
      obtain ⟨v, hv, hvn, rfl⟩ := subdivision_support_mem mean hu z hz
      have hvs := hv.trans (Finset.erase_subset i s)
      apply (mean_nested_dist hvn hvs hd).trans
      apply mul_le_mul_of_nonneg_right _ hD
      have hsc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hne
      have hvc : (1 : ℝ) ≤ v.card := by exact_mod_cast Finset.card_pos.mpr hvn
      have hscN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
      rw [sub_div, div_self hsc.ne', sub_le_sub_iff_left]
      exact (inv_anti₀ hsc hscN).trans
        (by simpa [one_div] using div_le_div_of_nonneg_right hvc hsc.le)
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · simpa only [dist_self] using mul_nonneg hr hD
    · exact hhead y hy
    · rw [dist_comm]
      exact hhead x hx
    · exact ih _ (Finset.erase_ssubset hi)
        ((Finset.card_le_card (Finset.erase_subset i s)).trans hs) hu
        (fun a ha b hb => hd a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)) x hx y hy

end Geometry

theorem refine_mesh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (hN : 0 < N) (k : ℕ) {s t : Finset E} (hs : s.card ≤ N)
    (ht : t ∈ (refine mean k (simplex s)).support)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ (1 - (N : ℝ)⁻¹) ^ k * D := by
  induction k generalizing t with
  | zero =>
    change t ∈ (simplex s).support at ht
    simpa [mem_support_simplex.mp ht] using hd
  | succ k ih =>
    change t ∈ (subdivision mean (refine mean k (simplex s))).support at ht
    obtain ⟨u, hu, hut⟩ := linear_support (subdivision mean) ht
    rw [subdivision_simplex] at hut
    have hc := (refine_support mean k s Set.univ (by simp) (by simp) hu).1
    have hq : 0 ≤ 1 - (N : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hN))
    have hm := subdivision_mesh N hN (hc ▸ hs) hut (mul_nonneg (pow_nonneg hq _) hD) (ih hu)
    simpa [pow_succ', mul_assoc] using hm

section FixedPoint

variable {I : Type*} [Fintype I]

private theorem simplex_coord_choice (x y : stdSimplex ℝ I) :
    ∃ i, 0 < x i ∧ y i ≤ x i := by
  classical
  by_contra! h
  have hle (i : I) : x i ≤ y i := by
    rcases (x.property.1 i).eq_or_lt with hi | hi
    · exact (show x i = 0 from hi.symm).le.trans (y.property.1 i)
    · exact (h i hi).le
  obtain ⟨i, hi⟩ : ∃ i, 0 < x i := by
    by_contra! hzero
    have hz (i : I) : x i = 0 := le_antisymm (hzero i) (x.property.1 i)
    have he : ∑ i, x i = 1 := x.property.2
    simp [hz] at he
  have hsum := Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) => hle i)
    ⟨i, Finset.mem_univ i, h i hi⟩
  have hx : ∑ i, x i = 1 := x.property.2
  have hy : ∑ i, y i = 1 := y.property.2
  rw [hx, hy] at hsum
  exact (lt_irrefl _ hsum)

theorem simplex_fixed_point [Nonempty I] (F : stdSimplex ℝ I → stdSimplex ℝ I) (hF : Continuous F) :
    ∃ x, F x = x := by
  classical
  by_contra! hfixed
  let U (i : I) : Set (stdSimplex ℝ I) := {x | x i < F x i}
  have hU (i : I) : IsOpen (U i) :=
    isOpen_lt ((continuous_apply i).comp continuous_subtype_val)
      ((continuous_apply i).comp (continuous_subtype_val.comp hF))
  have hcover : (Set.univ : Set (stdSimplex ℝ I)) ⊆ ⋃ i, U i := by
    intro x _
    by_contra hx
    have hle (i : I) : F x i ≤ x i :=
      le_of_not_gt (fun hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩))
    have he : ∑ i, F x i = ∑ i, x i := (F x).property.2.trans x.property.2.symm
    have hcoord := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => hle i)).mp he
    apply hfixed x
    apply Subtype.ext
    funext i
    exact hcoord i (Finset.mem_univ i)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  let e : I ↪ (I → ℝ) := ⟨fun i => Pi.single i 1, by
    intro i j hij
    by_contra hne
    have h := congrFun hij i
    change (Pi.single i (1 : ℝ) : I → ℝ) i = (Pi.single j (1 : ℝ) : I → ℝ) i at h
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h
    norm_num at h⟩
  let carrier (v : Finset I) : Set (I → ℝ) :=
    {x ∈ stdSimplex ℝ I | ∀ i ∉ v, x i = 0}
  have hC (v : Finset I) : Convex ℝ (carrier v) := by
    intro x hx y hy a b ha hb hab
    exact ⟨convex_stdSimplex ℝ I hx.1 hy.1 ha hb hab, fun i hi => by
      simp [hx.2 i hi, hy.2 i hi]⟩
  have hv (v : Finset I) : (↑(v.map e) : Set (I → ℝ)) ⊆ carrier v := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    refine ⟨single_mem_stdSimplex ℝ i, ?_⟩
    intro j hj
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    change (Pi.single i (1 : ℝ) : I → ℝ) j = 0
    exact Pi.single_eq_of_ne hji _
  let f (x : I → ℝ) : I :=
    if hx : x ∈ stdSimplex ℝ I then (simplex_coord_choice ⟨x, hx⟩ (F ⟨x,hx⟩)).choose
    else Classical.choice ‹Nonempty I›
  have hf {x : I → ℝ} (hx : x ∈ stdSimplex ℝ I) :
      0 < x (f x) ∧ F ⟨x, hx⟩ (f x) ≤ x (f x) := by
    simp only [f, dif_pos hx]
    exact (simplex_coord_choice ⟨x,hx⟩ (F ⟨x,hx⟩)).choose_spec
  have hlabel (v : Finset I) (x : I → ℝ) (hx : x ∈ carrier v) : f x ∈ v := by
    by_contra h
    exact (ne_of_gt (hf hx.1).1) (hx.2 (f x) h)
  let n := Fintype.card I
  have hn : 0 < n := Fintype.card_pos
  have hq : 1 - (n : ℝ)⁻¹ < 1 := by
    have : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by positivity) hq
  let s := (Finset.univ : Finset I).map e
  have hparity : label f (refine mean k (simplex s)) = simplex (Finset.univ : Finset I) :=
    label_refine_face mean k e carrier f hv
      (fun v _ hu hmem => mean_mem_convex (hC v) hu hmem) hlabel Finset.univ
  have hfull : Finset.univ ∈ (label f (refine mean k (simplex s))).support := by
    rw [hparity, mem_support_simplex]
  obtain ⟨t, ht, htf⟩ := linear_support (label f) hfull
  obtain ⟨_, himage⟩ := mem_label_support f htf
  have hmem : (t : Set (I → ℝ)) ⊆ stdSimplex ℝ I :=
    (refine_support mean k s _ (fun x hx => (hv Finset.univ hx).1)
      (fun _ hne hsub => mean_mem_convex (convex_stdSimplex ℝ I) hne hsub) ht).2
  have hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2 := by
    intro x hx y hy
    have hx' := stdSimplex_subset_closedBall (hv Finset.univ hx).1
    have hy' := stdSimplex_subset_closedBall (hv Finset.univ hy).1
    have ht := dist_triangle x 0 y
    rw [dist_comm 0 y] at ht
    have hxl := Metric.mem_closedBall.mp hx'
    have hyl := Metric.mem_closedBall.mp hy'
    linarith
  have hmesh := refine_mesh n hn k (by simp [s, n]) ht (by norm_num : (0 : ℝ) ≤ 2) hd
  have htne : t.Nonempty := by
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp
      (himage ▸ Finset.mem_univ (Classical.choice ‹Nonempty I›))
    exact ⟨x, hx⟩
  obtain ⟨a, ha⟩ := htne
  obtain ⟨i, hi⟩ := hball ⟨a, hmem ha⟩ trivial
  obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp (himage ▸ Finset.mem_univ i)
  have hdist : dist b a < δ := by
    have hba := hmesh b hb a ha
    linarith
  have hic := hi (Metric.mem_ball.mpr (show dist (⟨b, hmem hb⟩ : stdSimplex ℝ I)
    ⟨a, hmem ha⟩ < δ from hdist))
  have hfc := (hf (hmem hb)).2
  rw [hfb] at hfc
  exact (not_lt_of_ge hfc) hic

end FixedPoint

theorem miranda {I : Type*} [Fintype I] (F : (I → unitInterval) → I → ℝ)
    (hF : Continuous F)
    (hl : ∀ x i, x i = 0 → F x i < 0)
    (hr : ∀ x i, x i = 1 → 0 < F x i) :
    ∃ x, ∀ i, F x i = 0 := by
  classical
  let N : ℝ := Fintype.card I + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let lift (x : I → unitInterval) : stdSimplex ℝ (Option I) :=
    ⟨fun i => match i with
      | none => 1 - ∑ j, ((x j : ℝ) / N)
      | some j => (x j : ℝ) / N, by
      constructor
      · intro i
        cases i with
        | none =>
          dsimp
          rw [← Finset.sum_div]
          have hsum : ∑ j, (x j : ℝ) ≤ N := by
            calc
              _ ≤ ∑ _j : I, (1 : ℝ) := Finset.sum_le_sum fun j _ => (x j).property.2
              _ ≤ N := by simp [N]
          exact sub_nonneg.mpr ((div_le_iff₀ hN).mpr (by simpa using hsum))
        | some j => exact div_nonneg (x j).property.1 hN.le
      · rw [Fintype.sum_option]
        dsimp
        ring⟩
  have hLift : Continuous lift := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i with
    | none =>
      change Continuous (fun x : I → unitInterval => 1 - ∑ j, (x j : ℝ) / N)
      exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
        (continuous_subtype_val.comp (continuous_apply j)).div_const _)
    | some j =>
      exact (continuous_subtype_val.comp (continuous_apply j)).div_const _
  let clamp (r : ℝ) : unitInterval := ⟨min 1 (max 0 r), by constructor <;> simp⟩
  have hClamp : Continuous clamp := by
    apply Continuous.subtype_mk
    exact continuous_const.min (continuous_const.max continuous_id)
  let lower (s : stdSimplex ℝ (Option I)) (i : I) : unitInterval :=
    clamp (N * s (some i))
  have hLower : Continuous lower := by
    apply continuous_pi
    intro i
    exact hClamp.comp (continuous_const.mul ((continuous_apply (some i)).comp continuous_subtype_val))
  have hret (x : I → unitInterval) : lower (lift x) = x := by
    funext i
    apply Subtype.ext
    change min 1 (max 0 (N * ((x i : ℝ) / N))) = (x i : ℝ)
    rw [mul_div_cancel₀ _ hN.ne', max_eq_right (x i).property.1,
      min_eq_right (x i).property.2]
  let step (x : I → unitInterval) (i : I) : unitInterval := clamp ((x i : ℝ) - F x i)
  have hStep : Continuous step := by
    apply continuous_pi
    intro i
    exact hClamp.comp ((continuous_subtype_val.comp (continuous_apply i)).sub
      ((continuous_apply i).comp hF))
  obtain ⟨s, hs⟩ := simplex_fixed_point (lift ∘ step ∘ lower) (hLift.comp (hStep.comp hLower))
  let x := lower s
  have hfix : step x = x := by
    simpa only [Function.comp_apply, hret] using congrArg lower hs
  refine ⟨x, fun i => ?_⟩
  have he := congrArg Subtype.val (congrFun hfix i)
  change min 1 (max 0 ((x i : ℝ) - F x i)) = (x i : ℝ) at he
  have hx0 : 0 < (x i : ℝ) := by
    by_contra! h
    have hzero := le_antisymm h (x i).property.1
    have hh := hl x i (Subtype.ext hzero)
    rw [hzero] at he
    have hpos : (0 : ℝ) < min 1 (max 0 (0 - F x i)) :=
      lt_min one_pos ((by linarith : 0 < 0 - F x i).trans_le (le_max_right _ _))
    exact hpos.ne' he
  have hx1 : (x i : ℝ) < 1 := by
    by_contra! h
    have hone := le_antisymm (x i).property.2 h
    have hh := hr x i (Subtype.ext hone)
    rw [hone] at he
    have hlt : min 1 (max 0 (1 - F x i)) < (1 : ℝ) :=
      (min_le_right _ _).trans_lt (max_lt one_pos (by linarith))
    exact hlt.ne he
  have hmax : max 0 ((x i : ℝ) - F x i) ≤ 1 := by
    by_contra! h
    rw [min_eq_left h.le] at he
    linarith
  rw [min_eq_right hmax] at he
  have harg : 0 ≤ (x i : ℝ) - F x i := by
    by_contra! h
    rw [max_eq_left h.le] at he
    linarith
  rw [max_eq_right harg] at he
  linarith

end
end OMA.X_mo_427199

namespace OMA.X_mo_427199

open Set Function TopologicalSpace
open scoped BigOperators Topology

noncomputable section

abbrev Q := ℕ → unitInterval

structure Separator (i : ℕ) where
  funMap : C(Q, ℝ)
  lower : ∀ x, x i = 0 → funMap x < 0
  upper : ∀ x, x i = 1 → 0 < funMap x

def coordSep (i : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) : Separator i where
  funMap := ⟨fun x => (x i : ℝ) - t, (continuous_subtype_val.comp (continuous_apply i)).sub
    continuous_const⟩
  lower := by intro x h; simpa [h] using neg_neg_of_pos ht
  upper := by intro x h; simpa [h] using sub_pos.mpr ht'

def defaultSep (i : ℕ) : Separator i := coordSep i (t := 1 / 2) (by norm_num) (by norm_num)

def Common (J : Set ℕ) (f : ∀ i, Separator i) : Set Q :=
  {x | ∀ i ∈ J, (f i).funMap x = 0}

/-- Every finite family of prescribed face separators has a common zero in K. -/
def Essential (K : Set Q) (A : Set ℕ) : Prop :=
  ∀ J : Finset ℕ, (J : Set ℕ) ⊆ A → ∀ f : ∀ i, Separator i,
    (K ∩ Common (J : Set ℕ) f).Nonempty

theorem common_closed (J : Set ℕ) (f : ∀ i, Separator i) :
    IsClosed (Common J f) := by
  simpa [Common, Set.ofPred_forall] using
    isClosed_biInter (s := J) (fun i _ => isClosed_eq (f i).funMap.continuous continuous_const)

theorem Essential.nonempty {K : Set Q} {A : Set ℕ} (h : Essential K A) : K.Nonempty := by
  obtain ⟨x, hx, _⟩ := h ∅ (by simp) defaultSep
  exact ⟨x, hx⟩

theorem Essential.on_subset {K : Set Q} {A B : Set ℕ} (h : Essential K A) (hBA : B ⊆ A) :
    Essential K B := fun J hJ f => h J (hJ.trans hBA) f

theorem Essential.on_superset {K L : Set Q} {A : Set ℕ} (h : Essential K A) (hKL : K ⊆ L) :
    Essential L A := fun J hJ f => (h J hJ f).mono (inter_subset_inter_left _ hKL)

theorem Essential.all {K : Set Q} {A : Set ℕ} (h : Essential K A) (hK : IsCompact K)
    (B : Set ℕ) (hB : B ⊆ A) (f : ∀ i, Separator i) :
    (K ∩ Common B f).Nonempty := by
  classical
  let z (i : B) : Set Q := {x | (f i).funMap x = 0}
  have hclosed (i : B) : IsClosed (z i) :=
    isClosed_eq (f i).funMap.continuous continuous_const
  have hne := hK.inter_iInter_nonempty z hclosed (fun t => by
    let T := t.image Subtype.val
    have hT : (T : Set ℕ) ⊆ A := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hB j.property
    obtain ⟨x, hx, hzero⟩ := h T hT f
    refine ⟨x, hx, ?_⟩
    exact mem_iInter₂.mpr fun i hi => hzero i (Finset.mem_image_of_mem _ hi))
  obtain ⟨x, hx, hz⟩ := hne
  exact ⟨x, hx, fun i hi => mem_iInter.mp hz ⟨i, hi⟩⟩

theorem root_essential (r : unitInterval) :
    Essential {x : Q | x 0 = r} {i | i ≠ 0} := by
  classical
  intro J hJ f
  let put (z : J → unitInterval) (i : ℕ) : unitInterval :=
    if hi : i ∈ J then z ⟨i, hi⟩ else r
  have hput : Continuous put := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ J
    · simpa only [put, dif_pos hi] using (continuous_apply (⟨i, hi⟩ : J))
    · simpa only [put, dif_neg hi] using (continuous_const : Continuous fun _ : J → unitInterval => r)
  let F (z : J → unitInterval) (i : J) : ℝ := (f i).funMap (put z)
  obtain ⟨z, hz⟩ := miranda F
    (continuous_pi fun i => (f i).funMap.continuous.comp hput)
    (fun z i h => (f i).lower _ (by simpa [put, i.property] using h))
    (fun z i h => (f i).upper _ (by simpa [put, i.property] using h))
  have h0 : 0 ∉ J := fun h => hJ h rfl
  exact ⟨put z, by simp [put, h0], fun i hi => hz ⟨i, hi⟩⟩

theorem level_closed (i : ℕ) (t : unitInterval) :
    IsClosed {x : Q | x i = t} := isClosed_eq (continuous_apply i) continuous_const

theorem Essential.level {K : Set Q} {A : Set ℕ} (h : Essential K A) {i : ℕ}
    (hi : i ∈ A) (t : unitInterval) (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) < 1) :
    Essential (K ∩ {x | x i = t}) (A \ {i}) := by
  classical
  intro J hJ f
  let g : ∀ j, Separator j := fun j => if hj : j = i then hj ▸ coordSep i ht ht' else f j
  have hsub : (↑(insert i J) : Set ℕ) ⊆ A := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact (hJ hj).1
  obtain ⟨x, hx, hg⟩ := h (insert i J) hsub g
  have hxi := hg i (Finset.mem_insert_self i J)
  change ((g i).funMap x) = 0 at hxi
  simp only [g, dif_pos rfl, coordSep, ContinuousMap.coe_mk] at hxi
  refine ⟨x, ⟨hx, Subtype.ext (sub_eq_zero.mp hxi)⟩, ?_⟩
  intro j hj
  have hne : j ≠ i := (hJ hj).2
  have hh := hg j (Finset.mem_insert_of_mem hj)
  simpa [g, hne] using hh

theorem essential_failure {K : Set Q} {A : Set ℕ} (h : ¬Essential K A) :
    ∃ J : Finset ℕ, (J : Set ℕ) ⊆ A ∧ ∃ f : ∀ i, Separator i,
      ¬ (K ∩ Common (J : Set ℕ) f).Nonempty := by
  rw [Essential] at h
  push Not at h
  simpa [Set.not_nonempty_iff_eq_empty] using h

theorem Essential.union_cases {K L : Set Q} {A A₀ A₁ : Set ℕ}
    (h : Essential (K ∪ L) A) (h₀ : A₀ ⊆ A) (h₁ : A₁ ⊆ A) (hd : Disjoint A₀ A₁) :
    Essential K A₀ ∨ Essential L A₁ := by
  classical
  by_contra! he
  obtain ⟨J₀, hJ₀, f₀, hno₀⟩ := essential_failure he.1
  obtain ⟨J₁, hJ₁, f₁, hno₁⟩ := essential_failure he.2
  let g (i : ℕ) := if i ∈ J₀ then f₀ i else f₁ i
  have hsub : (↑(J₀ ∪ J₁) : Set ℕ) ⊆ A := by
    intro i hi
    exact (Finset.mem_union.mp hi).elim (fun hj => h₀ (hJ₀ hj)) (fun hj => h₁ (hJ₁ hj))
  obtain ⟨x, hx, hg⟩ := h (J₀ ∪ J₁) hsub g
  rcases hx with hx | hx
  · exact hno₀ ⟨x, hx, fun i hi => by
      simpa only [g, if_pos (show i ∈ J₀ from hi)] using hg i (Finset.mem_union_left _ hi)⟩
  · exact hno₁ ⟨x, hx, fun i hi => by
      have hn : i ∉ J₀ := fun hj => Set.disjoint_left.mp hd (hJ₀ hj) (hJ₁ hi)
      simpa [g, hn] using hg i (Finset.mem_union_right _ hi)⟩

theorem split_axes {A : Set ℕ} (hA : A.Infinite) :
    ∃ R : ℕ → Set ℕ, (∀ j, (R j).Infinite ∧ R j ⊆ A) ∧ Pairwise (Disjoint on R) := by
  let : Infinite A := hA.to_subtype
  let e := Infinite.natEmbedding A
  let R (j : ℕ) : Set ℕ := range fun k => (e (Nat.pair j k)).val
  refine ⟨R, fun j => ⟨?_, ?_⟩, ?_⟩
  · apply Set.infinite_range_of_injective
    intro x y h
    have hp : Nat.pairEquiv (j,x) = Nat.pairEquiv (j,y) := e.injective (Subtype.ext h)
    exact congrArg Prod.snd (Nat.pairEquiv.injective hp)
  · rintro _ ⟨k, rfl⟩
    exact (e _).property
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hp : Nat.pairEquiv (i,a) = Nat.pairEquiv (j,b) := e.injective (Subtype.ext hb.symm)
    exact hij (congrArg Prod.fst (Nat.pairEquiv.injective hp))

structure Piece where
  points : Set Q
  closed : IsClosed points
  axes : Set ℕ
  infinite : axes.Infinite
  essential : Essential points axes

def Piece.Below (p q : Piece) : Prop := p.points ⊆ q.points

theorem Piece.nonempty (p : Piece) : p.points.Nonempty := p.essential.nonempty

def start (r : unitInterval) : Piece where
  points := {x | x 0 = r}
  closed := level_closed 0 r
  axes := {i | i ≠ 0}
  infinite := by
    have h : Infinite ℕ := inferInstance
    simpa [Set.compl_singleton_eq] using (Set.finite_singleton (0 : ℕ)).infinite_compl
  essential := root_essential r

theorem sum_weights_pos {I : Type*} [Fintype I] (w r : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) (hr : ∀ i, 0 < r i) :
    0 < ∑ i, w i * r i := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra! h
    have hz (i : I) : w i = 0 := le_antisymm (h i) (hw i)
    simp [hz] at hW
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (hr i).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (hr j)⟩

theorem essential_closed_partition {K : Set Q} {A : Set ℕ} {N : ℕ}
    (e : Essential K A) (L : Fin N → Set Q) (hL : ∀ j, IsClosed (L j))
    (hd : Pairwise (Disjoint on L)) (hcover : K ⊆ ⋃ j, L j) :
    ∃ j, Essential (L j) A := by
  classical
  by_contra! hno
  choose J hJ f hf using fun j => essential_failure (hno j)
  have hc (j : Fin N) : IsClosed (⋃ k : {k : Fin N // k ≠ j}, L k) :=
    isClosed_iUnion_of_finite (fun k => hL k)
  have hdis (j : Fin N) : Disjoint (⋃ k : {k : Fin N // k ≠ j}, L k) (L j) := by
    apply Set.disjoint_left.mpr
    intro x hx hxj
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hd k.property) hk hxj
  choose θ θzero θone θunit using fun j =>
    exists_continuous_zero_one_of_isClosed (hc j) (hL j) (hdis j)
  let W (j : Option (Fin N)) (x : Q) : ℝ := match j with
    | none => max 0 (1 - ∑ k, θ k x)
    | some k => θ k x
  have hW (j : Option (Fin N)) : Continuous (W j) := by
    cases j with
    | none => exact continuous_const.max (continuous_const.sub
        (continuous_finsetSum _ fun k _ => (θ k).continuous))
    | some k => exact (θ k).continuous
  have hW0 (x : Q) (j : Option (Fin N)) : 0 ≤ W j x := by
    cases j with
    | none => exact le_max_left _ _
    | some k => exact (θunit k x).1
  have hWt (x : Q) : 0 < ∑ j, W j x := by
    rw [Fintype.sum_option]
    change 0 < max 0 (1 - ∑ j, θ j x) + ∑ j, θ j x
    linarith [le_max_right (0 : ℝ) (1 - ∑ j, θ j x)]
  let F (j : Option (Fin N)) (i : ℕ) := match j with
    | none => defaultSep i
    | some k => f k i
  let g (i : ℕ) : Separator i :=
    ⟨⟨fun x => ∑ j, W j x * (F j i).funMap x,
      continuous_finsetSum _ fun j _ => (hW j).mul (F j i).funMap.continuous⟩,
     fun x hx => by
      have hp := sum_weights_pos (fun j => W j x) (fun j => -(F j i).funMap x)
        (hW0 x) (hWt x) (fun j => neg_pos.mpr ((F j i).lower x hx))
      change (∑ j, W j x * (F j i).funMap x) < 0
      apply neg_pos.mp
      simpa only [mul_neg, Finset.sum_neg_distrib] using hp,
     fun x hx => sum_weights_pos (fun j => W j x) (fun j => (F j i).funMap x)
        (hW0 x) (hWt x) (fun j => (F j i).upper x hx)⟩
  let B := Finset.univ.biUnion J
  have hB : (B : Set ℕ) ⊆ A := by
    intro i hi
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
    exact hJ j hj
  obtain ⟨x, hx, hg⟩ := e B hB g
  obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcover hx)
  have hθ (k : Fin N) (hk : k ≠ j) : θ k x = 0 := θzero k
    (mem_iUnion.mpr ⟨⟨j, hk.symm⟩, hxj⟩)
  have hWeight : ∑ k, θ k x = 1 := by
    rw [Finset.sum_eq_single j (fun k _ hk => hθ k hk) (by simp)]
    exact θone j hxj
  have heq (i : ℕ) : (g i).funMap x = (f j i).funMap x := by
    change (∑ k, W k x * (F k i).funMap x) = _
    rw [Fintype.sum_option]
    change max 0 (1 - ∑ k, θ k x) * (defaultSep i).funMap x +
      ∑ k, θ k x * (f k i).funMap x = _
    rw [hWeight, sub_self, max_self, zero_mul, zero_add, Finset.sum_eq_single j]
    · rw [show θ j x = 1 from θone j hxj, one_mul]
    · intro k _ hk
      rw [hθ k hk, zero_mul]
    · simp
  exact hf j ⟨x, hxj, fun i hi => (heq i).symm.trans
    (hg i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩))⟩

theorem essential_fiber {K : Set Q} {A : Set ℕ} (e : Essential K A) (hK : IsClosed K)
    (code : K → ℕ → Bool) (hcode : Continuous code) :
    ∃ c : ℕ → Bool, Essential (Subtype.val '' (code ⁻¹' {c})) A := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  by_contra! h
  choose J hJ f hf using fun c => essential_failure (h c)
  let bad (c : ℕ → Bool) : Set (ℕ → Bool) :=
    code '' (Subtype.val ⁻¹' Common (J c : Set ℕ) (f c))
  have hbad (c : ℕ → Bool) : IsClosed (bad c) :=
    ((common_closed _ _).preimage continuous_subtype_val).isCompact.image hcode |>.isClosed
  let U (c : ℕ → Bool) : Opens (ℕ → Bool) := ⟨(bad c)ᶜ, (hbad c).isOpen_compl⟩
  have hU : IsOpenCover U := IsOpenCover.of_sets _ (Set.eq_univ_of_forall (fun c => mem_iUnion.mpr ⟨c, by
    rintro ⟨x, hx, hx'⟩
    exact hf c ⟨x, ⟨x, by simpa using hx', rfl⟩, hx⟩⟩))
  obtain ⟨n, V, hVle, hVcov, hVd⟩ := hU.exists_finite_nonempty_disjoint_clopen_cover
  let L (j : Fin n) : Set Q := Subtype.val '' (code ⁻¹' (V j : Set (ℕ → Bool)))
  have hL (j : Fin n) : IsClosed (L j) :=
    (((V j).isClopen.isClosed.preimage hcode).isCompact.image continuous_subtype_val).isClosed
  have hd : Pairwise (Disjoint on L) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have he : y = x := Subtype.ext hyx
    subst y
    have hsets : Disjoint (V i : Set (ℕ → Bool)) (V j : Set (ℕ → Bool)) := Clopens.coe_disjoint.mpr (hVd hij)
    exact Set.disjoint_left.mp hsets hx hy
  have hcov : K ⊆ ⋃ j, L j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hVcov (mem_univ (code ⟨x,hx⟩)))
    exact mem_iUnion.mpr ⟨j, ⟨⟨x,hx⟩, hj, rfl⟩⟩
  obtain ⟨j, hj⟩ := essential_closed_partition e L hL hd hcov
  obtain ⟨c, hc⟩ := (hVle j).2
  obtain ⟨x, ⟨u, hu, rfl⟩, hzero⟩ := hj (J c) (hJ c) (f c)
  exact hc hu ⟨u, hzero, rfl⟩

structure Test where
  left : Opens Q
  right : Opens Q
  disjoint : Disjoint (left : Set Q) (right : Set Q)

def Test.cover (t : Test) : Set Q := (t.left : Set Q) ∪ t.right

theorem Test.isOpen_cover (t : Test) : IsOpen t.cover := t.left.isOpen.union t.right.isOpen

def Outcome (tests : ℕ → Test) (K : Set Q) : Prop :=
  (∃ j, Disjoint K (tests j).cover) ∨
    ∀ j, K ⊆ (tests j).left ∨ K ⊆ (tests j).right

theorem Outcome.mono {tests : ℕ → Test} {K L : Set Q} (h : Outcome tests K)
    (hLK : L ⊆ K) : Outcome tests L := by
  rcases h with ⟨j, hj⟩ | h
  · exact Or.inl ⟨j, hj.mono_left hLK⟩
  · exact Or.inr (fun j => (h j).imp (hLK.trans) (hLK.trans))

/-- Either the piece misses one test cover or every test makes a constant choice on it. -/
theorem retain_tests (p : Piece) (tests : ℕ → Test) :
    ∃ q : Piece, q.Below p ∧ Outcome tests q.points := by
  classical
  obtain ⟨R, hR, hRd⟩ := split_axes p.infinite
  let B (j : ℕ) := p.points ∩ (tests j).coverᶜ
  have hB (j : ℕ) : IsClosed (B j) := p.closed.inter (tests j).isOpen_cover.isClosed_compl
  by_cases h : ∃ j, Essential (B j) (R (j + 1))
  · obtain ⟨j, hj⟩ := h
    exact ⟨⟨B j, hB j, R (j+1), (hR _).1, hj⟩, inter_subset_left,
      Or.inl ⟨j, Set.disjoint_left.mpr fun _ hx ht => hx.2 ht⟩⟩
  push Not at h
  choose J hJ f hf using fun j => essential_failure (h j)
  let S : Set ℕ := ⋃ j, (J j : Set ℕ)
  have hSA : S ⊆ p.axes := by
    intro i hi
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    exact (hR _).2 (hJ j hj)
  have hdis : Disjoint S (R 0) := by
    apply Set.disjoint_left.mpr
    intro i hi hir
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    exact Set.disjoint_left.mp (hRd (show j+1 ≠ 0 by omega)) (hJ j hj) hir
  let owner (i : ℕ) (hi : i ∈ S) := (mem_iUnion.mp hi).choose
  have howner (i j : ℕ) (hi : i ∈ S) (hij : i ∈ J j) : owner i hi = j := by
    by_contra hn
    have hm : i ∈ J (owner i hi) := (mem_iUnion.mp hi).choose_spec
    have hne : owner i hi + 1 ≠ j + 1 := fun he => hn (Nat.add_right_cancel he)
    exact Set.disjoint_left.mp (hRd hne) (hJ _ hm) (hJ _ hij)
  let K := p.points ∩ ⋂ j, Common (J j : Set ℕ) (f j)
  have hK : IsClosed K := p.closed.inter (isClosed_iInter fun _ => common_closed _ _)
  have he : Essential K (R 0) := by
    intro T hT g
    let gg (i : ℕ) := if hi : i ∈ S then f (owner i hi) i else g i
    have hsub : S ∪ (T : Set ℕ) ⊆ p.axes :=
      union_subset hSA (hT.trans (hR 0).2)
    obtain ⟨x, hx, hh⟩ := p.essential.all p.closed.isCompact _ hsub gg
    refine ⟨x, ⟨hx, mem_iInter.mpr (fun j i hi => ?_)⟩, fun i hi => ?_⟩
    · have hS : i ∈ S := mem_iUnion.mpr ⟨j, hi⟩
      simpa only [gg, dif_pos hS, howner _ _ hS hi] using hh i (Or.inl hS)
    · have hS : i ∉ S := fun his => Set.disjoint_left.mp hdis his (hT hi)
      simpa only [gg, dif_neg hS] using hh i (Or.inr hi)
  have hgood (x : K) (j : ℕ) : x.val ∈ (tests j).cover := by
    by_contra h'
    exact hf j ⟨x, ⟨x.property.1, h'⟩, mem_iInter.mp x.property.2 j⟩
  let code (x : K) (j : ℕ) : Bool := decide (x.val ∈ (tests j).left)
  have hcode : Continuous code := by
    apply continuous_pi
    intro j
    rw [continuous_iff_continuousAt]
    intro x
    rcases hgood x j with hleft | hright
    · apply (continuousAt_const (y := true)).congr
      filter_upwards [((tests j).left.isOpen.preimage continuous_subtype_val).mem_nhds hleft] with y hy
      exact (decide_eq_true hy).symm
    · apply (continuousAt_const (y := false)).congr
      filter_upwards [((tests j).right.isOpen.preimage continuous_subtype_val).mem_nhds hright] with y hy
      exact (decide_eq_false (fun hl => Set.disjoint_left.mp (tests j).disjoint hl hy)).symm
  obtain ⟨c, hc⟩ := essential_fiber he hK code hcode
  let L : Set Q := Subtype.val '' (code ⁻¹' {c})
  have hL : IsClosed L := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    exact ((isClosed_singleton.preimage hcode).isCompact.image continuous_subtype_val).isClosed
  have hLP : L ⊆ p.points := by rintro _ ⟨x, _, rfl⟩; exact x.property.1
  refine ⟨⟨L, hL, R 0, (hR 0).1, hc⟩, hLP, Or.inr (fun j => ?_)⟩
  by_cases hbit : c j = true
  · left
    rintro _ ⟨x, hx, rfl⟩
    have hcodeval := congrFun (show code x = c from hx) j
    exact of_decide_eq_true (hcodeval.trans hbit)
  · right
    rintro _ ⟨x, hx, rfl⟩
    have hcodeval := congrFun (show code x = c from hx) j
    exact (hgood x j).resolve_left (fun hl => hbit (hcodeval.symm.trans (decide_eq_true hl)))

theorem open_has_two {O : Set unitInterval} (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ a ∈ O, ∃ b ∈ O, a < b := by
  obtain ⟨x, hx⟩ := hne
  have h : ∃ y ∈ O, y ≠ x := by
    by_contra! hn
    have hs : O = {x} := Set.Subset.antisymm (fun y hy => hn y hy)
      (Set.singleton_subset_iff.mpr hx)
    have hcl : IsClopen ({x} : Set unitInterval) := ⟨isClosed_singleton, hs ▸ ho⟩
    have hUniv := (isClopen_iff.mp hcl).resolve_left (Set.singleton_nonempty x).ne_empty
    have h0 : (0 : unitInterval) = x := mem_singleton_iff.mp (hUniv ▸ mem_univ _)
    have h1 : (1 : unitInterval) = x := mem_singleton_iff.mp (hUniv ▸ mem_univ _)
    exact zero_ne_one (h0.trans h1.symm)
  obtain ⟨y, hy, hyx⟩ := h
  exact (lt_or_gt_of_ne hyx).elim (fun h => ⟨y,hy,x,hx,h⟩) (fun h => ⟨x,hx,y,hy,h⟩)

theorem retain_gap (p : Piece) (i : ℕ) (O : Set unitInterval)
    (hO : IsOpen O) (hno : O.Nonempty) :
    ∃ (q : Piece) (V : Set unitInterval), q.Below p ∧ V ⊆ O ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ q.points, x i ∉ V := by
  obtain ⟨a, ha, b, hb, hab⟩ := open_has_two hO hno
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨R, hR, hRd⟩ := split_axes p.infinite
  let L := p.points ∩ {x : Q | x i ≤ c}
  let H := p.points ∩ {x : Q | c ≤ x i}
  have he : Essential (L ∪ H) p.axes := p.essential.on_superset (fun x hx => by
    exact (le_total (x i) c).elim (fun h => Or.inl ⟨hx,h⟩) (fun h => Or.inr ⟨hx,h⟩))
  rcases he.union_cases (hR 0).2 (hR 1).2 (hRd zero_ne_one) with h | h
  · refine ⟨⟨L, p.closed.inter (isClosed_le (continuous_apply i) continuous_const),
      R 0, (hR 0).1, h⟩, O ∩ Ioi c, inter_subset_left, inter_subset_left,
      hO.inter isOpen_Ioi, ⟨b, hb, hcb⟩, ?_⟩
    exact fun x hx hV => (not_lt_of_ge (show x i ≤ c from hx.2)) (show c < x i from hV.2)
  · refine ⟨⟨H, p.closed.inter (isClosed_le continuous_const (continuous_apply i)),
      R 1, (hR 1).1, h⟩, O ∩ Iio c, inter_subset_left, inter_subset_left,
      hO.inter isOpen_Iio, ⟨a, ha, hac⟩, ?_⟩
    exact fun x hx hV => (not_lt_of_ge (show c ≤ x i from hx.2)) (show x i < c from hV.2)

theorem retain_gap_finite {I : Type*} (s : Finset I) (p : I → Piece) (i : ℕ)
    (O : Set unitInterval) (hO : IsOpen O) (hno : O.Nonempty) :
    ∃ (qs : I → Piece) (V : Set unitInterval), (∀ j, (qs j).Below (p j)) ∧ V ⊆ O ∧
      IsOpen V ∧ V.Nonempty ∧ ∀ j ∈ s, ∀ x ∈ (qs j).points, x i ∉ V := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p, O, fun _ => subset_rfl, subset_rfl, hO, hno, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨qs, V, hqs, hVsub, hV, hVne, hav⟩ := ih
    obtain ⟨q, W, hq, hWV, hW, hWne, haw⟩ := retain_gap (qs j) i V hV hVne
    let qs' := Function.update qs j q
    refine ⟨qs', W, fun k => ?_, hWV.trans hVsub, hW, hWne, ?_⟩
    · by_cases h : k = j
      · subst k
        simpa [qs', Piece.Below] using hq.trans (hqs j)
      · simpa [qs', h] using hqs k
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa [qs'] using haw
      · have hne : k ≠ j := fun e => hj (e ▸ hk)
        intro x hx hhit
        exact hav k hk x (by simpa [qs', hne] using hx) (hWV hhit)

def branchAxis (p : Piece) : ℕ := p.infinite.nonempty.choose

def branchLevel (b : Bool) : unitInterval :=
  ⟨if b then 2 / 3 else 1 / 3, by cases b <;> norm_num⟩

def branch (p : Piece) (b : Bool) : Piece where
  points := p.points ∩ {x | x (branchAxis p) = branchLevel b}
  closed := p.closed.inter (level_closed _ _)
  axes := p.axes \ {branchAxis p}
  infinite := p.infinite.sdiff (finite_singleton _)
  essential := p.essential.level p.infinite.nonempty.choose_spec (branchLevel b)
    (by cases b <;> norm_num [branchLevel]) (by cases b <;> norm_num [branchLevel])

theorem branch_below (p : Piece) (b : Bool) : (branch p b).Below p := inter_subset_left

theorem branch_disjoint (p : Piece) {b c : Bool} (h : b ≠ c) :
    Disjoint (branch p b).points (branch p c).points := by
  apply Set.disjoint_left.mpr
  intro x hxb hxc
  have hbc : branchLevel b = branchLevel c := hxb.2.symm.trans hxc.2
  have hneq : branchLevel false ≠ branchLevel true := by
    intro he
    have hr := congrArg (fun t : unitInterval => (t : ℝ)) he
    norm_num [branchLevel] at hr
  cases b <;> cases c
  · exact h rfl
  · exact hneq hbc
  · exact hneq hbc.symm
  · exact h rfl

end
end OMA.X_mo_427199

namespace OMA.X_mo_427199

open Set Function TopologicalSpace
open scoped Topology

noncomputable section

abbrev Tests := ℕ → ℕ → Test
abbrev GapRequest := ℕ × countableBasis unitInterval

def TestCompat (T : Set Q) (f : ℕ → Test) : Prop :=
  (∀ j, T ⊆ (f j).cover) ∧
    T.Pairwise (fun x y => ∃ j, x ∈ (f j).left ∧ y ∈ (f j).right)

theorem Outcome.at_most_one {f : ℕ → Test} {T K : Set Q} (h : Outcome f K)
    (hc : TestCompat T f) : (K ∩ T).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  rcases h with ⟨j, hj⟩ | h
  · exact Set.disjoint_left.mp hj hx.1 (hc.1 j hx.2)
  · obtain ⟨j, hl, hr⟩ := hc.2 hx.2 hy.2 hxy
    rcases h j with hL | hR
    · exact Set.disjoint_left.mp (f j).disjoint (hL hy.1) hr
    · exact Set.disjoint_left.mp (f j).disjoint hl (hR hx.1)

def prepare {I : Type*} (p : I → Piece) (tests : ℕ → Test) (j : I) : Piece :=
  (retain_tests (p j) tests).choose

def narrow {I : Type*} [Fintype I] (p : I → Piece) (req : GapRequest) : I → Piece :=
  (retain_gap_finite Finset.univ p req.1 req.2 (isOpen_of_mem_countableBasis req.2.property)
    (nonempty_of_mem_countableBasis req.2.property)).choose

theorem narrow_spec {I : Type*} [Fintype I] (p : I → Piece) (req : GapRequest) :
    ∃ V ⊆ req.2.val, IsOpen V ∧ V.Nonempty ∧ (∀ j, (narrow p req j).Below (p j)) ∧
      ∀ j x, x ∈ (narrow p req j).points → x req.1 ∉ V := by
  obtain ⟨V, hbelow, hsub, hopen, hne, hgap⟩ :=
    (retain_gap_finite Finset.univ p req.1 req.2 (isOpen_of_mem_countableBasis req.2.property)
      (nonempty_of_mem_countableBasis req.2.property)).choose_spec
  exact ⟨V, hsub, hopen, hne, hbelow, fun j => hgap j (Finset.mem_univ _)⟩

abbrev Bits (n : ℕ) := Fin n → Bool

/-- At level n preserve the nth tests and make a gap in the requested coordinate before branching. -/
def tree (tests : Tests) (req : ℕ → GapRequest) (r : unitInterval) :
    (n : ℕ) → Bits n → Piece
  | 0 => fun _ => start r
  | n + 1 => fun b =>
    branch (narrow (prepare (tree tests req r n) (tests n)) (req n)
      (fun i => b i.castSucc)) (b (Fin.last n))

def initialBits (b : ℕ → Bool) (n : ℕ) : Bits n := fun i => b i

theorem path_decreasing (tests : Tests) (req : ℕ → GapRequest) (r : unitInterval) (b : ℕ → Bool) (n : ℕ) :
    (tree tests req r (n+1) (initialBits b (n+1))).Below
      (tree tests req r n (initialBits b n)) := by
  let p := tree tests req r n
  let k := initialBits b n
  let prep := prepare p (tests n)
  have h₁ := branch_below (narrow prep (req n) k) (b n)
  have h₂ := (narrow_spec prep (req n)).choose_spec.2.2.2.1 k
  have h₃ := (retain_tests (p k) (tests n)).choose_spec.1
  exact h₁.trans (h₂.trans h₃)

def path (tests : Tests) (req : ℕ → GapRequest) (r : unitInterval) (b : ℕ → Bool) : Q :=
  (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (tree tests req r n (initialBits b n)).points)
    (path_decreasing tests req r b) (fun n => (tree tests req r n _).nonempty)
    (start r).closed.isCompact (fun n => (tree tests req r n _).closed)).choose

theorem path_mem (tests : Tests) (req : ℕ → GapRequest) (r : unitInterval) (b : ℕ → Bool) (n : ℕ) :
    path tests req r b ∈ (tree tests req r n (initialBits b n)).points := by
  exact Set.mem_iInter.mp (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (tree tests req r n (initialBits b n)).points)
    (path_decreasing tests req r b) (fun n => (tree tests req r n _).nonempty)
    (start r).closed.isCompact (fun n => (tree tests req r n _).closed)).choose_spec n

theorem path_root (tests : Tests) (req : ℕ → GapRequest) (r : unitInterval) (b : ℕ → Bool) :
    path tests req r b 0 = r := path_mem tests req r b 0

theorem path_injective (tests : Tests) (req : ℕ → GapRequest) (r : unitInterval) :
    Injective (path tests req r) := by
  classical
  intro b c h
  by_contra hne
  have hn : ∃ n, b n ≠ c n := by
    by_contra! h
    exact hne (funext h)
  let n := Nat.find hn
  have he : initialBits b n = initialBits c n := by
    funext i
    apply not_not.mp
    exact Nat.find_min hn i.isLt
  have hb := path_mem tests req r b (n+1)
  have hc := path_mem tests req r c (n+1)
  let prep := prepare (tree tests req r n) (tests n)
  let p := narrow prep (req n) (initialBits b n)
  change path tests req r b ∈ (branch p (b n)).points at hb
  change path tests req r c ∈
    (branch (narrow prep (req n) (initialBits c n)) (c n)).points at hc
  rw [← h, ← he] at hc
  exact Set.disjoint_left.mp (branch_disjoint p (Nat.find_spec hn)) hb hc

theorem path_gaps (tests : Tests) (req : ℕ → GapRequest) (r : unitInterval)
    (hreq : Surjective req) (i : ℕ) :
    Dense {t : unitInterval | ∀ b, path tests req r b i ≠ t} := by
  apply (isBasis_countableBasis unitInterval).dense_iff.mpr
  intro O hO hOne
  obtain ⟨n, hn⟩ := hreq (i, ⟨O,hO⟩)
  let prep := prepare (tree tests req r n) (tests n)
  obtain ⟨V, hVsub, hVo, ⟨t, ht⟩, hbel, hgap⟩ := narrow_spec prep (req n)
  have hcoord : (req n).1 = i := congrArg Prod.fst hn
  have hset : (req n).2.val = O := congrArg (fun r : GapRequest => r.2.val) hn
  refine ⟨t, hset ▸ hVsub ht, fun b he => ?_⟩
  have hb := path_mem tests req r b (n+1)
  have hbb : path tests req r b ∈ (narrow prep (req n) (initialBits b n)).points := hb.1
  exact hgap _ _ hbb (by simpa only [hcoord, he] using ht)

theorem path_cover_countable (tests : Tests) (req : ℕ → GapRequest) (r : unitInterval)
    (T : ℕ → Set Q) (hc : ∀ n, TestCompat (T n) (tests n)) :
    (⋃ n, {b : ℕ → Bool | path tests req r b ∈ T n}).Countable := by
  apply Set.countable_iUnion
  intro n
  let p := tree tests req r n
  let prep := prepare p (tests n)
  let E (w : Bits n) := {b : ℕ → Bool | path tests req r b ∈ T n ∧ initialBits b n = w}
  have hE (w : Bits n) : (E w).Subsingleton := by
    intro b hb c hc'
    apply path_injective tests req r
    apply ((retain_tests (p w) (tests n)).choose_spec.2).at_most_one (hc n)
    · exact ⟨hb.2 ▸ ((narrow_spec prep (req n)).choose_spec.2.2.2.1 _
          ((path_mem tests req r b (n+1)).1)), hb.1⟩
    · exact ⟨hc'.2 ▸ ((narrow_spec prep (req n)).choose_spec.2.2.2.1 _
          ((path_mem tests req r c (n+1)).1)), hc'.1⟩
  apply (Set.countable_iUnion (fun w => (hE w).countable)).mono
  intro b hb
  exact mem_iUnion.mpr ⟨initialBits b n, hb, rfl⟩

end
end OMA.X_mo_427199

namespace OMA.X_mo_427199

open Set Function TopologicalSpace
open scoped Topology

noncomputable section

theorem separated_test {T : Set Q} (hT : TotallySeparatedSpace T)
    {x y : Q} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
    ∃ t : Test, T ⊆ t.cover ∧ x ∈ t.left ∧ y ∈ t.right := by
  let a : T := ⟨x, hx⟩
  let b : T := ⟨y, hy⟩
  obtain ⟨U, hU, ha, hb⟩ := totallySeparatedSpace_iff_exists_isClopen.mp hT
    (show a ≠ b from fun h => hne (congrArg Subtype.val h))
  let L : Set Q := Subtype.val '' U
  let R : Set Q := Subtype.val '' Uᶜ
  have h₁ : Disjoint (closure L) R := by
    apply Set.disjoint_left.mpr
    rintro _ hh ⟨z, hz, rfl⟩
    exact hz ((Topology.IsEmbedding.subtypeVal.isInducing.isClosed_iff'.mp hU.isClosed) z hh)
  have h₂ : Disjoint L (closure R) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ hh
    exact (Topology.IsEmbedding.subtypeVal.isInducing.isClosed_iff'.mp hU.compl.isClosed) z hh hz
  obtain ⟨l, r, hlo, hro, hLl, hRr, hdr⟩ :=
    separatedNhds_iff_disjoint.mpr (completely_normal h₁ h₂)
  refine ⟨⟨⟨l,hlo⟩,⟨r,hro⟩,hdr⟩, fun z hz => ?_, hLl ⟨a,ha,rfl⟩, hRr ⟨b,hb,rfl⟩⟩
  by_cases hu : (⟨z,hz⟩ : T) ∈ U
  · exact Or.inl (hLl ⟨⟨z,hz⟩,hu,rfl⟩)
  · exact Or.inr (hRr ⟨⟨z,hz⟩,hu,rfl⟩)

def trivialTest : Test := ⟨⊤, ⊥, by simp⟩

theorem countable_tests (T : Set Q) (hT : TotallySeparatedSpace T) :
    ∃ tests : ℕ → Test, TestCompat T tests := by
  classical
  let admissible := {t : Test | T ⊆ t.cover}
  let box (u : admissible) : Set (Q × Q) := (u.val.left : Set Q) ×ˢ (u.val.right : Set Q)
  obtain ⟨W, hW, hU⟩ := isOpen_iUnion_countable box
    (fun u => u.val.left.isOpen.prod u.val.right.isOpen)
  let : Countable W := hW.to_subtype
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Option W)
  let tests (j : ℕ) : Test := match enum j with
    | none => trivialTest
    | some w => w.val.val
  refine ⟨tests, ⟨fun j => ?_, ?_⟩⟩
  · obtain h | ⟨w,h⟩ := Option.eq_none_or_eq_some (enum j)
    · simp [tests, h, trivialTest, Test.cover]
    · simp only [tests, h]
      exact w.val.property
  · intro x hx y hy hne
    obtain ⟨t, ht, hxt, hyt⟩ := separated_test hT hx hy hne
    have hxy : (x,y) ∈ ⋃ u, box u := mem_iUnion.mpr ⟨⟨t,ht⟩, hxt, hyt⟩
    rw [← hU] at hxy
    obtain ⟨u, hu, hprod⟩ := mem_iUnion₂.mp hxy
    obtain ⟨j, hj⟩ := henum (some ⟨u,hu⟩)
    exact ⟨j, by simpa [tests, hj] using hprod.1, by simpa [tests, hj] using hprod.2⟩

abbrev CodeIndex := ℕ × ℕ × Bool × countableBasis Q

def Test.side (t : Test) (b : Bool) : Opens Q := if b then t.right else t.left

def bitsForCode (c : Tests) (i : CodeIndex) : Bool := by
  classical
  exact decide (i.2.2.2.val ⊆ ((c i.1 i.2.1).side i.2.2.1 : Set Q))

theorem bitsForCode_injective : Injective bitsForCode := by
  classical
  intro c d h
  have hside (n j : ℕ) (b : Bool) :
      (c n j).side b = (d n j).side b := by
    apply SetLike.coe_injective
    ext x
    constructor <;> intro hx
    · obtain ⟨U, hU, hxU, hsub⟩ :=
        (isBasis_countableBasis Q).exists_subset_of_mem_open hx ((c n j).side b).isOpen
      have he := congrFun h (n,j,b,⟨U,hU⟩)
      have hsub' : U ⊆ ((d n j).side b : Set Q) :=
        of_decide_eq_true (he.symm.trans (decide_eq_true hsub))
      exact hsub' hxU
    · obtain ⟨U, hU, hxU, hsub⟩ :=
        (isBasis_countableBasis Q).exists_subset_of_mem_open hx ((d n j).side b).isOpen
      have he := congrFun h (n,j,b,⟨U,hU⟩)
      have hsub' : U ⊆ ((c n j).side b : Set Q) :=
        of_decide_eq_true (he.trans (decide_eq_true hsub))
      exact hsub' hxU
  funext n j
  have hl : (c n j).left = (d n j).left := hside n j false
  have hr : (c n j).right = (d n j).right := hside n j true
  generalize c n j = t at hl hr ⊢
  generalize d n j = u at hl hr ⊢
  cases t
  cases u
  cases hl
  cases hr
  rfl

def packedBits (c : Tests) : ℕ → Bool :=
  Function.extend (Encodable.encode : CodeIndex → ℕ) (bitsForCode c) fun _ => false

/-- A separate first-coordinate Cantor fiber for each sequence of tests. -/
def rootOf (c : Tests) : unitInterval :=
  let z : cantorSet := cantorSetHomeomorphNatToBool.symm (packedBits c)
  ⟨z, cantorSet_subset_unitInterval z.property⟩

theorem rootOf_mem (c : Tests) : (rootOf c : ℝ) ∈ cantorSet :=
  (cantorSetHomeomorphNatToBool.symm _).property

theorem rootOf_injective : Injective rootOf := by
  intro c d h
  have hv : ((cantorSetHomeomorphNatToBool.symm (packedBits c) : cantorSet) : ℝ) =
      ((cantorSetHomeomorphNatToBool.symm (packedBits d) : cantorSet) : ℝ) :=
    congrArg (fun u : unitInterval => (u : ℝ)) h
  have h' := cantorSetHomeomorphNatToBool.symm.injective (Subtype.ext hv)
  apply bitsForCode_injective
  funext i
  have he := congrFun h' (Encodable.encode i)
  simpa only [packedBits, Encodable.encode_injective.extend_apply] using he

theorem dense_cantor_complement : Dense {x : unitInterval | (x : ℝ) ∉ cantorSet} := by
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  by_contra hno
  have hUsub (y : unitInterval) (hy : y ∈ U) : (y : ℝ) ∈ cantorSet :=
    by_contra (fun h => hno ⟨y, hy, h⟩)
  obtain ⟨x,hx⟩ := hUne
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let B := Metric.ball x ε
  have hOrd : B.OrdConnected := by
    refine ⟨fun a ha b hb z hz => ?_⟩
    change dist a x < ε at ha
    change dist b x < ε at hb
    change dist z x < ε
    change |(a : ℝ) - (x : ℝ)| < ε at ha
    change |(b : ℝ) - (x : ℝ)| < ε at hb
    change |(z : ℝ) - (x : ℝ)| < ε
    exact abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le (sub_le_sub_right (show (a : ℝ) ≤ (z : ℝ) from hz.1) _),
      (sub_le_sub_right (show (z : ℝ) ≤ (b : ℝ) from hz.2) _).trans_lt (abs_lt.mp hb).2⟩
  have hB : IsPreconnected B := hOrd.isPreconnected
  obtain ⟨a,ha,b,hb,hab⟩ := open_has_two Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
  have hCant : IsTotallyDisconnected cantorSet := totallyDisconnectedSpace_subtype_iff.mp
    (cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace)
  have hs : (Subtype.val '' B : Set ℝ) ⊆ cantorSet := by
    rintro _ ⟨y,hy,rfl⟩
    exact hUsub _ (hball hy)
  have hpre := hB.image Subtype.val continuous_subtype_val.continuousOn
  have hval := hCant _ hs hpre (mem_image_of_mem Subtype.val ha) (mem_image_of_mem Subtype.val hb)
  exact hab.ne (Subtype.ext hval)

def prefixOf (n : ℕ) (x : Q) : List unitInterval := List.ofFn fun i : Fin n => x i

theorem prefix_head {s : List unitInterval} (hs : s ≠ []) {x : Q}
    (hp : prefixOf s.length x = s) : some (x 0) = s[0]? := by
  have hl : 0 < s.length := List.length_pos_iff.mpr hs
  have hidx : 0 < (prefixOf s.length x).length := by simpa [prefixOf] using hl
  calc
    some (x 0) = (prefixOf s.length x)[0]? := by
      rw [List.getElem?_eq_getElem hidx]
      simp [prefixOf]
    _ = s[0]? := congrArg (fun l : List unitInterval => l[0]?) hp

def deletions (family : Tests → Set Q) (s : List unitInterval) : Set unitInterval :=
  {t | ¬ ∃ c x, x ∈ family c ∧ prefixOf s.length x = s ∧ x s.length = t}

theorem dense_deletions (family : Tests → Set Q)
    (hfirst : ∀ c x, x ∈ family c → x 0 = rootOf c)
    (hgap : ∀ c i, Dense {t : unitInterval | ∀ x ∈ family c, x i ≠ t})
    (s : List unitInterval) : Dense (deletions family s) := by
  classical
  by_cases hs : s = []
  · subst s
    apply dense_cantor_complement.mono
    intro t ht
    rintro ⟨c,x,hx,_,rfl⟩
    exact ht (hfirst c x hx ▸ rootOf_mem c)
  · by_cases h : ∃ c, some (rootOf c) = s[0]?
    · obtain ⟨c, hc⟩ := h
      apply (hgap c s.length).mono
      intro t ht
      rintro ⟨d,x,hx,hp,he⟩
      have hd : some (rootOf d) = s[0]? := (hfirst d x hx) ▸ prefix_head hs hp
      have hdc := rootOf_injective (Option.some.inj (hd.trans hc.symm))
      exact ht x (hdc ▸ hx) he
    · apply dense_univ.mono
      intro t _
      rintro ⟨c,x,hx,hp,he⟩
      exact h ⟨c,(hfirst c x hx) ▸ prefix_head hs hp⟩

theorem binary_sequences_not_countable : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨enum, henum⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := henum (fun i => !(enum i i))
  have he := congrFun hn n
  generalize hval : enum n n = b at he
  cases b <;> cases he

end
end OMA.X_mo_427199

open Set Function TopologicalSpace OMA.X_mo_427199

theorem OMA.X_mo_427199.result :
    ∃ D : List unitInterval → Set unitInterval, (∀ s, Dense (D s)) ∧
    ¬ ∃ T : ℕ → Set (ℕ → unitInterval),
      (⋃ n, T n) = {x | ∀ n, x n ∉ D (List.ofFn fun i : Fin n => x i)} ∧
      ∀ n, TotallySeparatedSpace (T n) := by
  classical
  have : Nonempty GapRequest := by
    obtain ⟨U, hb, _, _⟩ := (isBasis_countableBasis unitInterval).exists_subset_of_mem_open
      (mem_univ (0 : unitInterval)) isOpen_univ
    exact ⟨(0, ⟨U,hb⟩)⟩
  obtain ⟨req, hreq⟩ := exists_surjective_nat GapRequest
  let family (c : Tests) : Set Q := range (path c req (rootOf c))
  have hfirst (c : Tests) (x : Q) (hx : x ∈ family c) : x 0 = rootOf c := by
    obtain ⟨b, rfl⟩ := hx
    exact path_root c req (rootOf c) b
  have hgaps (c : Tests) (i : ℕ) : Dense {t : unitInterval | ∀ x ∈ family c, x i ≠ t} := by
    apply (path_gaps c req (rootOf c) hreq i).mono
    rintro t ht x ⟨b,rfl⟩
    exact ht b
  refine ⟨deletions family, dense_deletions family hfirst hgaps, ?_⟩
  rintro ⟨T, hT, hSep⟩
  choose tests htests using fun n => countable_tests (T n) (hSep n)
  have hHD (c : Tests) (x : Q) (hx : x ∈ family c) :
      x ∈ {x | ∀ n, x n ∉ deletions family (List.ofFn fun i : Fin n => x i)} := by
    intro n hn
    apply hn
    exact ⟨c, x, hx, by simp [prefixOf], by simp⟩
  have hcnt := path_cover_countable tests req (rootOf tests) T htests
  apply binary_sequences_not_countable
  apply Set.countable_univ_iff.mp (hcnt.mono ?_)
  intro b _
  have hx := hHD tests (path tests req (rootOf tests) b) (mem_range_self b)
  rw [← hT] at hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n, hn⟩


theorem OMA.solution : type_of% @OMA.S_mo_427199.main := by
  simpa only [OMA.S_mo_427199.HD] using OMA.X_mo_427199.result
