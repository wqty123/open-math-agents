import Mathlib

open Finset

section EvenFactorization

/-- Explicit inverse of `2` in `ZMod (2 * t + 1)`: `2 * (t + 1) = (2 * t + 1) + 1 = 1`. -/
theorem two_mul_invZMod (t : ℕ) :
    (2 : ZMod (2 * t + 1)) * (t + 1 : ZMod (2 * t + 1)) = 1 := by
  have h0 : ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self (2 * t + 1)
  have h1 : (2 : ZMod (2 * t + 1)) * (t + 1 : ZMod (2 * t + 1)) =
      ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) + 1 := by
    push_cast
    ring
  rw [h1, h0, zero_add]

/-- Fixed-point-free involution on `Option (ZMod (2 * t + 1))` for color `s`. -/
def mateZMod (t : ℕ) (s : ZMod (2 * t + 1)) :
    Option (ZMod (2 * t + 1)) → Option (ZMod (2 * t + 1))
  | none => some s
  | some x => if x = s then none else some (2 * s - x)

theorem mateZMod_involutive (t : ℕ) (s : ZMod (2 * t + 1))
    (u : Option (ZMod (2 * t + 1))) :
    mateZMod t s (mateZMod t s u) = u := by
  cases u with
  | none => simp [mateZMod]
  | some x =>
    by_cases hxs : x = s
    · subst hxs; simp [mateZMod]
    · have hne : 2 * s - x ≠ s := by
        intro heq
        apply hxs
        calc x = 2 * s - (2 * s - x) := by ring
          _ = 2 * s - s := by rw [heq]
          _ = s := by ring
      simp only [mateZMod, hxs, hne, ↓reduceIte]
      congr 1
      ring

theorem mateZMod_ne_self (t : ℕ) (s : ZMod (2 * t + 1))
    (u : Option (ZMod (2 * t + 1))) :
    mateZMod t s u ≠ u := by
  cases u with
  | none => simp [mateZMod]
  | some x =>
    by_cases hxs : x = s
    · subst hxs; simp [mateZMod]
    · simp only [mateZMod, hxs, ↓reduceIte, ne_eq, Option.some.injEq]
      intro heq
      have hdiff : (2 : ZMod (2 * t + 1)) * (s - x) = 0 := by
        calc (2 : ZMod (2 * t + 1)) * (s - x) = (2 * s - x) - x := by ring
          _ = x - x := by rw [heq]
          _ = 0 := sub_self x
      have hzero : s - x = 0 := by
        calc s - x = 1 * (s - x) := (one_mul _).symm
          _ = ((2 : ZMod (2 * t + 1)) * (t + 1 : ZMod (2 * t + 1))) * (s - x) := by
              rw [two_mul_invZMod t]
          _ = (t + 1 : ZMod (2 * t + 1)) * ((2 : ZMod (2 * t + 1)) * (s - x)) := by ring
          _ = 0 := by rw [hdiff, mul_zero]
      exact hxs (sub_eq_zero.mp hzero).symm

theorem existsUnique_mateZMod {t : ℕ} {u v : Option (ZMod (2 * t + 1))} (huv : u ≠ v) :
    ∃! s : ZMod (2 * t + 1), mateZMod t s u = v := by
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some y =>
      refine ⟨y, by simp [mateZMod], fun s hs => ?_⟩
      simpa [mateZMod] using hs
  | some x =>
    cases v with
    | none =>
      refine ⟨x, by simp [mateZMod], fun s hs => ?_⟩
      by_cases hxs : x = s
      · exact hxs.symm
      · simp [mateZMod, hxs] at hs
    | some y =>
      have hxy : x ≠ y := fun h => huv (congrArg some h)
      let s₀ : ZMod (2 * t + 1) := (t + 1 : ZMod (2 * t + 1)) * (x + y)
      have h2s₀ : 2 * s₀ = x + y := by
        calc (2 : ZMod (2 * t + 1)) * s₀
            = ((2 : ZMod (2 * t + 1)) * (t + 1 : ZMod (2 * t + 1))) * (x + y) := by ring
          _ = 1 * (x + y) := by rw [two_mul_invZMod t]
          _ = x + y := one_mul _
      have hxs₀ : x ≠ s₀ := by
        intro h0
        apply hxy
        have : 2 * x = x + y := h0 ▸ h2s₀
        calc x = 2 * x - x := by ring
          _ = (x + y) - x := by rw [this]
          _ = y := by ring
      refine ⟨s₀, ?_, ?_⟩
      · simp only [mateZMod, hxs₀, ↓reduceIte, Option.some.injEq]
        calc 2 * s₀ - x = (x + y) - x := by rw [h2s₀]
          _ = y := by ring
      · intro s hs
        by_cases hxs : x = s
        · simp [mateZMod, hxs] at hs
        · simp only [mateZMod, hxs, ↓reduceIte, Option.some.injEq] at hs
          have hsum : 2 * s = x + y := by
            calc 2 * s = x + (2 * s - x) := by ring
              _ = x + y := by rw [hs]
          calc s = 1 * s := (one_mul s).symm
            _ = ((2 : ZMod (2 * t + 1)) * (t + 1 : ZMod (2 * t + 1))) * s := by
                rw [two_mul_invZMod t]
            _ = (t + 1 : ZMod (2 * t + 1)) * (2 * s) := by ring
            _ = (t + 1 : ZMod (2 * t + 1)) * (x + y) := by rw [hsum]

/-- Every finite vertex set `W : Finset V` of even size `r ≥ 2` admits a 1-factorization of
`W.powersetCard 2` into `r - 1` pairwise disjoint perfect matchings `F : Fin (r - 1) → Finset (Finset V)`. -/
theorem exists_perfect_matching_factorization {V : Type*} [DecidableEq V]
    (W : Finset V) (hr2 : 2 ≤ W.card) (heven : Even W.card) :
    ∃ F : Fin (W.card - 1) → Finset (Finset V),
      (∀ i, F i ⊆ W.powersetCard 2) ∧
      (∀ i, (F i : Set (Finset V)).PairwiseDisjoint id) ∧
      (∀ i, (F i).biUnion id = W) ∧
      (∀ i, (F i).card = W.card / 2) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁) (F i₂)) ∧
      (univ.biUnion F = W.powersetCard 2) := by
  classical
  rcases heven with ⟨m, hm_eq⟩
  have hm1 : 1 ≤ m := by omega
  let t := m - 1
  have hWcard : W.card = 2 * t + 2 := by omega
  have : NeZero (2 * t + 1) := ⟨by omega⟩
  have hcard_opt : Fintype.card W = Fintype.card (Option (ZMod (2 * t + 1))) := by
    rw [Fintype.card_coe, hWcard, Fintype.card_option, ZMod.card]
  let eW : W ≃ Option (ZMod (2 * t + 1)) := Fintype.equivOfCardEq hcard_opt
  have hcard_col : Fintype.card (Fin (W.card - 1)) = Fintype.card (ZMod (2 * t + 1)) := by
    rw [Fintype.card_fin, ZMod.card, hWcard]
    omega
  let eCol : Fin (W.card - 1) ≃ ZMod (2 * t + 1) := Fintype.equivOfCardEq hcard_col
  let partner : Fin (W.card - 1) → W → W := fun i x =>
    eW.symm (mateZMod t (eCol i) (eW x))
  have hpart_inv : ∀ i x, partner i (partner i x) = x := by
    intro i x
    simp [partner, mateZMod_involutive]
  have hpart_ne : ∀ i x, (partner i x : V) ≠ x.1 := by
    intro i x heq
    have hsub : partner i x = x := Subtype.ext heq
    have : eW (partner i x) = eW x := congrArg eW hsub
    simp only [partner, Equiv.apply_symm_apply] at this
    exact mateZMod_ne_self t (eCol i) (eW x) this
  let F : Fin (W.card - 1) → Finset (Finset V) := fun i =>
    W.attach.image (fun x => ({x.1, (partner i x).1} : Finset V))
  have hF_sub : ∀ i, F i ⊆ W.powersetCard 2 := by
    intro i p hp
    rcases mem_image.mp hp with ⟨x, _, rfl⟩
    rw [mem_powersetCard]
    refine ⟨?_, card_pair (hpart_ne i x).symm⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact x.2
    · exact (partner i x).2
  have hF_pw : ∀ i, (F i : Set (Finset V)).PairwiseDisjoint id := by
    intro i p₁ hp₁ p₂ hp₂ hne
    rw [mem_coe] at hp₁ hp₂
    rcases mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
    rcases mem_image.mp hp₂ with ⟨x₂, _, rfl⟩
    rw [Function.onFun, id_eq, id_eq, disjoint_left]
    intro z hz1 hz2
    apply hne
    simp only [mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with hx2 | hy2
    · have hx : x₁ = x₂ := Subtype.ext hx2
      subst hx; rfl
    · have hx : x₁ = partner i x₂ := Subtype.ext hy2
      subst hx
      rw [hpart_inv, pair_comm]
    · have hy : partner i x₁ = x₂ := Subtype.ext hx2
      have hx : x₁ = partner i x₂ := by rw [← hy, hpart_inv]
      subst hx
      rw [hpart_inv, pair_comm]
    · have hy : partner i x₁ = partner i x₂ := Subtype.ext hy2
      have hx : x₁ = x₂ := by rw [← hpart_inv i x₁, hy, hpart_inv]
      subst hx; rfl
  have hF_bi : ∀ i, (F i).biUnion id = W := by
    intro i
    apply Subset.antisymm
    · intro z hz
      rcases mem_biUnion.mp hz with ⟨p, hp, hzp⟩
      exact (mem_powersetCard.mp (hF_sub i hp)).1 hzp
    · intro z hz
      refine mem_biUnion.mpr ⟨{z, (partner i ⟨z, hz⟩).1}, ?_, by simp⟩
      exact mem_image.mpr ⟨⟨z, hz⟩, mem_attach _ _, rfl⟩
  have hF_card : ∀ i, (F i).card = W.card / 2 := by
    intro i
    have hsum : W.card = 2 * (F i).card := by
      calc W.card = ((F i).biUnion id).card := by rw [hF_bi i]
        _ = ∑ p ∈ F i, p.card := card_biUnion (hF_pw i)
        _ = ∑ _p ∈ F i, 2 := sum_congr rfl fun p hp => (mem_powersetCard.mp (hF_sub i hp)).2
        _ = (F i).card * 2 := by simp
        _ = 2 * (F i).card := Nat.mul_comm _ _
    omega
  have hF_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁) (F i₂) := by
    intro i₁ i₂ hne
    rw [disjoint_left]
    intro p hp1 hp2
    rcases mem_image.mp hp1 with ⟨x₁, _, rfl⟩
    rcases mem_image.mp hp2 with ⟨x₂, _, heq⟩
    have hx1_in : x₁.1 ∈ ({x₂.1, (partner i₂ x₂).1} : Finset V) :=
      heq ▸ mem_insert_self x₁.1 _
    have hy1_in : (partner i₁ x₁).1 ∈ ({x₂.1, (partner i₂ x₂).1} : Finset V) :=
      heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hx1_in hy1_in
    have hsame_partner : partner i₁ x₁ = partner i₂ x₁ := by
      rcases hx1_in with hx12 | hx1p2
      · have hx : x₁ = x₂ := Subtype.ext hx12
        subst hx
        rcases hy1_in with hp1x | hp1p2
        · exfalso; exact hpart_ne i₁ x₁ hp1x
        · exact Subtype.ext hp1p2
      · have hx : x₁ = partner i₂ x₂ := Subtype.ext hx1p2
        have hx2_eq : partner i₂ x₁ = x₂ := by rw [hx, hpart_inv]
        rcases hy1_in with hp1x2 | hp1p2
        · rw [hx2_eq]; exact Subtype.ext hp1x2
        · exfalso; exact hpart_ne i₁ x₁ (hp1p2.trans hx1p2.symm)
    have hmate_eq : mateZMod t (eCol i₁) (eW x₁) = mateZMod t (eCol i₂) (eW x₁) :=
      eW.symm.injective hsame_partner
    have hexU := existsUnique_mateZMod (t := t) (mateZMod_ne_self t (eCol i₁) (eW x₁)).symm
    have hcol_eq : eCol i₁ = eCol i₂ := hexU.unique rfl hmate_eq.symm
    exact hne (eCol.injective hcol_eq)
  have hF_all : univ.biUnion F = W.powersetCard 2 := by
    apply Subset.antisymm
    · intro p hp
      rcases mem_biUnion.mp hp with ⟨i, _, hpi⟩
      exact hF_sub i hpi
    · intro p hp
      rw [mem_powersetCard] at hp
      rcases card_eq_two.mp hp.2 with ⟨u, v, huv, rfl⟩
      let uW : W := ⟨u, hp.1 (by simp)⟩
      let vW : W := ⟨v, hp.1 (by simp)⟩
      have huvW : eW uW ≠ eW vW := fun h => huv (congrArg Subtype.val (eW.injective h))
      obtain ⟨s, hs, _⟩ := existsUnique_mateZMod huvW
      let i := eCol.symm s
      have hpart_uv : partner i uW = vW := by
        simp [partner, i, hs]
      refine mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
      refine mem_image.mpr ⟨uW, mem_attach _ _, ?_⟩
      rw [hpart_uv]
  exact ⟨F, hF_sub, hF_pw, hF_bi, hF_card, hF_disj, hF_all⟩

end EvenFactorization
#print axioms exists_perfect_matching_factorization
