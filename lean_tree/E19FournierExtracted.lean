import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Relation

/-! Extracted standalone copy of the already-merged E19 Fournier machinery. -/


section

open Finset
open scoped Classical

namespace E19Fournier

open Finset Classical

private lemma exists_walk_of_rtg {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

private lemma swapOpt_inj {C : ℕ} (α β : Fin C) :
    Function.Injective (fun o : Option (Fin C) =>
      match o with
      | none => none
      | some γ => some (if γ = α then β else if γ = β then α else γ)) := by
  rintro (a | a) (b | b) h
  · rfl
  · cases h
  · cases h
  · congr 1
    have h1 := Option.some.inj h
    by_cases ha1 : a = α <;> by_cases ha2 : a = β <;>
      by_cases hb1 : b = α <;> by_cases hb2 : b = β <;> simp_all

/-- Shifting a Vizing fan `f : Fin (k + 1) → Fin n` centered at `u` when `β` is free at both `u`
and `f (Fin.last k)` extends a proper coloring of `E'` to `insert {u, v₀} E'`. -/
private lemma vizing_shift_fan {n C : ℕ} (E' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2 : ∀ e ∈ E', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (hnot : ({u, v₀} : Finset (Fin n)) ∉ E')
    (k : ℕ) (f : Fin (k + 1) → Fin n)
    (hf0 : f 0 = v₀)
    (hfinj : Function.Injective f)
    (hfne : ∀ i : Fin (k + 1), f i ≠ u)
    (hfan : ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ)
    (β : Fin C)
    (hβu : ∀ z, col u z ≠ some β)
    (hβk : ∀ z, col (f (Fin.last k)) z ≠ some β) :
    ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂) := by
  have hcol_self : ∀ x, col x x = none := by
    intro x
    by_contra hne
    have hs : (col x x).isSome := Option.isSome_iff_ne_none.mpr hne
    have hmem : ({x, x} : Finset (Fin n)) ∈ E' := (hsupp x x).mp hs
    have hc := h2 _ hmem
    simp at hc
  let col' : Fin n → Fin n → Option (Fin C) := fun x y =>
    if h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i then
      let i := h1.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else if h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i then
      let i := h2.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else col x y
  have hcol'_uf : ∀ i : Fin (k + 1),
      col' u (f i) = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_pos h1]
    have hch : h1.2.choose = i := hfinj h1.2.choose_spec.symm
    simp only [hch]
  have hcol'_fu : ∀ i : Fin (k + 1),
      col' (f i) u = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : ¬ (f i = u ∧ ∃ j : Fin (k + 1), u = f j) := fun h => hfne i h.1
    have h2 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_neg h1, dif_pos h2]
    have hch : h2.2.choose = i := hfinj h2.2.choose_spec.symm
    simp only [hch]
  have hcol'_other : ∀ x y, ¬ (x = u ∧ ∃ i : Fin (k + 1), y = f i) →
      ¬ (y = u ∧ ∃ i : Fin (k + 1), x = f i) → col' x y = col x y := by
    intro x y h1 h2
    dsimp only [col']
    rw [dif_neg h1, dif_neg h2]
  have hsymm' : ∀ x y, col' x y = col' y x := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i, hcol'_fu i]
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i, hcol'_uf i]
      · rw [hcol'_other x y h1 h2, hcol'_other y x h2 h1, hsymm]
  have hfan_some : ∀ i : Fin k, (col u (f i.succ)).isSome := by
    intro i; obtain ⟨γ, hγ, _⟩ := hfan i; rw [hγ]; rfl
  have hfan_mem : ∀ i : Fin (k + 1), 0 < i.val → ({u, f i} : Finset (Fin n)) ∈ E' := by
    intro i hi
    let j : Fin k := ⟨i.val - 1, by omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
    rw [← hsupp u (f i), ← hj]
    exact hfan_some j
  have hsupp' : ∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E' := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i]
      constructor
      · intro _
        rw [Finset.mem_insert]
        by_cases hi0 : i.val = 0
        · left; have : i = 0 := Fin.ext hi0; rw [this, hf0]
        · right; exact hfan_mem i (by omega)
      · intro _
        split_ifs with hik
        · exact hfan_some ⟨i.val, hik⟩
        · rfl
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i]
        constructor
        · intro _
          rw [Finset.mem_insert]
          by_cases hi0 : i.val = 0
          · left; rw [Finset.pair_comm]; have : i = 0 := Fin.ext hi0; rw [this, hf0]
          · right; rw [Finset.pair_comm]; exact hfan_mem i (by omega)
        · intro _
          split_ifs with hik
          · exact hfan_some ⟨i.val, hik⟩
          · rfl
      · rw [hcol'_other x y h1 h2, hsupp x y, Finset.mem_insert]
        constructor
        · intro h; exact Or.inr h
        · rintro (heq | hmem)
          · exfalso
            have hx : x ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            have hy : y ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
            · exact h1 ⟨hx, 0, hy.trans hf0.symm⟩
            · exact h2 ⟨hy, 0, hx.trans hf0.symm⟩
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
          · exact hmem
  have hprop' : ∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂ := by
    intro x y₁ y₂ γ hγ1 hγ2
    by_cases hxu : x = u
    · subst hxu
      by_cases hy1 : ∃ i : Fin (k + 1), y₁ = f i <;> by_cases hy2 : ∃ j : Fin (k + 1), y₂ = f j
      · rcases hy1 with ⟨i, rfl⟩; rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf i] at hγ1; rw [hcol'_uf j] at hγ2
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · rw [dif_pos hi] at hγ1; rw [dif_pos hj] at hγ2
          have hfeq := hprop x _ _ γ hγ1 hγ2
          have hidx := congrArg Fin.val (hfinj hfeq)
          exact congrArg f (Fin.ext (by dsimp only at hidx; omega))
        · rw [dif_pos hi] at hγ1; rw [dif_neg hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu _ (hβeq ▸ hγ1)).elim
        · rw [dif_neg hi] at hγ1; rw [dif_pos hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu _ (hβeq ▸ hγ2)).elim
        · exact congrArg f (Fin.ext (by omega))
      · rcases hy1 with ⟨i, rfl⟩
        rw [hcol'_uf i] at hγ1
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        split_ifs at hγ1 with hi
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy2 ⟨⟨i.val + 1, by omega⟩, hfeq.symm⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu y₂ (hβeq ▸ hγ2)).elim
      · rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf j] at hγ2
        have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        split_ifs at hγ2 with hj
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy1 ⟨⟨j.val + 1, by omega⟩, hfeq⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu y₁ (hβeq ▸ hγ1)).elim
      · have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
    · by_cases hxf : ∃ i : Fin (k + 1), x = f i
      · rcases hxf with ⟨i, rfl⟩
        by_cases hy1 : y₁ = u <;> by_cases hy2 : y₂ = u
        · exact hy1.trans hy2.symm
        · subst hy1
          rw [hcol'_fu i] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          split_ifs at hγ1 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ1.symm.trans hγ₀)
            exact (hfree y₂ (hγeq ▸ hγ2)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ1).symm
            exact (hβk y₂ (hik ▸ hβeq ▸ hγ2)).elim
        · subst hy2
          rw [hcol'_fu i] at hγ2
          rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          split_ifs at hγ2 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ2.symm.trans hγ₀)
            exact (hfree y₁ (hγeq ▸ hγ1)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ2).symm
            exact (hβk y₁ (hik ▸ hβeq ▸ hγ1)).elim
        · rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          exact hprop (f i) y₁ y₂ γ hγ1 hγ2
      · rw [hcol'_other x y₁ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ1
        rw [hcol'_other x y₂ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
  exact ⟨col', hsymm', hsupp', hprop'⟩

/-- In the `(α, β)`-Kempe component of `u` (where `α` is free at `u`), there is at most one
vertex `z ≠ u` where `β` is free. -/
private lemma kempe_unique_free_endpoint {n C : ℕ}
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (u : Fin n) (α β : Fin C) (_hαβ : α ≠ β)
    (hαu : ∀ w, col u w ≠ some α)
    (z₁ z₂ : Fin n) (hz₁ne : z₁ ≠ u) (hz₂ne : z₂ ≠ u)
    (hz₁r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₁)
    (hz₂r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₂)
    (hβ1 : ∀ w, col z₁ w ≠ some β)
    (hβ2 : ∀ w, col z₂ w ≠ some β) :
    z₁ = z₂ := by
  let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
  have hmin_walk : ∀ z, z ≠ u → Relation.ReflTransGen Hstep u z → (∀ w, col z w ≠ some β) →
      ∃ L : ℕ, ∃ p : ℕ → Fin n, p 0 = u ∧ p L = z ∧ L % 2 = 0 ∧ 0 < L ∧
        ∀ i < L, (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
                 (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
    intro z hzne hzr hβz
    have hex := exists_walk_of_rtg hzr
    set L := Nat.find hex
    obtain ⟨p, hp0, hpL, hp⟩ := Nat.find_spec hex
    have hnoback : ∀ i, i + 2 ≤ L → p (i + 2) ≠ p i := by
      intro i hi heq
      apply Nat.find_min hex (show L - 2 < L by omega)
      refine ⟨fun j => if j ≤ i then p j else p (j + 2), by simp [hp0], ?_, ?_⟩
      · dsimp only
        split_ifs with hji
        · have h1 : L - 2 = i := by omega
          have h2 : i + 2 = L := by omega
          rw [h1, ← heq, h2, hpL]
        · have : L - 2 + 2 = L := by omega
          rw [this, hpL]
      · intro j hj
        by_cases h1 : j < i
        · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
        · by_cases h2 : j = i
          · subst h2
            have hle1 : ¬ j + 1 ≤ j := by omega
            simp only [le_refl, ↓reduceIte, hle1]
            rw [← heq]
            exact hp (j + 2) (by omega)
          · have hle0 : ¬ j ≤ i := by omega
            have hle1 : ¬ j + 1 ≤ i := by omega
            simp only [hle0, hle1, ↓reduceIte]
            have : j + 1 + 2 = (j + 2) + 1 := by omega
            rw [this]
            exact hp (j + 2) (by omega)
    have hstep_col : ∀ i < L,
        (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
        (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
      intro i
      induction i with
      | zero =>
        intro h0
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rcases hp 0 h0 with hα | hβ
        · rw [hp0] at hα; exact (hαu _ hα).elim
        · exact hβ
      | succ i ih =>
        intro hi
        obtain ⟨heven, hodd⟩ := ih (by omega)
        constructor
        · intro hmod
          have hprev := hodd (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some α := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) α hα hsym
            exact hnoback i (by omega) heq
          · exact hβ
        · intro hmod
          have hprev := heven (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exact hα
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some β := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) β hβ hsym
            exact hnoback i (by omega) heq
    have hLpos : 0 < L := by
      by_contra h0
      have hL0 : Nat.find hex = 0 := by change L = 0; omega
      rw [hL0] at hpL; exact hzne (hpL.symm.trans hp0)
    have hLeven : L % 2 = 0 := by
      by_contra hodd
      have hlast := (hstep_col (L - 1) (by omega)).1 (by omega)
      have hL1 : L - 1 + 1 = L := by omega
      rw [hL1, hpL, hsymm] at hlast
      exact hβz _ hlast
    exact ⟨L, p, hp0, hpL, hLeven, hLpos, hstep_col⟩
  obtain ⟨L₁, p₁, hp₁0, hp₁L, hL₁ev, _, hp₁⟩ := hmin_walk z₁ hz₁ne hz₁r hβ1
  obtain ⟨L₂, p₂, hp₂0, hp₂L, hL₂ev, _, hp₂⟩ := hmin_walk z₂ hz₂ne hz₂r hβ2
  have hagree : ∀ t, t ≤ L₁ → t ≤ L₂ → p₁ t = p₂ t := by
    intro t
    induction t with
    | zero => intro _ _; exact hp₁0.trans hp₂0.symm
    | succ t ih =>
      intro ht1 ht2
      have heq := ih (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one t with hm | hm
      · have h1 := (hp₁ t (by omega)).1 hm
        have h2 := (hp₂ t (by omega)).1 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) β h1 h2
      · have h1 := (hp₁ t (by omega)).2 hm
        have h2 := (hp₂ t (by omega)).2 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) α h1 h2
  by_cases hlt1 : L₁ < L₂
  · exfalso
    have h1 := hagree L₁ le_rfl (by omega)
    have hstep := (hp₂ L₁ hlt1).1 hL₁ev
    rw [← h1, hp₁L] at hstep
    exact hβ1 _ hstep
  · by_cases hlt2 : L₂ < L₁
    · exfalso
      have h2 := hagree L₂ (by omega) le_rfl
      have hstep := (hp₁ L₂ hlt2).1 hL₂ev
      rw [h2, hp₂L] at hstep
      exact hβ2 _ hstep
    · have hLeq : L₁ = L₂ := by omega
      have h3 := hagree L₁ le_rfl (by omega)
      rw [hp₁L, hLeq, hp₂L] at h3
      exact h3


private lemma free_color_of_deg_lt {n C : ℕ} (E'' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'')
    (h2'' : ∀ e ∈ E'', e.card = 2)
    (x : Fin n) (hdeg : (E''.filter (fun e => x ∈ e)).card < C) :
    ∃ γ : Fin C, ∀ z, col x z ≠ some γ := by
  classical
  let used : Finset (Fin C) :=
    (Finset.univ : Finset (Fin n)).biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})
  have hcard_le : used.card ≤ (E''.filter (fun e => x ∈ e)).card := by
    let nbrs : Finset (Fin n) := Finset.univ.filter (fun z => (col x z).isSome)
    have hsub : used ⊆ nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ}) := by
      intro γ hγ
      rw [Finset.mem_biUnion] at hγ ⊢
      obtain ⟨z, _, hz⟩ := hγ
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz⟩
      cases hcz : col x z with
      | none => rw [hcz] at hz; exact (Finset.notMem_empty _ hz).elim
      | some _ => rfl
    have h1 : used.card ≤ nbrs.card := by
      refine (Finset.card_le_card hsub).trans ?_
      calc (nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})).card
          ≤ ∑ z ∈ nbrs, (match col x z with | none => (∅ : Finset (Fin C)) | some γ => {γ}).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ nbrs, (1 : ℕ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          cases col x z <;> simp
        _ = nbrs.card := by simp
    have h2n : nbrs.card ≤ (E''.filter (fun e => x ∈ e)).card := by
      refine Finset.card_le_card_of_injOn (fun z => ({x, z} : Finset (Fin n))) ?_ ?_
      · intro z hz
        have hs := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨(hsupp x z).mp hs, by simp⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        dsimp only at heq
        have hne1 : x ≠ z₁ := by
          intro h; subst h
          have := h2'' _ ((hsupp x x).mp (Finset.mem_filter.mp hz₁).2); simp at this
        have hz1m : z₁ ∈ ({x, z₂} : Finset (Fin n)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1m
        exact hz1m.resolve_left hne1.symm
    exact h1.trans h2n
  have hlt : used.card < (Finset.univ : Finset (Fin C)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨γ, fun z hz => hγ ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨z, Finset.mem_univ _, by rw [hz]; simp⟩

/-- Single-edge Vizing fan-and-Kempe insertion with `C` colors: requires a free color only at `u`,
`v₀`, and every already-colored neighbor of `u`. -/
lemma vizing_insert_edge {n C : ℕ} (E'' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2'' : ∀ e ∈ E'', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (he₀ : ({u, v₀} : Finset (Fin n)) ∉ E'')
    (hdeg_u : (E''.filter (fun e => u ∈ e)).card < C)
    (hdeg_v0 : (E''.filter (fun e => v₀ ∈ e)).card < C)
    (hdeg_nbr : ∀ w, ({u, w} : Finset (Fin n)) ∈ E'' → (E''.filter (fun e => w ∈ e)).card < C) :
    ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E'') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂) := by
  classical
  let FanP : ℕ → Prop := fun k =>
    ∃ f : Fin (k + 1) → Fin n, f 0 = v₀ ∧ Function.Injective f ∧
      (∀ i : Fin (k + 1), f i ≠ u) ∧
      ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ
  have hFan0 : FanP 0 := ⟨fun _ => v₀, rfl, fun a b _ => Fin.ext (by omega),
    fun _ => huv₀.symm, fun i => Fin.elim0 i⟩
  have hFan_bd : ∀ k, FanP k → k < n := by
    rintro k ⟨f, _, hfinj, _, _⟩
    have hle := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin] at hle; omega
  let validKs : Finset ℕ := (Finset.range n).filter FanP
  have hne_ks : validKs.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd 0 hFan0), hFan0⟩⟩
  let k := validKs.max' hne_ks
  have hk_mem : k ∈ validKs := Finset.max'_mem validKs hne_ks
  have hk_fan : FanP k := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ∀ k', FanP k' → k' ≤ k := fun k' hk' =>
    Finset.le_max' validKs k' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd k' hk'), hk'⟩)
  obtain ⟨f, hf0, hfinj, hfne, hfan⟩ := hk_fan
  have hdeg_last : (E''.filter (fun e => f (Fin.last k) ∈ e)).card < C := by
    by_cases hk0 : k = 0
    · have hfl : f (Fin.last k) = v₀ := by
        have : Fin.last k = 0 := Fin.ext (by simp [Fin.last, hk0])
        rw [this, hf0]
      rw [hfl]; exact hdeg_v0
    · let ilast : Fin k := ⟨k - 1, by omega⟩
      obtain ⟨γ, hγ, _⟩ := hfan ilast
      have hfl : f ilast.succ = f (Fin.last k) := by
        congr 1; exact Fin.ext (by simp [ilast, Fin.succ, Fin.last]; omega)
      rw [hfl] at hγ
      exact hdeg_nbr (f (Fin.last k)) ((hsupp u (f (Fin.last k))).mp (by rw [hγ]; rfl))
  obtain ⟨β, hβk⟩ := free_color_of_deg_lt E'' col hsupp h2'' (f (Fin.last k)) hdeg_last
  by_cases hβu : ∀ z, col u z ≠ some β
  · exact vizing_shift_fan E'' col hsymm hsupp hprop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan β hβu hβk
  · push Not at hβu
    obtain ⟨w, hwβ⟩ := hβu
    have hw_in_f : ∃ j : Fin (k + 1), f j = w := by
      by_contra hno
      push Not at hno
      have hwu : w ≠ u := by
        intro h; subst h
        have := h2'' _ ((hsupp w w).mp (by rw [hwβ]; rfl)); simp at this
      let f' : Fin (k + 2) → Fin n := fun i =>
        if hi : i.val < k + 1 then f ⟨i.val, hi⟩ else w
      have hFan_succ : FanP (k + 1) := by
        refine ⟨f', by simp [f', hf0], ?_, ?_, ?_⟩
        · intro a b hab
          dsimp only [f'] at hab
          by_cases ha : a.val < k + 1 <;> by_cases hb : b.val < k + 1
          · rw [dif_pos ha, dif_pos hb] at hab
            have hveq : (⟨a.val, ha⟩ : Fin (k + 1)).val = (⟨b.val, hb⟩ : Fin (k + 1)).val := congrArg Fin.val (hfinj hab)
            exact Fin.ext hveq
          · rw [dif_pos ha, dif_neg hb] at hab; exact (hno ⟨a.val, ha⟩ hab).elim
          · rw [dif_neg ha, dif_pos hb] at hab; exact (hno ⟨b.val, hb⟩ hab.symm).elim
          · exact Fin.ext (by omega)
        · intro i; dsimp only [f']; split_ifs with hi
          · exact hfne ⟨i.val, hi⟩
          · exact hwu
        · intro i
          by_cases hik : i.val < k
          · have h1 : f' i.succ = f ⟨i.val + 1, by omega⟩ := by
              dsimp only [f', Fin.succ]; rw [dif_pos (by omega)]
            have h2 : f' i.castSucc = f ⟨i.val, by omega⟩ := by
              dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]; rfl
            rw [h1, h2]; exact hfan ⟨i.val, hik⟩
          · have hik' : i.val = k := by omega
            have h1 : f' i.succ = w := by
              dsimp only [f', Fin.succ]; rw [dif_neg (by omega)]
            have h2 : f' i.castSucc = f (Fin.last k) := by
              dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]
              congr 1; exact Fin.ext (by simp [Fin.castSucc, Fin.last, hik'])
            rw [h1, h2]; exact ⟨β, hwβ, hβk⟩
      have := hk_max (k + 1) hFan_succ; omega
    obtain ⟨j, rfl⟩ := hw_in_f
    have hj_pos : 0 < j.val := by
      by_contra h0
      have hj0 : j = 0 := Fin.ext (show j.val = 0 by omega)
      rw [hj0, hf0] at hwβ
      exact he₀ ((hsupp u v₀).mp (by rw [hwβ]; rfl))
    have hj_lt : j.val < k := by
      by_contra hge
      have hjk : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hjk, hsymm] at hwβ
      exact hβk u hwβ
    let j_prev : Fin k := ⟨j.val - 1, by omega⟩
    have hjp_succ : j_prev.succ = j := Fin.ext (by dsimp [j_prev]; omega)
    have hβ_jprev : ∀ z, col (f j_prev.castSucc) z ≠ some β := by
      obtain ⟨γ, hγ, hfree⟩ := hfan j_prev
      rw [hjp_succ] at hγ
      have hγβ : γ = β := Option.some.inj (hγ.symm.trans hwβ)
      exact hγβ ▸ hfree
    obtain ⟨α, hαu⟩ := free_color_of_deg_lt E'' col hsupp h2'' u hdeg_u
    have hαβ : α ≠ β := fun h => hαu (f j) (h ▸ hwβ)
    let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
    let Reach : Fin n → Prop := Relation.ReflTransGen Hstep u
    have hreach_edge : ∀ x y, (col x y = some α ∨ col x y = some β) → (Reach x ↔ Reach y) := by
      intro x y hxy
      refine ⟨fun h => h.tail hxy, fun h => h.tail ?_⟩
      show col y x = some α ∨ col y x = some β
      rwa [hsymm]
    let swapC : Fin C → Fin C := fun γ => if γ = α then β else if γ = β then α else γ
    let col2 : Fin n → Fin n → Option (Fin C) := fun x y =>
      if Reach x ∧ (col x y = some α ∨ col x y = some β) then
        match col x y with | none => none | some γ => some (swapC γ)
      else col x y
    have hcol2_symm : ∀ x y, col2 x y = col2 y x := by
      intro x y
      dsimp only [col2]
      by_cases hxy : col x y = some α ∨ col x y = some β
      · have hyx : col y x = some α ∨ col y x = some β := by rwa [hsymm]
        rw [hsymm x y]
        by_cases hrx : Reach x
        · have hry : Reach y := (hreach_edge x y hxy).mp hrx
          simp only [hrx, hry, hyx, and_self, ↓reduceIte]
        · have hry : ¬ Reach y := fun h => hrx ((hreach_edge x y hxy).mpr h)
          simp only [hrx, hry, false_and, ↓reduceIte]
      · simp only [hxy, and_false, ↓reduceIte, hsymm]
    have hcol2_supp : ∀ x y, (col2 x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'' := by
      intro x y
      rw [← hsupp x y]
      dsimp only [col2]
      split_ifs with h
      · cases hcz : col x y <;> simp
      · rfl
    have hcol2_prop : ∀ x y₁ y₂ γ, col2 x y₁ = some γ → col2 x y₂ = some γ → y₁ = y₂ := by
      intro x y₁ y₂ γ h1 h2'
      dsimp only [col2] at h1 h2'
      by_cases hrx : Reach x
      · have hsimp : ∀ y, (if Reach x ∧ (col x y = some α ∨ col x y = some β) then
            match col x y with | none => none | some δ => some (swapC δ) else col x y) =
            (match col x y with | none => none | some δ => some (swapC δ)) := by
          intro y
          by_cases hc : col x y = some α ∨ col x y = some β
          · simp [hrx, hc]
          · simp only [hrx, hc, and_false, ↓reduceIte]
            cases hcy : col x y with
            | none => rfl
            | some δ =>
              have hd1 : δ ≠ α := fun h => hc (Or.inl (by rw [hcy, h]))
              have hd2 : δ ≠ β := fun h => hc (Or.inr (by rw [hcy, h]))
              simp [swapC, hd1, hd2]
        rw [hsimp y₁] at h1; rw [hsimp y₂] at h2'
        have heq : col x y₁ = col x y₂ := by
          cases hcy1 : col x y₁ with
          | none => rw [hcy1] at h1; cases h1
          | some δ₁ =>
            cases hcy2 : col x y₂ with
            | none => rw [hcy2] at h2'; cases h2'
            | some δ₂ =>
              rw [hcy1] at h1; rw [hcy2] at h2'
              have hs := Option.some.inj (h1.trans h2'.symm)
              congr 1
              dsimp only [swapC] at hs
              by_cases h1a : δ₁ = α
              · rw [if_pos h1a] at hs
                by_cases h2a : δ₂ = α
                · exact h1a.trans h2a.symm
                · rw [if_neg h2a] at hs
                  by_cases h2b : δ₂ = β
                  · rw [if_pos h2b] at hs; exact (hαβ hs.symm).elim
                  · rw [if_neg h2b] at hs; exact (h2b hs.symm).elim
              · rw [if_neg h1a] at hs
                by_cases h1b : δ₁ = β
                · rw [if_pos h1b] at hs
                  by_cases h2a : δ₂ = α
                  · rw [if_pos h2a] at hs; exact (hαβ hs).elim
                  · rw [if_neg h2a] at hs
                    by_cases h2b : δ₂ = β
                    · exact h1b.trans h2b.symm
                    · rw [if_neg h2b] at hs; exact (h2a hs.symm).elim
                · rw [if_neg h1b] at hs
                  by_cases h2a : δ₂ = α
                  · rw [if_pos h2a] at hs; exact (h1b hs).elim
                  · rw [if_neg h2a] at hs
                    by_cases h2b : δ₂ = β
                    · rw [if_pos h2b] at hs; exact (h1a hs).elim
                    · rw [if_neg h2b] at hs; exact hs
        cases hcy1 : col x y₁ with
        | none => rw [hcy1] at h1; cases h1
        | some δ => exact hprop x y₁ y₂ δ hcy1 (heq.symm.trans hcy1)
      · simp only [hrx, false_and, ↓reduceIte] at h1 h2'
        exact hprop x y₁ y₂ γ h1 h2'
    have hβu2 : ∀ z, col2 u z ≠ some β := by
      intro z hz
      have hru : Reach u := Relation.ReflTransGen.refl
      dsimp only [col2] at hz
      by_cases hc : col u z = some α ∨ col u z = some β
      · rw [if_pos ⟨hru, hc⟩] at hz
        rcases hc with h1 | h2'
        · exact hαu z h1
        · rw [h2'] at hz
          have hval := Option.some.inj hz
          dsimp only [swapC] at hval
          rw [if_neg hαβ.symm, if_pos rfl] at hval
          exact hαβ hval
      · rw [if_neg (by tauto)] at hz
        exact hc (Or.inr hz)
    have hnot_both : ¬ (Reach (f j_prev.castSucc) ∧ Reach (f (Fin.last k))) := by
      rintro ⟨hr1, hr2⟩
      have hne_idx : j_prev.castSucc ≠ Fin.last k := by
        intro heq; have hv := congrArg Fin.val heq; simp [j_prev, Fin.last] at hv; omega
      have heq := kempe_unique_free_endpoint col hsymm hprop u α β hαβ hαu
        (f j_prev.castSucc) (f (Fin.last k)) (hfne _) (hfne _) hr1 hr2 hβ_jprev hβk
      exact hne_idx (hfinj heq)
    have hcol2_not_ab : ∀ x y γ, γ ≠ α → γ ≠ β → col x y = some γ → col2 x y = some γ := by
      intro x y γ h1 h2' hxy
      dsimp only [col2]
      have hnot : ¬ (col x y = some α ∨ col x y = some β) := by
        rintro (h | h) <;> [exact h1 (Option.some.inj (hxy.symm.trans h)); exact h2' (Option.some.inj (hxy.symm.trans h))]
      rw [if_neg (fun h => hnot h.2), hxy]
    have hfree2_not_ab : ∀ x γ, γ ≠ α → γ ≠ β → (∀ z, col x z ≠ some γ) → ∀ z, col2 x z ≠ some γ := by
      intro x γ h1 h2' hfree z hz
      dsimp only [col2] at hz
      split_ifs at hz with h
      · rcases h.2 with ha | hb
        · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact h2' this.symm
        · rw [hb] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_neg hαβ.symm, if_pos rfl] at this; exact h1 this.symm
      · exact hfree z hz
    by_cases hr_jp : Reach (f j_prev.castSucc)
    · have hnr_k : ¬ Reach (f (Fin.last k)) := fun hrk => hnot_both ⟨hr_jp, hrk⟩
      have hβk2 : ∀ z, col2 (f (Fin.last k)) z ≠ some β := by
        intro z hz; dsimp only [col2] at hz; simp only [hnr_k, false_and, ↓reduceIte] at hz; exact hβk z hz
      have hfan2 : ∀ i : Fin k, ∃ γ : Fin C, col2 u (f i.succ) = some γ ∧ ∀ z, col2 (f i.castSucc) z ≠ some γ := by
        intro i
        by_cases hij : i = j_prev
        · subst hij
          refine ⟨α, ?_, ?_⟩
          · rw [hjp_succ]
            dsimp only [col2]
            rw [if_pos ⟨Relation.ReflTransGen.refl, Or.inr hwβ⟩, hwβ]
            simp [swapC, hαβ.symm]
          · intro z hz
            dsimp only [col2] at hz
            by_cases hcz : col (f j_prev.castSucc) z = some α ∨ col (f j_prev.castSucc) z = some β
            · rw [if_pos ⟨hr_jp, hcz⟩] at hz
              rcases hcz with ha | hb
              · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact hαβ this.symm
              · exact hβ_jprev z hb
            · rw [if_neg (by tauto)] at hz; exact hcz (Or.inl hz)
        · obtain ⟨γ, hγ, hfree⟩ := hfan i
          have hγα : γ ≠ α := fun h => hαu (f i.succ) (h ▸ hγ)
          have hγβ : γ ≠ β := by
            intro h
            have hfeq := hprop u (f i.succ) (f j) β (h ▸ hγ) hwβ
            have hseq : i.succ = j := hfinj hfeq
            have := congrArg Fin.val hseq
            have hjpv := congrArg Fin.val hjp_succ
            exact hij (Fin.ext (by simp [Fin.succ] at this hjpv; omega))
          exact ⟨γ, hcol2_not_ab u (f i.succ) γ hγα hγβ hγ, hfree2_not_ab (f i.castSucc) γ hγα hγβ hfree⟩
      exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan2 β hβu2 hβk2
    · let k' := j_prev.val
      let f' : Fin (k' + 1) → Fin n := fun i => f ⟨i.val, by omega⟩
      have hf'0 : f' 0 = v₀ := by dsimp [f']; exact hf0
      have hf'inj : Function.Injective f' := fun a b hab => by
        have hveq : (⟨a.val, by omega⟩ : Fin (k + 1)).val = (⟨b.val, by omega⟩ : Fin (k + 1)).val :=
          congrArg Fin.val (hfinj hab)
        exact Fin.ext hveq
      have hf'ne : ∀ i : Fin (k' + 1), f' i ≠ u := fun i => hfne ⟨i.val, by omega⟩
      have hf'last : f' (Fin.last k') = f j_prev.castSucc := rfl
      have hβk'2 : ∀ z, col2 (f' (Fin.last k')) z ≠ some β := by
        rw [hf'last]; intro z hz; dsimp only [col2] at hz
        simp only [hr_jp, false_and, ↓reduceIte] at hz; exact hβ_jprev z hz
      have hfan'2 : ∀ i : Fin k', ∃ γ : Fin C, col2 u (f' i.succ) = some γ ∧ ∀ z, col2 (f' i.castSucc) z ≠ some γ := by
        intro i
        let i' : Fin k := ⟨i.val, by omega⟩
        obtain ⟨γ, hγ, hfree⟩ := hfan i'
        have hsucc_eq : f' i.succ = f i'.succ := rfl
        have hcast_eq : f' i.castSucc = f i'.castSucc := rfl
        have hγα : γ ≠ α := fun h => hαu (f i'.succ) (h ▸ hγ)
        have hγβ : γ ≠ β := by
          intro h
          have hfeq := hprop u (f i'.succ) (f j) β (h ▸ hγ) hwβ
          have hseq := congrArg Fin.val (hfinj hfeq)
          have hi_lt : i.val < j_prev.val := i.isLt
          have hjp_val : j_prev.val = j.val - 1 := rfl
          simp [i', Fin.succ] at hseq
          omega
        rw [hsucc_eq, hcast_eq]
        exact ⟨γ, hcol2_not_ab u (f i'.succ) γ hγα hγβ hγ, hfree2_not_ab (f i'.castSucc) γ hγα hγβ hfree⟩
      exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k' f' hf'0 hf'inj hf'ne hfan'2 β hβu2 hβk'2

/-- **Fournier's Theorem (1973)**: If `E` is a simple graph on `Fin n` with max degree `≤ C`,
and the vertices of degree `C` induce a forest (every nonempty subset `B ⊆ M` has a vertex incident
to at most one edge of `E` inside `B`), then `E` admits a proper `C`-edge-coloring. -/
theorem fournier_edge_coloring {n : ℕ} (E : Finset (Finset (Fin n))) (C : ℕ)
    (h2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ C)
    (hforest : ∀ B : Finset (Fin n),
      B ⊆ Finset.univ.filter (fun v => (E.filter (fun e => v ∈ e)).card = C) →
      B.Nonempty →
      ∃ x ∈ B, (E.filter (fun e => x ∈ e ∧ e ⊆ B)).card ≤ 1) :
    ∃ c : E → Fin C, ∀ e₁ e₂ : E, e₁ ≠ e₂ → (e₁.1 ∩ e₂.1).Nonempty → c e₁ ≠ c e₂ := by
  classical
  let M : Finset (Fin n) := Finset.univ.filter (fun v => (E.filter (fun e => v ∈ e)).card = C)
  have hnotM : ∀ v : Fin n, v ∉ M → (E.filter (fun e => v ∈ e)).card < C := fun v hv => by
    have hne : (E.filter (fun e => v ∈ e)).card ≠ C := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hle := hdeg v; omega
  let E0 : Finset (Finset (Fin n)) := E.filter (fun e => Disjoint e M)
  let E1 : Finset (Finset (Fin n)) := E.filter (fun e => (e ∩ M).card = 1)
  let E2 : Finset (Finset (Fin n)) := E.filter (fun e => e ⊆ M)
  have hE_part : E0 ∪ E1 ∪ E2 = E := by
    ext e; simp only [Finset.mem_union, E0, E1, E2, Finset.mem_filter]
    constructor
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    · intro he
      have hcard : (e ∩ M).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (h2 e he))
      have hcases : (e ∩ M).card = 0 ∨ (e ∩ M).card = 1 ∨ (e ∩ M).card = 2 := by omega
      rcases hcases with h0 | h1 | h2m
      · left; left; exact ⟨he, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩
      · left; right; exact ⟨he, h1⟩
      · right; refine ⟨he, ?_⟩
        have heq : e ∩ M = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h2 e he, h2m])
        intro x hx; exact (Finset.mem_inter.mp (heq.symm ▸ hx)).2
  have hdeg_lt_of_missing : ∀ (E'' : Finset (Finset (Fin n))) (e₀ : Finset (Fin n)) (x : Fin n),
      E'' ⊆ E → e₀ ∈ E → e₀ ∉ E'' → x ∈ e₀ → (E''.filter (fun e => x ∈ e)).card < C := by
    intro E'' e₀ x hsub he₀E he₀not hx
    have hss : E''.filter (fun e => x ∈ e) ⊂ E.filter (fun e => x ∈ e) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _ hsub, ?_⟩
      intro heq
      have : e₀ ∈ E''.filter (fun e => x ∈ e) := heq ▸ Finset.mem_filter.mpr ⟨he₀E, hx⟩
      exact he₀not (Finset.mem_filter.mp this).1
    exact lt_of_lt_of_le (Finset.card_lt_card hss) (hdeg x)
  -- Step 1: Color E0
  have hstep1 : ∀ S : Finset (Finset (Fin n)), S ⊆ E0 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ S) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; exact ⟨fun _ _ => none, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ _ h => by cases h⟩
    | @insert e₀ S' he₀ ih =>
      intro hsub
      have hS'sub : S' ⊆ E0 := (Finset.subset_insert _ _).trans hsub
      obtain ⟨col, hsymm, hsupp, hprop⟩ := ih hS'sub
      have he₀0 : e₀ ∈ E0 := hsub (Finset.mem_insert_self _ _)
      have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀0).1
      obtain ⟨u, v₀, huv₀, he₀eq⟩ := Finset.card_eq_two.mp (h2 e₀ he₀E)
      subst he₀eq
      have hS'E : S' ⊆ E := hS'sub.trans (Finset.filter_subset _ _)
      have h2' : ∀ e ∈ S', e.card = 2 := fun e he => h2 e (hS'E he)
      have hdeg_all : ∀ w, ({u, w} : Finset (Fin n)) ∈ S' → (S'.filter (fun e => w ∈ e)).card < C := by
        intro w hw
        have hw0 : ({u, w} : Finset (Fin n)) ∈ E0 := hS'sub hw
        have hdisj := (Finset.mem_filter.mp hw0).2
        have hwNotM : w ∉ M := Finset.disjoint_left.mp hdisj (by simp)
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hS'E)) (hnotM w hwNotM)
      exact vizing_insert_edge S' col hsymm hsupp hprop h2' u v₀ huv₀ he₀
        (hdeg_lt_of_missing S' {u, v₀} u hS'E he₀E he₀ (by simp))
        (hdeg_lt_of_missing S' {u, v₀} v₀ hS'E he₀E he₀ (by simp)) hdeg_all
  -- Step 2: Color E0 ∪ S for S ⊆ E1
  have hstep2 : ∀ S : Finset (Finset (Fin n)), S ⊆ E1 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E0 ∪ S) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simpa using hstep1 E0 (Subset.refl _)
    | @insert e₀ S' he₀ ih =>
      intro hsub
      have hS'sub : S' ⊆ E1 := (Finset.subset_insert _ _).trans hsub
      obtain ⟨col, hsymm, hsupp, hprop⟩ := ih hS'sub
      have he₀1 : e₀ ∈ E1 := hsub (Finset.mem_insert_self _ _)
      have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀1).1
      have hcard1 : (e₀ ∩ M).card = 1 := (Finset.mem_filter.mp he₀1).2
      obtain ⟨u, huM_eq⟩ := Finset.card_eq_one.mp hcard1
      have hu_in : u ∈ e₀ ∩ M := huM_eq ▸ Finset.mem_singleton_self u
      have hu_e0 : u ∈ e₀ := (Finset.mem_inter.mp hu_in).1
      have hu_M : u ∈ M := (Finset.mem_inter.mp hu_in).2
      have herase : (e₀.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu_e0, h2 e₀ he₀E]
      obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp herase
      have hv₀_mem : v₀ ∈ e₀.erase u := hv₀_eq ▸ Finset.mem_singleton_self v₀
      have huv₀ : u ≠ v₀ := (Finset.mem_erase.mp hv₀_mem).1.symm
      have he₀eq : e₀ = {u, v₀} := by rw [← Finset.insert_erase hu_e0, hv₀_eq]
      have hnotE0 : e₀ ∉ E0 := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hu_e0 hu_M
      have hnotU : e₀ ∉ E0 ∪ S' := by simp [hnotE0, he₀]
      have hUE : E0 ∪ S' ⊆ E := Finset.union_subset (Finset.filter_subset _ _) (hS'sub.trans (Finset.filter_subset _ _))
      have h2' : ∀ e ∈ E0 ∪ S', e.card = 2 := fun e he => h2 e (hUE he)
      have hdeg_nbr : ∀ w, ({u, w} : Finset (Fin n)) ∈ E0 ∪ S' → ((E0 ∪ S').filter (fun e => w ∈ e)).card < C := by
        intro w hw
        have hw1 : ({u, w} : Finset (Fin n)) ∈ E1 := by
          rcases Finset.mem_union.mp hw with h0 | h1
          · exact (Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (by simp) hu_M).elim
          · exact hS'sub h1
        have hw_notM : w ∉ M := by
          intro hwM
          have hwu : w ≠ u := by
            intro h; subst h; have := h2' _ hw; simp at this
          have hsub2 : ({u, w} : Finset (Fin n)) ⊆ ({u, w} : Finset (Fin n)) ∩ M := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by simp, by assumption⟩
          have hc2 : 2 ≤ (({u, w} : Finset (Fin n)) ∩ M).card :=
            (Finset.card_pair hwu.symm).symm ▸ Finset.card_le_card hsub2
          have := (Finset.mem_filter.mp hw1).2; omega
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hUE)) (hnotM w hw_notM)
      have hres := vizing_insert_edge (E0 ∪ S') col hsymm hsupp hprop h2' u v₀ huv₀ (he₀eq ▸ hnotU)
        (hdeg_lt_of_missing (E0 ∪ S') {u, v₀} u hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp))
        (hdeg_lt_of_missing (E0 ∪ S') {u, v₀} v₀ hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp)) hdeg_nbr
      simpa [← he₀eq, Finset.union_insert] using hres
  -- Step 3: Strong induction on F ⊆ E2
  have hstep3 : ∀ (k : ℕ) (F : Finset (Finset (Fin n))), F.card = k → F ⊆ E2 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E0 ∪ E1 ∪ F) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro F hFk hFsub
      by_cases hFemp : F = ∅
      · subst hFemp; simpa using hstep2 E1 (Subset.refl _)
      · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFemp
        let B : Finset (Fin n) := F.biUnion id
        have hBM : B ⊆ M := by
          intro x hx; obtain ⟨e, heF, hxe⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_filter.mp (hFsub heF)).2 hxe
        have hBne : B.Nonempty := by
          obtain ⟨e, heF⟩ := hFne
          have he2 : e.card = 2 := h2 e (Finset.mem_filter.mp (hFsub heF)).1
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
          exact ⟨x, Finset.mem_biUnion.mpr ⟨e, heF, hx⟩⟩
        obtain ⟨x, hxB, hxdeg⟩ := hforest B hBM hBne
        obtain ⟨e₀, he₀F, hxe₀⟩ := Finset.mem_biUnion.mp hxB
        dsimp only [id] at hxe₀
        have he₀2 : e₀ ∈ E2 := hFsub he₀F
        have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀2).1
        have hxM : x ∈ M := hBM hxB
        have he₀_uniq : ∀ e ∈ F, x ∈ e → e = e₀ := by
          intro e heF hxe
          by_contra hne
          have hsub_pair : ({e, e₀} : Finset (Finset (Fin n))) ⊆ E.filter (fun f => x ∈ f ∧ f ⊆ B) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with hfe | hfe0
            · subst hfe
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hFsub heF)).1, hxe,
                fun z hz => Finset.mem_biUnion.mpr ⟨f, heF, hz⟩⟩
            · subst hfe0
              exact Finset.mem_filter.mpr ⟨he₀E, hxe₀,
                fun z hz => Finset.mem_biUnion.mpr ⟨f, he₀F, hz⟩⟩
          have hc2 : 2 ≤ (E.filter (fun f => x ∈ f ∧ f ⊆ B)).card :=
            (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub_pair
          omega
        let F' := F.erase e₀
        have hF'lt : F'.card < k := by rw [← hFk]; exact Finset.card_erase_lt_of_mem he₀F
        obtain ⟨col, hsymm, hsupp, hprop⟩ := ih F'.card hF'lt F' rfl ((Finset.erase_subset _ _).trans hFsub)
        have herase : (e₀.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxe₀, h2 e₀ he₀E]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp herase
        have hy_mem : y ∈ e₀.erase x := hy_eq ▸ Finset.mem_singleton_self y
        have hxy : x ≠ y := (Finset.mem_erase.mp hy_mem).1.symm
        have he₀eq : e₀ = {x, y} := by rw [← Finset.insert_erase hxe₀, hy_eq]
        have hnotE0 : e₀ ∉ E0 := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hxe₀ hxM
        have hnotE1 : e₀ ∉ E1 := fun h => by
          have hsubM : e₀ ⊆ M := (Finset.mem_filter.mp he₀2).2
          have hinter : e₀ ∩ M = e₀ := Finset.inter_eq_left.mpr hsubM
          have hc1 := (Finset.mem_filter.mp h).2
          rw [hinter, h2 e₀ he₀E] at hc1; omega
        have hnotU : e₀ ∉ E0 ∪ E1 ∪ F' := by
          simp [hnotE0, hnotE1, F']
        have hUE : E0 ∪ E1 ∪ F' ⊆ E := Finset.union_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (((Finset.erase_subset _ _).trans hFsub).trans (Finset.filter_subset _ _))
        have h2' : ∀ e ∈ E0 ∪ E1 ∪ F', e.card = 2 := fun e he => h2 e (hUE he)
        have hdeg_nbr : ∀ w, ({x, w} : Finset (Fin n)) ∈ E0 ∪ E1 ∪ F' →
            ((E0 ∪ E1 ∪ F').filter (fun e => w ∈ e)).card < C := by
          intro w hw
          have hw1 : ({x, w} : Finset (Fin n)) ∈ E1 := by
            rcases Finset.mem_union.mp hw with h01 | hF'
            · rcases Finset.mem_union.mp h01 with h0 | h1
              · exact (Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (by simp) hxM).elim
              · exact h1
            · obtain ⟨hne0, hmemF⟩ := Finset.mem_erase.mp hF'
              exact (hne0 (he₀_uniq _ hmemF (by simp))).elim
          have hw_notM : w ∉ M := by
            intro hwM
            have hwx : w ≠ x := by
              intro h; subst h; have := h2' _ hw; simp at this
            have hsub2 : ({x, w} : Finset (Fin n)) ⊆ ({x, w} : Finset (Fin n)) ∩ M := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by simp, by assumption⟩
            have hc2 : 2 ≤ (({x, w} : Finset (Fin n)) ∩ M).card :=
              (Finset.card_pair hwx.symm).symm ▸ Finset.card_le_card hsub2
            have := (Finset.mem_filter.mp hw1).2; omega
          exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hUE)) (hnotM w hw_notM)
        have hres := vizing_insert_edge (E0 ∪ E1 ∪ F') col hsymm hsupp hprop h2' x y hxy (he₀eq ▸ hnotU)
          (hdeg_lt_of_missing (E0 ∪ E1 ∪ F') {x, y} x hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp))
          (hdeg_lt_of_missing (E0 ∪ E1 ∪ F') {x, y} y hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp)) hdeg_nbr
        have hins : insert ({x, y} : Finset (Fin n)) (E0 ∪ E1 ∪ F') = E0 ∪ E1 ∪ F := by
          rw [← he₀eq, ← Finset.union_insert, Finset.insert_erase he₀F]
        rw [hins] at hres; exact hres
  obtain ⟨col, hsymm, hsupp, hprop⟩ := hstep3 E2.card E2 rfl (Subset.refl _)
  rw [hE_part] at hsupp
  let c : E → Fin C := fun e =>
    let ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    (col ex.choose ex.choose_spec.choose).get ((hsupp _ _).mpr (by rw [← ex.choose_spec.choose_spec.2]; exact e.2))
  have hc_pair : ∀ (e : E) (x y : Fin n), e.1 = {x, y} → col x y = some (c e) := by
    intro e x y heq
    dsimp only [c]
    set ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    obtain ⟨hne, hex⟩ := ex.choose_spec.choose_spec
    have hpair : ({ex.choose, ex.choose_spec.choose} : Finset (Fin n)) = {x, y} := hex.symm.trans heq
    have hm1 : ex.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    have hm2 : ex.choose_spec.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hget := Option.some_get ((hsupp ex.choose ex.choose_spec.choose).mpr (by rw [← hex]; exact e.2))
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2' | h2'
    · exact (hne (h1.trans h2'.symm)).elim
    · rw [← h1, ← h2']; exact hget.symm
    · rw [hsymm, ← h2', ← h1]; exact hget.symm
    · exact (hne (h1.trans h2'.symm)).elim
  refine ⟨c, fun e₁ e₂ hne hmeet hceq => ?_⟩
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  obtain ⟨u1, v1, huv1, he1⟩ := Finset.card_eq_two.mp (h2 e₁.1 e₁.2)
  obtain ⟨u2, v2, huv2, he2⟩ := Finset.card_eq_two.mp (h2 e₂.1 e₂.2)
  have h1 : ∃ y₁, e₁.1 = {x, y₁} := by
    have : x = u1 ∨ x = v1 := by simpa [he1] using hx1
    rcases this with rfl | rfl
    · exact ⟨v1, he1⟩
    · exact ⟨u1, by rw [he1, Finset.pair_comm]⟩
  have h2' : ∃ y₂, e₂.1 = {x, y₂} := by
    have : x = u2 ∨ x = v2 := by simpa [he2] using hx2
    rcases this with rfl | rfl
    · exact ⟨v2, he2⟩
    · exact ⟨u2, by rw [he2, Finset.pair_comm]⟩
  obtain ⟨y₁, hy₁⟩ := h1; obtain ⟨y₂, hy₂⟩ := h2'
  have hc1 := hc_pair e₁ x y₁ hy₁
  have hc2 := hc_pair e₂ x y₂ hy₂
  rw [hceq] at hc1
  have hy := hprop x y₁ y₂ (c e₂) hc1 hc2
  exact hne (Subtype.ext (by rw [hy₁, hy₂, hy]))

/-- Elementary 15-line induction matching lemma: in any simple graph `E` on `U` and subset `T ⊆ U`,
if every vertex `v ∈ T` has at least `T.card` incident edges inside `U`, then `E` contains a
matching (pairwise disjoint subset `M ⊆ E`) whose union covers every vertex of `T`. -/
theorem exists_matching_covering_of_deg_ge_card {n : ℕ}
    (E : Finset (Finset (Fin n))) (h2 : ∀ e ∈ E, e.card = 2) :
    ∀ (k : ℕ) (U T : Finset (Fin n)), T.card = k → T ⊆ U →
      (∀ v ∈ T, T.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card) →
      ∃ M : Finset (Finset (Fin n)), M ⊆ E ∧ (∀ e ∈ M, e ⊆ U) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ v ∈ T, ∃ e ∈ M, v ∈ e := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U T hTk hTU hdeg
    by_cases hTemp : T = ∅
    · subst hTemp
      exact ⟨∅, Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
    · by_cases hEdgeInT : ∃ e ∈ E, e ⊆ T
      · obtain ⟨e₀, he₀E, he₀T⟩ := hEdgeInT
        have he₀2 : e₀.card = 2 := h2 e₀ he₀E
        let U' := U \ e₀
        let T' := T \ e₀
        have hT'lt : T'.card < k := by
          rw [← hTk, Finset.card_sdiff_of_subset he₀T, he₀2]
          have : 2 ≤ T.card := he₀2 ▸ Finset.card_le_card he₀T
          omega
        have hT'U' : T' ⊆ U' := Finset.sdiff_subset_sdiff hTU (Subset.refl _)
        have hdeg' : ∀ v ∈ T', T'.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card := by
          intro v hv
          have hvT : v ∈ T := (Finset.mem_sdiff.mp hv).1
          have hvnot : v ∉ e₀ := (Finset.mem_sdiff.mp hv).2
          have hsub : E.filter (fun e => v ∈ e ∧ e ⊆ U) ⊆
              E.filter (fun e => v ∈ e ∧ e ⊆ U') ∪ e₀.image (fun w => ({v, w} : Finset (Fin n))) := by
            intro e he
            obtain ⟨heE, hve, heU⟩ := Finset.mem_filter.mp he
            by_cases hdisj : Disjoint e e₀
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, hve, Finset.subset_sdiff.mpr ⟨heU, hdisj⟩⟩)
            · rw [Finset.not_disjoint_iff] at hdisj
              obtain ⟨w, hwe, hwe0⟩ := hdisj
              have hvw : v ≠ w := fun h => hvnot (h ▸ hwe0)
              have heeq : e = {v, w} := by
                have hpair_sub : ({v, w} : Finset (Fin n)) ⊆ e := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                exact (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvw, h2 e heE])).symm
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwe0, heeq.symm⟩)
          have h1 : (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card ≤
              (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 2 := by
            calc (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card
                ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U') ∪ e₀.image (fun w => ({v, w} : Finset (Fin n)))).card :=
                  Finset.card_le_card hsub
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + (e₀.image (fun w => ({v, w} : Finset (Fin n)))).card :=
                  Finset.card_union_le _ _
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + e₀.card := Nat.add_le_add_left Finset.card_image_le _
              _ = (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 2 := by rw [he₀2]
          have h2' := hdeg v hvT
          have h3 : T'.card = T.card - 2 := by rw [Finset.card_sdiff_of_subset he₀T, he₀2]
          omega
        obtain ⟨M', hM'E, hM'U', hM'disj, hM'cov⟩ := ih T'.card hT'lt U' T' rfl hT'U' hdeg'
        refine ⟨insert e₀ M', Finset.insert_subset he₀E hM'E, ?_, ?_, ?_⟩
        · intro e he; rcases Finset.mem_insert.mp he with rfl | h
          · exact he₀T.trans hTU
          · exact (hM'U' e h).trans Finset.sdiff_subset
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact (Finset.subset_sdiff.mp (hM'U' e₂ h2')).2.symm
          · exact (Finset.subset_sdiff.mp (hM'U' e₁ h1)).2
          · exact hM'disj e₁ h1 e₂ h2' hne
        · intro v hv
          by_cases hve0 : v ∈ e₀
          · exact ⟨e₀, Finset.mem_insert_self _ _, hve0⟩
          · obtain ⟨e, heM', hve⟩ := hM'cov v (Finset.mem_sdiff.mpr ⟨hv, hve0⟩)
            exact ⟨e, Finset.mem_insert_of_mem heM', hve⟩
      · -- T is an independent set in E
        push Not at hEdgeInT
        obtain ⟨u, huT⟩ := Finset.nonempty_iff_ne_empty.mpr hTemp
        have hpos : 0 < (E.filter (fun e => u ∈ e ∧ e ⊆ U)).card := by
          have := hdeg u huT
          have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨u, huT⟩
          omega
        obtain ⟨e₀, he₀f⟩ := Finset.card_pos.mp hpos
        obtain ⟨he₀E, hue₀, he₀U⟩ := Finset.mem_filter.mp he₀f
        have herase : (e₀.erase u).card = 1 := by rw [Finset.card_erase_of_mem hue₀, h2 e₀ he₀E]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase
        have hw_mem : w ∈ e₀.erase u := hw_eq ▸ Finset.mem_singleton_self w
        have huw : u ≠ w := (Finset.mem_erase.mp hw_mem).1.symm
        have he₀eq : e₀ = {u, w} := by rw [← Finset.insert_erase hue₀, hw_eq]
        have hwNotT : w ∉ T := by
          intro hwT
          apply hEdgeInT e₀ he₀E
          rw [he₀eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        let U' := U \ e₀
        let T' := T.erase u
        have hT'lt : T'.card < k := by rw [← hTk]; exact Finset.card_erase_lt_of_mem huT
        have hT'U' : T' ⊆ U' := by
          intro z hz
          obtain ⟨hzu, hzT⟩ := Finset.mem_erase.mp hz
          refine Finset.mem_sdiff.mpr ⟨hTU hzT, ?_⟩
          rw [he₀eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hzu, fun h => hwNotT (h ▸ hzT)⟩
        have hdeg' : ∀ v ∈ T', T'.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card := by
          intro v hv
          obtain ⟨hvu, hvT⟩ := Finset.mem_erase.mp hv
          have hsub : E.filter (fun e => v ∈ e ∧ e ⊆ U) ⊆
              insert ({v, w} : Finset (Fin n)) (E.filter (fun e => v ∈ e ∧ e ⊆ U')) := by
            intro e he
            obtain ⟨heE, hve, heU⟩ := Finset.mem_filter.mp he
            by_cases hdisj : Disjoint e e₀
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heE, hve, Finset.subset_sdiff.mpr ⟨heU, hdisj⟩⟩)
            · rw [Finset.not_disjoint_iff] at hdisj
              obtain ⟨z, hze, hze0⟩ := hdisj
              rw [he₀eq] at hze0; simp only [Finset.mem_insert, Finset.mem_singleton] at hze0
              rcases hze0 with hzu | hzw
              · exfalso; apply hEdgeInT e heE
                have hue : u ∈ e := hzu ▸ hze
                have hpair_sub : ({v, u} : Finset (Fin n)) ⊆ e := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> assumption
                have heeq : e = {v, u} := (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvu, h2 e heE])).symm
                rw [heeq]; intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl <;> assumption
              · have hwe : w ∈ e := hzw ▸ hze
                have hvw : v ≠ w := fun h => hwNotT (h ▸ hvT)
                have hpair_sub : ({v, w} : Finset (Fin n)) ⊆ e := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> assumption
                have heeq : e = {v, w} := (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvw, h2 e heE])).symm
                exact Finset.mem_insert.mpr (Or.inl heeq)
          have h1 : (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card ≤
              (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 1 := by
            calc (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card
                ≤ (insert ({v, w} : Finset (Fin n)) (E.filter (fun e => v ∈ e ∧ e ⊆ U'))).card :=
                  Finset.card_le_card hsub
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 1 := Finset.card_insert_le _ _
          have h2' := hdeg v hvT
          have h3 : T'.card = T.card - 1 := Finset.card_erase_of_mem huT
          omega
        obtain ⟨M', hM'E, hM'U', hM'disj, hM'cov⟩ := ih T'.card hT'lt U' T' rfl hT'U' hdeg'
        refine ⟨insert e₀ M', Finset.insert_subset he₀E hM'E, ?_, ?_, ?_⟩
        · intro e he; rcases Finset.mem_insert.mp he with rfl | h
          · exact he₀U
          · exact (hM'U' e h).trans Finset.sdiff_subset
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact (Finset.subset_sdiff.mp (hM'U' e₂ h2')).2.symm
          · exact (Finset.subset_sdiff.mp (hM'U' e₁ h1)).2
          · exact hM'disj e₁ h1 e₂ h2' hne
        · intro v hv
          by_cases hvu : v = u
          · exact ⟨e₀, Finset.mem_insert_self _ _, hvu ▸ hue₀⟩
          · obtain ⟨e, heM', hve⟩ := hM'cov v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
            exact ⟨e, Finset.mem_insert_of_mem heM', hve⟩

end E19Fournier

end
