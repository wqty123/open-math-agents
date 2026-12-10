import Mathlib.Tactic

open Finset
open scoped Classical

/-- Edges deleted because their color is forbidden at a vertex use distinct colors,
so their number is bounded by the number of forbidden colors. -/
theorem card_incident_forbidden_le {n : ℕ}
    (E : Finset (Finset (Fin n))) (c : E → Fin 5)
    (hprop : ∀ e₁ e₂ : E, e₁ ≠ e₂ → (e₁.1 ∩ e₂.1).Nonempty → c e₁ ≠ c e₂)
    (v : Fin n) (F : Finset (Fin 5)) :
    (E.attach.filter fun e => v ∈ e.1 ∧ c e ∈ F).card ≤ F.card := by
  let S := E.attach.filter fun e => v ∈ e.1 ∧ c e ∈ F
  have hinj : Set.InjOn (fun e : E => c e) S := by
    intro e₁ he₁ e₂ he₂ hce
    by_contra hne
    have hv1 : v ∈ e₁.1 := (mem_filter.mp he₁).2.1
    have hv2 : v ∈ e₂.1 := (mem_filter.mp he₂).2.1
    have hmeet : (e₁.1 ∩ e₂.1).Nonempty := ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩
    exact hprop e₁ e₂ hne hmeet hce
  have hcard : S.card = (S.image fun e => c e).card := by
    rw [Finset.card_image_of_injOn]
    exact hinj
  have hsub : (S.image fun e => c e) ⊆ F := by
    intro γ hγ
    rcases mem_image.mp hγ with ⟨e, he, rfl⟩
    exact (mem_filter.mp he).2.2
  calc (E.attach.filter fun e => v ∈ e.1 ∧ c e ∈ F).card
      = S.card := rfl
    _ = (S.image fun e => c e).card := hcard
    _ ≤ F.card := Finset.card_le_card hsub

/-- After deleting forbidden-color edges, the residual degree at a vertex is the
original degree minus at most the number of forbidden colors. -/
theorem incident_degree_sub_forbidden_le_surviving {n : ℕ}
    (E : Finset (Finset (Fin n))) (c : E → Fin 5)
    (hprop : ∀ e₁ e₂ : E, e₁ ≠ e₂ → (e₁.1 ∩ e₂.1).Nonempty → c e₁ ≠ c e₂)
    (v : Fin n) (F : Finset (Fin 5)) :
    (E.attach.filter fun e => v ∈ e.1).card - F.card ≤
      (E.attach.filter fun e => v ∈ e.1 ∧ c e ∉ F).card := by
  let I := E.attach.filter fun e => v ∈ e.1
  let B := E.attach.filter fun e => v ∈ e.1 ∧ c e ∈ F
  let G := E.attach.filter fun e => v ∈ e.1 ∧ c e ∉ F
  have hpart : I.card = B.card + G.card := by
    classical
    have hsplit := Finset.card_filter_add_card_filter_not (s := I) (p := fun e => c e ∈ F)
    have hbeq : I.filter (fun e => c e ∈ F) = B := by
      ext e
      simp [I, B]
    have hgeq : I.filter (fun e => ¬ c e ∈ F) = G := by
      ext e
      simp [I, G]
    rw [hbeq, hgeq] at hsplit
    exact hsplit.symm
  have hb := card_incident_forbidden_le E c hprop v F
  have hgcard : G.card = I.card - B.card := by omega
  calc I.card - F.card ≤ I.card - B.card := Nat.sub_le_sub_left hb I.card
    _ = G.card := hgcard.symm
    _ = (E.attach.filter fun e => v ∈ e.1 ∧ c e ∉ F).card := rfl

#print axioms incident_degree_sub_forbidden_le_surviving
