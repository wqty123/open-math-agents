import E19m.Sat

/-! Cost bound from pair counting.  `sum_choose_two_eq` / `sum_excess_add_card` are copied
verbatim from `reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean` (E19H1Analytic). -/

open Finset

namespace E19Cost

/-- Global pair-counting identity on any complete linear space `(Fin n, L)`. -/
lemma sum_choose_two_eq {n : ℕ} (L : Finset (Finset (Fin n)))
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, a.card.choose 2 = n.choose 2 := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hP_card : P.card = n.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpw : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint (a.powersetCard 2) (b.powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := Finset.mem_powersetCard.mp hp2
    have hsub : p ⊆ a ∩ b := Finset.subset_inter hpa hpb
    have h2le : 2 ≤ (a ∩ b).card := hp2c ▸ Finset.card_le_card hsub
    have := hlin a ha b hb hab
    omega
  have hunion : L.biUnion (fun a => a.powersetCard 2) = P := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, P, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨_, _, _, hc⟩; exact hc
    · intro hc
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
      refine ⟨e, heL, ?_, hc⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hcard_eq := congrArg Finset.card hunion
  rw [Finset.card_biUnion hpw, hP_card] at hcard_eq
  simpa only [Finset.card_powersetCard] using hcard_eq

/-- Excess-plus-cardinality identity: `∑_{a ∈ L} (C(|a|,2) - 1) + |L| = C(n, 2)`. -/
lemma sum_excess_add_card {n : ℕ} (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, (a.card.choose 2 - 1) + L.card = n.choose 2 := by
  have hsum := sum_choose_two_eq L hsize hlin hcov
  have hge1 : ∀ a ∈ L, 1 ≤ a.card.choose 2 := fun a ha => by
    have h2 : (2 : ℕ).choose 2 = 1 := rfl
    exact h2 ▸ Nat.choose_le_choose 2 (hsize a ha)
  have hadd := Finset.sum_add_distrib (s := L) (f := fun a => a.card.choose 2 - 1) (g := fun _ => 1)
  have hcongr : ∑ a ∈ L, (a.card.choose 2 - 1 + 1) = ∑ a ∈ L, a.card.choose 2 :=
    Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hge1 a ha)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hadd
  omega

theorem costof_le_excess {k : ℕ} (hk : 3 ≤ k) : E19Sat.costof k ≤ k.choose 2 - 1 := by
  unfold E19Sat.costof
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k <;> decide
  · have h10 : (5 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 h
    have : (5 : ℕ).choose 2 = 10 := rfl
    split_ifs <;> omega

/-- On a complete linear space with at least 55 lines, the large lines have total cost ≤ 23. -/
theorem costF_large_le (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    E19Sat.costF (L.filter (fun A => 3 ≤ A.card)) ≤ 23 := by
  have hall := sum_excess_add_card L hsize hlin hcov
  have h78 : (13 : ℕ).choose 2 = 78 := rfl
  rw [h78] at hall
  unfold E19Sat.costF
  calc ∑ U ∈ L.filter (fun A => 3 ≤ A.card), E19Sat.costof U.card
      ≤ ∑ U ∈ L.filter (fun A => 3 ≤ A.card), (U.card.choose 2 - 1) :=
        Finset.sum_le_sum fun U hU => costof_le_excess (mem_filter.mp hU).2
    _ ≤ ∑ U ∈ L, (U.card.choose 2 - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ 23 := by omega

end E19Cost
