import Mathlib

/-!
Pair-counting cost bound for linear exact covers on thirteen vertices.

These lemmas are extracted unchanged in substance from the already kernel-accepted dense
Erdos19 analytic proof artifacts, so downstream census/padding integration can use the cost
bound without reproving finite double counting.
-/

namespace E19LinearCoverCost

open Finset
open scoped Classical

theorem sum_choose_two_eq (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, a.card.choose 2 = 78 := by
  let P : Finset (Finset (Fin 13)) := (Finset.univ : Finset (Fin 13)).powersetCard 2
  have hP_card : P.card = 78 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; rfl
  have hpw : (L : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint (a.powersetCard 2) (b.powersetCard 2)
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := Finset.mem_powersetCard.mp hp2
    have h2le : 2 ≤ (a ∩ b).card := hp2c ▸ Finset.card_le_card (Finset.subset_inter hpa hpb)
    have := hlin a ha b hb hab; omega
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

theorem sum_excess_le_23 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23 := by
  have hsum := sum_choose_two_eq L hlin hcov
  have hge1 : ∀ a ∈ L, 1 ≤ a.card.choose 2 := fun a ha => by
    have h2 : (2 : ℕ).choose 2 = 1 := rfl
    exact h2 ▸ Nat.choose_le_choose 2 (hsize a ha)
  have hadd := Finset.sum_add_distrib (s := L) (f := fun a => a.card.choose 2 - 1) (g := fun _ => 1)
  have hcongr : ∑ a ∈ L, (a.card.choose 2 - 1 + 1) = ∑ a ∈ L, a.card.choose 2 :=
    Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hge1 a ha)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hadd
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a : Finset (Fin 13) => a.card.choose 2 - 1)
    (Finset.filter_subset (fun b => 3 ≤ b.card) L) (fun _ _ _ => Nat.zero_le _)
  omega

#print axioms E19LinearCoverCost.sum_choose_two_eq
#print axioms E19LinearCoverCost.sum_excess_le_23

/-- Any subfamily of large blocks inherits the same excess-cost bound. -/
theorem sum_excess_subset_le_23 (L C : Finset (Finset (Fin 13)))
    (hC : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    ∑ a ∈ C, (a.card.choose 2 - 1) ≤ 23 := by
  refine le_trans ?_ (sum_excess_le_23 L hsize hlin hcov h55)
  exact Finset.sum_le_sum_of_subset_of_nonneg hC fun _ _ _ => Nat.zero_le _

#print axioms E19LinearCoverCost.sum_excess_subset_le_23


/-- The residual excess-cost budget outside a chosen core subfamily. -/
theorem remaining_excess_cost_le (L C : Finset (Finset (Fin 13)))
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (htotal : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23) :
    ∑ a ∈ (L.filter (fun b => 3 ≤ b.card)) \ C, (a.card.choose 2 - 1) ≤
      23 - ∑ a ∈ C, (a.card.choose 2 - 1) := by
  have hsplit := Finset.sum_sdiff (s₁ := C) (s₂ := L.filter (fun b => 3 ≤ b.card)) hsub
    (f := fun a => a.card.choose 2 - 1)
  omega

#print axioms E19LinearCoverCost.remaining_excess_cost_le

end E19LinearCoverCost
