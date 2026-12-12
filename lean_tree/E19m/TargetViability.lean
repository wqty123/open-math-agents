import E19m.E2E

/-!
Arithmetic justification for exact-support-target viability pruning.

If `W` is a subfamily of a completable large family `H`, then the support already
covered by `W`, plus the maximum support that the remaining cost budget could add,
must still reach the support of `H`.  Triples dominate support gain per unit cost:
size 3/4/5 blocks cost 2/5/9 respectively.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E

namespace E19TargetViability

theorem card_le_three_cost_div2 (U : Finset (Fin 13)) (h3 : 3 ≤ U.card) (h5 : U.card ≤ 5) :
    U.card ≤ 3 * (costof U.card / 2) := by
  interval_cases U.card <;> simp [costof]

theorem sum_div_two_le {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x / 2) ≤ (∑ x ∈ s, f x) / 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (add_le_add_right ih (f a / 2)) (Nat.div_add_div_le_add_div (x := f a) (y := ∑ x ∈ s, f x) (z := 2))

theorem completion_support_bound {W H : Fam} (hWH : W ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5) (hcost : costF H ≤ 23) :
    (H.biUnion id).card ≤ (W.biUnion id).card + 3 * ((23 - costF W) / 2) := by
  classical
  let D : Fam := H \ W
  have hcomp : W ∪ D = H := Finset.union_sdiff_of_subset hWH
  have hsupport : (H.biUnion id).card ≤ (W.biUnion id).card + ∑ U ∈ D, U.card := by
    calc
      (H.biUnion id).card = ((W ∪ D).biUnion id).card := by rw [hcomp]
      _ = ((W.biUnion id) ∪ (D.biUnion id)).card := by rw [Finset.union_biUnion]
      _ ≤ (W.biUnion id).card + (D.biUnion id).card := Finset.card_union_le _ _
      _ ≤ (W.biUnion id).card + ∑ U ∈ D, U.card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
  have hblock : ∀ U ∈ D, U.card ≤ 3 * (costof U.card / 2) := by
    intro U hU
    have hUH : U ∈ H := (Finset.mem_sdiff.mp hU).1
    exact card_le_three_cost_div2 U (hsz U hUH).1 (hsz U hUH).2
  have hsum_card : (∑ U ∈ D, U.card) ≤ 3 * (∑ U ∈ D, costof U.card / 2) := by
    calc
      (∑ U ∈ D, U.card) ≤ ∑ U ∈ D, 3 * (costof U.card / 2) :=
        Finset.sum_le_sum hblock
      _ = 3 * (∑ U ∈ D, costof U.card / 2) := by rw [Finset.mul_sum]
  have hdiv : 3 * (∑ U ∈ D, costof U.card / 2) ≤ 3 * ((∑ U ∈ D, costof U.card) / 2) := by
    exact Nat.mul_le_mul_left 3 (sum_div_two_le D fun U => costof U.card)
  have hdisj : Disjoint W D := by
    exact Finset.disjoint_sdiff
  have hcostsplit : costF H = costF W + ∑ U ∈ D, costof U.card := by
    unfold costF
    rw [← hcomp, Finset.sum_union hdisj]
  have hbudget : (∑ U ∈ D, costof U.card) / 2 ≤ (23 - costF W) / 2 := by
    apply Nat.div_le_div_right
    omega
  have hbudget3 : 3 * ((∑ U ∈ D, costof U.card) / 2) ≤ 3 * ((23 - costF W) / 2) :=
    Nat.mul_le_mul_left 3 hbudget
  exact hsupport.trans (Nat.add_le_add_left ((hsum_card.trans hdiv).trans hbudget3) (W.biUnion id).card)

/-- Exact-support viability is necessary for every intermediate subfamily of a completion. -/
theorem viable_of_subset_completion {W H : Fam} (hWH : W ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5) (hcost : costF H ≤ 23) :
    (W.biUnion id).card ≤ (H.biUnion id).card ∧
      (H.biUnion id).card ≤ (W.biUnion id).card + 3 * ((23 - costF W) / 2) := by
  have hsub : W.biUnion id ⊆ H.biUnion id := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨U, hU, hxU⟩
    exact Finset.mem_biUnion.mpr ⟨U, hWH hU, hxU⟩
  exact ⟨Finset.card_le_card hsub, completion_support_bound hWH hsz hcost⟩


/-! ### Conditional anchored induction and exact-target instantiation -/

theorem reach_large_family_cond {ι : Type*} (states : ι → Fam) (L : Fam → Finset (Fin 13) → Prop)
    (V : Fam → Finset (Fin 13) → Prop)
    (hstep : ∀ i (e : Fin 13 ≃ Fin 13) W B, states i = img e W → L W B → B ∉ W → V W B →
      ∃ i' e', states i' = img e' (insert B W))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13} (hroot : states i0 = img e0 C) (hCH : C ⊆ H)
    (hleg : ∀ W B, W ⊆ H → B ∈ H → B ∉ W → L W B)
    (hvalid : ∀ W B, W ⊆ H → B ∈ H → B ∉ W → V W B) :
    ∃ i e, states i = img e H := by
  classical
  have key : ∀ S : Fam, S ⊆ H → ∃ i e, states i = img e (C ∪ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨i0, e0, by simpa using hroot⟩
    | @insert B S hB ih =>
      intro hS
      obtain ⟨i, e, hi⟩ := ih (subset_trans (subset_insert _ _) hS)
      have hBH : B ∈ H := hS (mem_insert_self _ _)
      by_cases hBC : B ∈ C ∪ S
      · exact ⟨i, e, by rw [union_insert, insert_eq_of_mem hBC]; exact hi⟩
      · have hWH : C ∪ S ⊆ H := union_subset hCH (subset_trans (subset_insert _ _) hS)
        obtain ⟨i', e', h'⟩ := hstep i e _ B hi
          (hleg _ B hWH hBH hBC) hBC (hvalid _ B hWH hBH hBC)
        exact ⟨i', e', by rw [union_insert]; exact h'⟩
  obtain ⟨i, e, h⟩ := key H subset_rfl
  exact ⟨i, e, by rwa [union_eq_right.mpr hCH] at h⟩

/-- Arithmetic viability required from the next state in an exact-support completion. -/
def completionViable (H W : Fam) (B : Finset (Fin 13)) : Prop :=
  ((insert B W).biUnion id).card ≤ (H.biUnion id).card ∧
    (H.biUnion id).card ≤ ((insert B W).biUnion id).card +
      3 * ((23 - costF (insert B W)) / 2)

theorem reach_large_family_exact_target {ι : Type*} (states : ι → Fam)
    {C H : Fam} (hstep : ∀ i (e : Fin 13 ≃ Fin 13) W B, states i = img e W → Legal W B → B ∉ W →
      completionViable H W B → ∃ i' e', states i' = img e' (insert B W))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13} (hroot : states i0 = img e0 C) (hCH : C ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23)
    (hleg : ∀ W B, W ⊆ H → B ∈ H → B ∉ W → Legal W B) :
    ∃ i e, states i = img e H := by
  classical
  apply reach_large_family_cond states Legal (completionViable H) hstep hroot hCH hleg
  intro W B hW hB hBW
  have hins : insert B W ⊆ H := insert_subset hB hW
  exact viable_of_subset_completion hins hsz hcost

end E19TargetViability
