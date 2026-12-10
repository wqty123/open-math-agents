import Mathlib

/-!
Support-reachability estimates for large blocks.

The exact-support certificates use the following arithmetic fact: if the core family is
extended by additional size-3/4/5 blocks, the number of newly covered vertices is bounded by
the sum of the additional block sizes.  Together with the excess-cost coefficients this gives
the integer half-cost support-gain bound used by the anchored enumeration.
-/

namespace E19SupportReachability

open scoped Classical

/-- Vertices covered by the extension but not by the core. -/
def newVertices (core add : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  ((core ∪ add).biUnion id) \ (core.biUnion id)

def excessCost (a : Finset (Fin 13)) : ℕ :=
  a.card.choose 2 - 1

theorem newVertices_subset_addSupport (core add : Finset (Finset (Fin 13))) :
    newVertices core add ⊆ add.biUnion id := by
  intro z hz
  have hzunion : z ∈ (core ∪ add).biUnion id := (Finset.mem_sdiff.mp hz).1
  have hznotcore : z ∉ core.biUnion id := (Finset.mem_sdiff.mp hz).2
  rw [Finset.mem_biUnion] at hzunion ⊢
  obtain ⟨B, hB, hzB⟩ := hzunion
  rw [Finset.mem_union] at hB
  rcases hB with hcore | hadd
  · exact False.elim (hznotcore (Finset.mem_biUnion.mpr ⟨B, hcore, hzB⟩))
  · exact ⟨B, hadd, hzB⟩

theorem newVertices_card_le_sum_cards (core add : Finset (Finset (Fin 13))) :
    (newVertices core add).card ≤ ∑ a ∈ add, a.card := by
  refine le_trans (Finset.card_le_card (newVertices_subset_addSupport core add)) ?_
  exact Finset.card_biUnion_le

theorem sum_card_eq_size_counts (A : Finset (Finset (Fin 13)))
    (hlo : ∀ a ∈ A, 3 ≤ a.card) (hhi : ∀ a ∈ A, a.card ≤ 5) :
    ∑ a ∈ A, a.card =
      3 * (A.filter fun a => a.card = 3).card +
      4 * (A.filter fun a => a.card = 4).card +
      5 * (A.filter fun a => a.card = 5).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have h3 : 3 ≤ a.card := hlo a ha
  have h5 : a.card ≤ 5 := hhi a ha
  interval_cases a.card <;> simp

theorem sum_excessCost_eq_size_counts (A : Finset (Finset (Fin 13)))
    (hlo : ∀ a ∈ A, 3 ≤ a.card) (hhi : ∀ a ∈ A, a.card ≤ 5) :
    ∑ a ∈ A, excessCost a =
      2 * (A.filter fun a => a.card = 3).card +
      5 * (A.filter fun a => a.card = 4).card +
      9 * (A.filter fun a => a.card = 5).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have h3 : 3 ≤ a.card := hlo a ha
  have h5 : a.card ≤ 5 := hhi a ha
  have hcases : a.card = 3 ∨ a.card = 4 ∨ a.card = 5 := by omega
  rcases hcases with hc | hc | hc
  · simp [excessCost, hc]
  · rw [excessCost, hc]
    norm_num [Nat.choose]
  · rw [excessCost, hc]
    norm_num [Nat.choose]

theorem support_gain_bound (n3 n4 n5 cost gain : ℕ)
    (hcost : cost = 2*n3+5*n4+9*n5)
    (hgain : gain ≤ 3*n3+4*n4+5*n5) :
    gain ≤ 3*(cost/2) := by
  by_cases hz : n4 + n5 = 0
  · have h4 : n4 = 0 := by omega
    have h5 : n5 = 0 := by omega
    subst h4; subst h5
    omega
  · have hpos : 1 ≤ n4 + n5 := by omega
    have hs : 2*gain + 7*(n4+n5) ≤ 3*cost := by omega
    omega

theorem support_reachable_gain_bound (n3 n4 n5 addcost gain remaining : ℕ)
    (hcost : addcost = 2*n3+5*n4+9*n5)
    (hgain : gain ≤ 3*n3+4*n4+5*n5)
    (hrem : addcost ≤ remaining) :
    gain ≤ 3*(remaining/2) := by
  have h1 := support_gain_bound n3 n4 n5 addcost gain hcost hgain
  have h2 : addcost / 2 ≤ remaining / 2 := Nat.div_le_div_right hrem
  omega

/-- Packaged form used by exact-support enumeration: with a remaining excess-cost budget,
an extension by size-3/4/5 blocks can cover at most `3 * (remaining / 2)` new vertices. -/
theorem newVertices_card_support_bound
    (core add : Finset (Finset (Fin 13))) (remaining : ℕ)
    (hlo : ∀ a ∈ add, 3 ≤ a.card)
    (hhi : ∀ a ∈ add, a.card ≤ 5)
    (hcost_le : ∑ a ∈ add, excessCost a ≤ remaining) :
    (newVertices core add).card ≤ 3 * (remaining / 2) := by
  let n3 := (add.filter fun a => a.card = 3).card
  let n4 := (add.filter fun a => a.card = 4).card
  let n5 := (add.filter fun a => a.card = 5).card
  let gain := ∑ a ∈ add, a.card
  let addcost := ∑ a ∈ add, excessCost a
  have hgain0 : (newVertices core add).card ≤ gain :=
    newVertices_card_le_sum_cards core add
  have hgain : gain = 3*n3+4*n4+5*n5 := by
    dsimp [gain, n3, n4, n5]
    exact sum_card_eq_size_counts add hlo hhi
  have hcost : addcost = 2*n3+5*n4+9*n5 := by
    dsimp [addcost, n3, n4, n5]
    exact sum_excessCost_eq_size_counts add hlo hhi
  have hbound : gain ≤ 3*(remaining/2) := by
    exact support_reachable_gain_bound n3 n4 n5 addcost gain remaining hcost (le_of_eq hgain) hcost_le
  exact le_trans hgain0 hbound

#print axioms E19SupportReachability.newVertices_card_support_bound
#print axioms E19SupportReachability.sum_excessCost_eq_size_counts


theorem coreSupport_subset_unionSupport (core add : Finset (Finset (Fin 13))) :
    core.biUnion id ⊆ (core ∪ add).biUnion id := by
  intro z hz
  rw [Finset.mem_biUnion] at hz ⊢
  obtain ⟨B,hB,hzB⟩ := hz
  exact ⟨B, Finset.mem_union.mpr (Or.inl hB), hzB⟩

theorem unionSupport_eq_core_union_new (core add : Finset (Finset (Fin 13))) :
    (core ∪ add).biUnion id = (core.biUnion id) ∪ newVertices core add := by
  classical
  unfold newVertices
  ext z
  by_cases hzcore : z ∈ core.biUnion id
  · simp [hzcore, coreSupport_subset_unionSupport core add hzcore]
  · simp [hzcore]

theorem support_reaches_with_remaining_budget
    (core add : Finset (Finset (Fin 13))) (remaining T : ℕ)
    (hlo : ∀ a ∈ add, 3 ≤ a.card)
    (hhi : ∀ a ∈ add, a.card ≤ 5)
    (hcost_le : ∑ a ∈ add, excessCost a ≤ remaining)
    (htotal : ((core ∪ add).biUnion id).card = T) :
    T ≤ (core.biUnion id).card + 3 * (remaining / 2) := by
  have hnew := newVertices_card_support_bound core add remaining hlo hhi hcost_le
  have hunion := unionSupport_eq_core_union_new core add
  have hcardle : ((core ∪ add).biUnion id).card ≤
      (core.biUnion id).card + (newVertices core add).card := by
    rw [hunion]
    exact Finset.card_union_le _ _
  omega

#print axioms E19SupportReachability.support_reaches_with_remaining_budget

end E19SupportReachability
