import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Cost budget transferred through an extra block

For an order-8 critical core embedded in a larger family, one extra large block already
contributes at least two pair-cost units.  Hence a total pair-cost budget of 23 leaves at most
21 for the eight core blocks.  The first theorem is purely combinatorial; the second exposes the
usual block-size instantiation explicitly.
-/

namespace Order8ExtraBlockCost

open Finset

/-- Generic cost transfer: eight distinct core terms plus one distinct extra term cost at
least two, inside a total budget of 23, force the eight core terms to cost at most 21. -/
theorem core_cost_le21_of_extra
    {m : Nat} (costs : Fin m → Nat) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (hbudget : (∑ i : Fin m, costs i) ≤ 23)
    {j : Fin m} (hjextra : ∀ i : Fin 8, embed i ≠ j) (hjcost : 2 ≤ costs j) :
    (∑ i : Fin 8, costs (embed i)) ≤ 21 := by
  classical
  let core : Finset (Fin m) := Finset.univ.image embed
  have hcorecard : core.card = 8 := by
    simp [core, Finset.card_image_of_injective _ hinj, Fintype.card_fin]
  have hjnotcore : j ∉ core := by
    intro hj
    rcases Finset.mem_image.mp hj with ⟨i,_,hij⟩
    exact hjextra i hij
  have hsub : core ∪ {j} ⊆ Finset.univ := Finset.subset_univ _
  have hsum_le_total : (∑ x ∈ core ∪ {j}, costs x) ≤ ∑ i : Fin m, costs i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x hxun hxsub; exact Nat.zero_le _)
  have hdisj : Disjoint core ({j} : Finset (Fin m)) := by
    rw [Finset.disjoint_singleton_right]
    exact hjnotcore
  have hsum_union : (∑ x ∈ core ∪ {j}, costs x) = (∑ x ∈ core, costs x) + costs j := by
    rw [Finset.sum_union hdisj]
    simp
  have hcoresum : (∑ x ∈ core, costs x) = ∑ i : Fin 8, costs (embed i) := by
    unfold core
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact hinj hab
  omega


/-- An order-8 core strictly embedded in a larger ambient family has at least one extra index.
This is the explicit `m≥9 ⇒ ∃ extra block` derivation used in the lowclique case split. -/
theorem exists_extra_index_of_eight_lt
    {m : Nat} (embed : Fin 8 → Fin m) (hinj : Function.Injective embed)
    (hm : 8 < m) : ∃ j : Fin m, ∀ i : Fin 8, embed i ≠ j := by
  classical
  let core : Finset (Fin m) := Finset.univ.image embed
  have hcorecard : core.card = 8 := by
    simp [core, Finset.card_image_of_injective _ hinj, Fintype.card_fin]
  have hnotall : core ≠ Finset.univ := by
    intro h
    have hmcard : (Finset.univ : Finset (Fin m)).card = m := by simp [Fintype.card_fin]
    have h8m : 8 = m := by
      rw [← hcorecard, h, hmcard]
    omega
  have hmissing : (Finset.univ \ core).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ core := by
      intro x _
      by_contra hx
      have hxsdiff : x ∈ Finset.univ \ core := by
        simp [hx]
      rw [hempty] at hxsdiff
      simp at hxsdiff
    have heq : core = Finset.univ :=
      Subset.antisymm (Finset.subset_univ core) hsub
    exact hnotall heq
  rcases hmissing with ⟨j,hj⟩
  refine ⟨j,?_⟩
  intro i hij
  have hjcore : j ∈ core := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hij⟩
  have hjnot : j ∉ core := (Finset.mem_sdiff.mp hj).2
  exact hjnot hjcore

/-- Combined explicit transfer theorem: strict embedding of the order-8 core in the ambient
large-block family yields an extra block, and if that block costs at least two then the core
pair-cost is at most 21. -/
theorem core_cost_le21_of_embedded_extra_block
    {m : Nat} (costs : Fin m → Nat) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (hm : 8 < m)
    (hbudget : (∑ i : Fin m, costs i) ≤ 23)
    (hextra_cost : ∀ j : Fin m, (∀ i : Fin 8, embed i ≠ j) → 2 ≤ costs j) :
    (∑ i : Fin 8, costs (embed i)) ≤ 21 := by
  rcases exists_extra_index_of_eight_lt embed hinj hm with ⟨j,hj⟩
  exact core_cost_le21_of_extra costs embed hinj hbudget hj (hextra_cost j hj)

/-- Every block of size at least three contributes at least two units in the standard
pair-cost accounting `choose(size,2)-1`. -/
theorem pair_cost_two_le_of_size_three_le {s : Nat} (hs : 3 ≤ s) :
    2 ≤ s * (s - 1) / 2 - 1 := by
  have hs3 : s = 3 ∨ 4 ≤ s := by omega
  rcases hs3 with rfl | hs4
  · decide
  · have hs1 : 3 ≤ s - 1 := by omega
    have hmul4 : 4 * 3 ≤ s * (s - 1) := Nat.mul_le_mul hs4 hs1
    have hmul12 : 12 ≤ s * (s - 1) := by omega
    have hge : 6 ≤ s * (s - 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      omega
    omega

#print axioms exists_extra_index_of_eight_lt
#print axioms core_cost_le21_of_embedded_extra_block
#print axioms pair_cost_two_le_of_size_three_le

end Order8ExtraBlockCost
