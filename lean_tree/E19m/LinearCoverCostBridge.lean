import E19m.LinearCoverCost
import E19m.Sat

/-!
Bridge from exact linear-cover pair counting to the `costF ≤ 23` hypothesis used by
anchored highclique saturation.  For block sizes 3/4/5, `costof` is exactly
`choose 2 - 1`, so the dense-artifact cost bound applies without redoing pair counting.
-/

open Finset E19Atomic E19Sat E19LinearCoverCost

namespace E19LinearCoverCostBridge

theorem costof_eq_choose_two_sub_one {k : ℕ} (h3 : 3 ≤ k) (h5 : k ≤ 5) :
    costof k = k.choose 2 - 1 := by
  interval_cases k <;> rfl

theorem costF_le_23_of_exact_linear_cover (L : Finset (Finset (Fin 13)))
    (hsz : ∀ a ∈ L, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    costF L ≤ 23 := by
  have hsize2 : ∀ a ∈ L, 2 ≤ a.card := fun a ha => Nat.le_trans (by omega) (hsz a ha).1
  have hbound := sum_excess_le_23 L hsize2 hlin hcov h55
  have hfilt : L.filter (fun b => 3 ≤ b.card) = L := by
    rw [Finset.filter_true_of_mem]
    intro a ha
    exact (hsz a ha).1
  rw [hfilt] at hbound
  have hcongr : costF L = ∑ a ∈ L, (a.card.choose 2 - 1) := by
    unfold costF
    exact Finset.sum_congr rfl fun a ha => costof_eq_choose_two_sub_one (hsz a ha).1 (hsz a ha).2
  rw [hcongr]
  exact hbound

#print axioms costF_le_23_of_exact_linear_cover

end E19LinearCoverCostBridge
