import Mathlib.Tactic

namespace LowcliqueCost

/-- Cost contribution `2*n3 + 5*n4 + 9*n5`, where `n3,n4,n5` count
block sizes 3,4,5. Equivalently, for total order `n`, cost is `2*n+3*n4+7*n5`. -/
def cost (n3 n4 n5 : Nat) : Nat := 2*n3 + 5*n4 + 9*n5


/-- Arithmetic bridge from the pair-count inequality to the lowclique cost cap.
Here `pairSum = 3*n3 + 6*n4 + 10*n5` is the sum of `choose(|B|,2)`
over `m = n3+n4+n5` large blocks.  Subtracting one for each block gives
`2*n3 + 5*n4 + 9*n5`. -/
theorem cost_le_of_pair_sum_le {n3 n4 n5 m pairSum : Nat}
    (hm : m = n3+n4+n5)
    (hpair : pairSum = 3*n3 + 6*n4 + 10*n5)
    (hle : pairSum ≤ m + 23) :
    cost n3 n4 n5 ≤ 23 := by
  unfold cost
  omega

/-- The same bridge with `m` and `pairSum` expanded, for direct use after a
vertex-sum/pair-partition lemma. -/
theorem cost_le_of_expanded_pair_sum_le {n3 n4 n5 : Nat}
    (hle : 3*n3 + 6*n4 + 10*n5 ≤ (n3+n4+n5) + 23) :
    cost n3 n4 n5 ≤ 23 := by
  unfold cost
  omega

theorem cost_eq_twice_add (n3 n4 n5 : Nat) :
    cost n3 n4 n5 = 2*(n3+n4+n5) + 3*n4 + 7*n5 := by
  unfold cost
  omega

/-- The cost cap itself bounds the number of large blocks by11, since every
large block has cost at least2. -/
theorem block_count_le_11 {n3 n4 n5 : Nat}
    (hc : cost n3 n4 n5 ≤ 23) : n3+n4+n5 ≤ 11 := by
  unfold cost at hc
  omega

theorem composition_order11 {n3 n4 n5 : Nat}
    (hn : n3+n4+n5 = 11) (hc : cost n3 n4 n5 ≤ 23) :
    n3 = 11 ∧ n4 = 0 ∧ n5 = 0 := by
  unfold cost at hc
  omega

theorem composition_order10 {n3 n4 n5 : Nat}
    (hn : n3+n4+n5 = 10) (hc : cost n3 n4 n5 ≤ 23) :
    (n3 = 10 ∧ n4 = 0 ∧ n5 = 0) ∨
    (n3 = 9 ∧ n4 = 1 ∧ n5 = 0) := by
  unfold cost at hc
  omega

theorem composition_order9 {n3 n4 n5 : Nat}
    (hn : n3+n4+n5 = 9) (hc : cost n3 n4 n5 ≤ 23) :
    (n3 = 9 ∧ n4 = 0 ∧ n5 = 0) ∨
    (n3 = 8 ∧ n4 = 1 ∧ n5 = 0) := by
  unfold cost at hc
  omega

theorem composition_order8 {n3 n4 n5 : Nat}
    (hn : n3+n4+n5 = 8) (hc : cost n3 n4 n5 ≤ 23) :
    (n3 = 8 ∧ n4 = 0 ∧ n5 = 0) ∨
    (n3 = 7 ∧ n4 = 1 ∧ n5 = 0) ∨
    (n3 = 6 ∧ n4 = 2 ∧ n5 = 0) ∨
    (n3 = 7 ∧ n4 = 0 ∧ n5 = 1) := by
  unfold cost at hc
  omega

theorem composition_order7 {n3 n4 n5 : Nat}
    (hn : n3+n4+n5 = 7) (hc : cost n3 n4 n5 ≤ 23) :
    (n3 = 7 ∧ n4 = 0 ∧ n5 = 0) ∨
    (n3 = 6 ∧ n4 = 1 ∧ n5 = 0) ∨
    (n3 = 5 ∧ n4 = 2 ∧ n5 = 0) ∨
    (n3 = 4 ∧ n4 = 3 ∧ n5 = 0) ∨
    (n3 = 6 ∧ n4 = 0 ∧ n5 = 1) := by
  unfold cost at hc
  omega

/-- Explicit finite size-composition list for six large blocks.  This is the
arithmetical entry point for the clique6/PBD classification. -/
theorem composition_order6 {n3 n4 n5 : Nat}
    (hn : n3+n4+n5 = 6) (hc : cost n3 n4 n5 ≤ 23) :
    (n3 = 6 ∧ n4 = 0 ∧ n5 = 0) ∨
    (n3 = 5 ∧ n4 = 1 ∧ n5 = 0) ∨
    (n3 = 4 ∧ n4 = 2 ∧ n5 = 0) ∨
    (n3 = 3 ∧ n4 = 3 ∧ n5 = 0) ∨
    (n3 = 5 ∧ n4 = 0 ∧ n5 = 1) ∨
    (n3 = 4 ∧ n4 = 1 ∧ n5 = 1) := by
  unfold cost at hc
  omega

end LowcliqueCost

namespace LowcliqueCost

/-- Cost of one block of size `s`, namely `choose(s,2)-1` for `s∈{3,4,5}`. -/
def blockCost : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 9
  | _ => 0

theorem blockCost_three : blockCost 3 = 2 := rfl
theorem blockCost_four : blockCost 4 = 5 := rfl
theorem blockCost_five : blockCost 5 = 9 := rfl

/-- If a core already costs at least20 and the total cap is23, no size-4
or size-5 block can be added. -/
theorem no_size4_extension {coreCost : Nat}
    (hcore : 20 ≤ coreCost) (h : coreCost + blockCost 4 ≤ 23) : False := by
  rw [blockCost_four] at h
  omega

theorem no_size5_extension {coreCost : Nat}
    (hcore : 20 ≤ coreCost) (h : coreCost + blockCost 5 ≤ 23) : False := by
  rw [blockCost_five] at h
  omega

/-- Two triple extensions already cost at least4, so they cannot fit after a
cost20 core under the cap23. -/
theorem no_two_triple_extensions {coreCost : Nat}
    (hcore : 20 ≤ coreCost) (h : coreCost + 2*blockCost 3 ≤ 23) : False := by
  rw [blockCost_three] at h
  omega

/-- Thus the residual extension budget after a cost20-or-more core is at most3. -/
theorem extension_budget_le_three {coreCost : Nat}
    (hcore : 20 ≤ coreCost) (htotal : coreCost ≤ 23) : 23-coreCost ≤ 3 := by
  omega

end LowcliqueCost
