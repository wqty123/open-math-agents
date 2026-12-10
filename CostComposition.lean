import Mathlib.Tactic

namespace LowcliqueCost

/-- Cost contribution `2*n3 + 5*n4 + 9*n5`, where `n3,n4,n5` count
block sizes 3,4,5. Equivalently, for total order `n`, cost is `2*n+3*n4+7*n5`. -/
def cost (n3 n4 n5 : Nat) : Nat := 2*n3 + 5*n4 + 9*n5

theorem cost_eq_twice_add (n3 n4 n5 : Nat) :
    cost n3 n4 n5 = 2*(n3+n4+n5) + 3*n4 + 7*n5 := by
  unfold cost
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
    (n4 ≤ 3 ∧ n5 = 0 ∧ n3 + n4 = 7) ∨
    (n4 = 0 ∧ n5 = 1 ∧ n3 = 6) := by
  unfold cost at hc
  omega

end LowcliqueCost
