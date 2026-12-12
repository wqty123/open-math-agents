import Mathlib.Tactic.IntervalCases

namespace RoundRobinPairAlgebraNat

def sameUnorderedPair (a b c d : Nat) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem cyclic_pair_eq_of_intersect_mod13
    {a b c d : Nat} (ha : a < 13) (hb : b < 13) (hc : c < 13) (hd : d < 13)
    (hsum : (a + b) % 13 = (c + d) % 13)
    (hshare : a = c ∨ a = d ∨ b = c ∨ b = d) :
    sameUnorderedPair a b c d := by
  rcases hshare with h | h | h | h
  · left
    constructor
    · exact h
    · omega
  · right
    constructor
    · exact h
    · omega
  · right
    constructor
    · omega
    · exact h
  · left
    constructor
    · omega
    · exact h

theorem cyclic_same_color_pairs_intersect_only_if_same_mod13
    {a b c d : Nat} (ha : a < 13) (hb : b < 13) (hc : c < 13) (hd : d < 13)
    (hcolor : (a + b) % 13 = (c + d) % 13) :
    (a = c ∨ a = d ∨ b = c ∨ b = d) → sameUnorderedPair a b c d :=
  cyclic_pair_eq_of_intersect_mod13 ha hb hc hd hcolor


theorem cyclic_pair_color_ne_of_intersect_of_distinct_mod13
    {a b c d : Nat} (ha : a < 13) (hb : b < 13) (hc : c < 13) (hd : d < 13)
    (hshare : a = c ∨ a = d ∨ b = c ∨ b = d)
    (hne : ¬ sameUnorderedPair a b c d) :
    (a + b) % 13 ≠ (c + d) % 13 := by
  intro hcolor
  exact hne (cyclic_pair_eq_of_intersect_mod13 ha hb hc hd hcolor hshare)

#print axioms cyclic_pair_eq_of_intersect_mod13
#print axioms cyclic_pair_color_ne_of_intersect_of_distinct_mod13
#print axioms cyclic_same_color_pairs_intersect_only_if_same_mod13

end RoundRobinPairAlgebraNat
