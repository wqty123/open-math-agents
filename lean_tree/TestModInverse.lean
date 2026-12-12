import Mathlib.Tactic

theorem add_mod_of_inverse_endpoint {n c x z : Nat} (hn : 0 < n) (hc : c < n) (hx : x < n)
    (hz : z = (c + n - x) % n) :
    (x + z) % n = c := by
  by_cases hlt : c + n - x < n
  · have hzval : z = c + n - x := by
      rw [hz, Nat.mod_eq_of_lt hlt]
    have hsum : x + z = c + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  · have hge : n ≤ c + n - x := by omega
    have hmod : (c + n - x) % n = c + n - x - n := by
      rw [Nat.mod_eq_sub_mod hge]
      exact Nat.mod_eq_of_lt (by omega)
    have hzval : z = c + n - x - n := by omega
    have hsum : x + z = c := by omega
    rw [hsum, Nat.mod_eq_of_lt hc]

#print axioms add_mod_of_inverse_endpoint
