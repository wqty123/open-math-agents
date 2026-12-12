import E19m.LowcliquePackReflection

open E19LowcliqueForwardFast2

namespace TestPackInverse

theorem bits_zero13_eq_mod (x : Nat) : bits x 0 13 = x % 8192 := by
  unfold bits
  rw [Nat.shiftRight_zero]
  exact Nat.and_two_pow_sub_one_eq_mod x 13

theorem shift13_eq_div (x : Nat) : x >>> 13 = x / 8192 := by
  exact Nat.shiftRight_eq_div_pow x 13

theorem unpackP_packL_bounded : ∀ xs depth,
    (∀ x ∈ xs, x < 8192) → xs.length = depth → unpackP (packL xs) depth = xs
  | [], 0, _, _ => rfl
  | x :: xs, depth + 1, hb, hlen => by
      simp only [packL, unpackP, List.length_cons] at *
      have hx : x < 8192 := hb x (by simp)
      have htailbounds : ∀ y ∈ xs, y < 8192 := fun y hy => hb y (by simp [hy])
      have hdepth : xs.length = depth := by omega
      have hhead : (x + 8192 * packL xs) % 8192 = x := by omega
      have hshift : (x + 8192 * packL xs) / 8192 = packL xs := by omega
      rw [bits_zero13_eq_mod, hhead, shift13_eq_div, hshift,
        unpackP_packL_bounded xs depth htailbounds hdepth]
  | [], depth + 1, _, hlen => by simp at hlen
  | x :: xs, 0, _, hlen => by simp at hlen

#print axioms unpackP_packL_bounded
end TestPackInverse
