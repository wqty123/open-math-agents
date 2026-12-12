import E19m.LowcliqueForwardFast2

open E19LowcliqueForwardFast2

theorem testarith {x y a b : Nat} (hx:x<8192)(hy:y<8192)(h:x+8192*a=y+8192*b): x=y ∧ a=b := by omega

theorem packL_inj_bounded : ∀ {xs ys : List Nat},
    (∀ x ∈ xs, x < 8192) → (∀ y ∈ ys, y < 8192) →
    xs.length = ys.length → packL xs = packL ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hx, hy, hlen, h => by
      simp only [packL] at h
      have hxy : x = y ∧ packL xs = packL ys := by
        have hxb : x < 8192 := hx x (by simp)
        have hyb : y < 8192 := hy y (by simp)
        omega
      have htail : xs = ys := by
        apply packL_inj_bounded
        · intro z hz; exact hx z (by simp [hz])
        · intro z hz; exact hy z (by simp [hz])
        · simpa using hlen
        · exact hxy.2
      rw [hxy.1, htail]
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen

#print axioms packL_inj_bounded
