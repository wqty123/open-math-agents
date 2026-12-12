import E19m.LowcliquePermMaskReflection
import Mathlib.Data.List.Sort

/-!
Packed-row key reflection.

The certificate stream uses numeric packed-row keys for fast lookup.  This module proves
the collision-freedom property needed to transport those keys back to exact sorted mask
rows, without trusting a canonicalizer.
-/

open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2 E19LowcliquePermMaskReflection

namespace E19LowcliquePackReflection

theorem length_unpackP (row : Nat) : ∀ depth, (unpackP row depth).length = depth
  | 0 => rfl
  | depth + 1 => by
      simp [unpackP, length_unpackP (row >>> 13) depth]

theorem bits_zero13_eq_mod (x : Nat) : bits x 0 13 = x % 8192 := by
  unfold bits
  rw [Nat.shiftRight_zero]
  exact Nat.and_two_pow_sub_one_eq_mod x 13

theorem shift13_eq_div (x : Nat) : x >>> 13 = x / 8192 := by
  exact Nat.shiftRight_eq_div_pow x 13

/-- Unpacking a bounded packed row recovers it exactly. -/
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

/-- Base-8192 row packing is injective on bounded rows of equal length. -/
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

theorem wfBlocks_bounds_local {row : List Nat} (hwf : wfBlocks row = true) :
    ∀ x ∈ row, x < 8192 := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  exact hwf.1

/-- A keyed catalog row is exact: the numeric lookup key is the packing of the stored
sorted mask row, and the row itself is well-formed. -/
def keyedRowOK (depth key : Nat) (row : List Nat) : Bool :=
  decide (row.length = depth) && wfBlocks row && decide (key = packL row)

theorem keyedRowOK_spec {depth key : Nat} {row : List Nat}
    (h : keyedRowOK depth key row = true) :
    row.length = depth ∧ wfBlocks row = true ∧ key = packL row := by
  simp only [keyedRowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem keyedRow_unique {depth key : Nat} {row row' : List Nat}
    (h : keyedRowOK depth key row = true) (h' : keyedRowOK depth key row' = true) :
    row = row' := by
  rcases keyedRowOK_spec h with ⟨hlen, hwf, hkey⟩
  rcases keyedRowOK_spec h' with ⟨hlen', hwf', hkey'⟩
  apply packL_inj_bounded
  · exact wfBlocks_bounds_local hwf
  · exact wfBlocks_bounds_local hwf'
  · rw [hlen, hlen']
  · rw [← hkey, ← hkey']


/-- Positive isomorphism check against a packed row key.  The relabeled row is bounded
explicitly so key collision-freedom does not depend on unproved arithmetic properties of
the permutation encoding. -/
def isoRowKeyFastPermOK (w added : Nat) (parent : List Nat) (key : Nat) : Bool :=
  let rr := ((added :: parent).map (applyMaskPosFast 13 w)).insertionSort (· ≤ ·)
  permMaskOK w && rr.all (· < 8192) && decide (key = packL rr)


#print axioms unpackP_packL_bounded
#print axioms packL_inj_bounded
#print axioms keyedRow_unique

end E19LowcliquePackReflection
