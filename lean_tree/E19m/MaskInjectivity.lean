import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange

namespace E19PermMaskBridge

def maskToFinset13 (m : Nat) : Finset (Fin 13) :=
  Finset.univ.filter (fun x => m.testBit x.val)

theorem mem_maskToFinset13 (m : Nat) (x : Fin 13) :
    x ∈ maskToFinset13 m ↔ m.testBit x.val = true := by
  simp [maskToFinset13]

def foldOr (xs : List α) (f : α → Nat) : Nat :=
  xs.foldl (fun acc x => Nat.lor acc (f x)) 0

theorem testBit_foldl_or (xs : List α) (f : α → Nat) (init lane : Nat) :
    (xs.foldl (fun acc x => Nat.lor acc (f x)) init).testBit lane =
      (init.testBit lane || xs.any (fun x => (f x).testBit lane)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, ih]
      change ((init ||| f x).testBit lane || xs.any fun y => (f y).testBit lane) =
        (init.testBit lane || (x :: xs).any fun y => (f y).testBit lane)
      rw [Nat.testBit_lor]
      simp [List.any_cons, Bool.or_assoc]

theorem testBit_foldOr (xs : List α) (f : α → Nat) (lane : Nat) :
    (foldOr xs f).testBit lane = xs.any (fun x => (f x).testBit lane) := by
  unfold foldOr
  rw [testBit_foldl_or]
  simp

def vertices13 : List (Fin 13) := List.finRange 13

def dig (perm x : Nat) : Nat := Nat.land (Nat.shiftRight perm (4*x)) 15

/-- Forward image of a 13-bit vertex mask under a nibble-packed permutation. -/
def imageMaskFold (perm mask : Nat) : Nat :=
  foldOr vertices13 (fun x =>
    if mask.testBit x.val then Nat.shiftLeft 1 (dig perm x.val) else 0)

theorem testBit_one_shiftLeft (d j : Nat) :
    (Nat.shiftLeft 1 d).testBit j = true ↔ j = d := by
  change ((1 <<< d).testBit j = true) ↔ j = d
  rw [Nat.one_shiftLeft]
  rw [Nat.testBit_two_pow]
  simp
  constructor <;> intro h <;> exact h.symm

theorem testBit_imageMaskFold (perm mask j : Nat) :
    (imageMaskFold perm mask).testBit j = true ↔
      ∃ x : Fin 13, mask.testBit x.val = true ∧ dig perm x.val = j := by
  unfold imageMaskFold
  rw [testBit_foldOr, List.any_eq_true]
  constructor
  · rintro ⟨x,hx,hb⟩
    by_cases hm : mask.testBit x.val = true
    · rw [if_pos hm] at hb
      exact ⟨x,hm,((testBit_one_shiftLeft (dig perm x.val) j).mp hb).symm⟩
    · rw [if_neg hm] at hb
      simp at hb
  · rintro ⟨x,hm,hd⟩
    refine ⟨x,List.mem_finRange x,?_⟩
    rw [if_pos hm]
    exact (testBit_one_shiftLeft (dig perm x.val) j).mpr hd.symm

/-- Semantic correctness of packed mask permutation. -/
theorem maskToFinset13_imageMaskFold (perm mask : Nat) (e : Fin 13 ≃ Fin 13)
    (he : ∀ x : Fin 13, dig perm x.val = (e x).val) :
    maskToFinset13 (imageMaskFold perm mask) =
      (maskToFinset13 mask).map e.toEmbedding := by
  ext y
  rw [mem_maskToFinset13]
  constructor
  · intro hy
    obtain ⟨x,hx,hd⟩ := (testBit_imageMaskFold perm mask y.val).mp hy
    rw [Finset.mem_map]
    refine ⟨x,?_,?_⟩
    · rw [mem_maskToFinset13]; exact hx
    · apply Fin.ext
      rw [Equiv.coe_toEmbedding]
      exact (he x).symm.trans hd
  · intro hy
    rw [Finset.mem_map] at hy
    rcases hy with ⟨x,hx,hxy⟩
    have hb : mask.testBit x.val = true := by
      rw [← mem_maskToFinset13]; exact hx
    apply (testBit_imageMaskFold perm mask y.val).mpr
    refine ⟨x,hb,?_⟩
    exact (he x).trans (congrArg Fin.val hxy)

#print axioms maskToFinset13_imageMaskFold


theorem testBit_false_of_13bit (m i : Nat) (hm : m < 8192) (hi : 13 ≤ i) :
    m.testBit i = false := by
  have hp : 2 ^ 13 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have hmi : m < 2 ^ i := lt_of_lt_of_le hm hp
  exact Nat.testBit_eq_false_of_lt hmi

/-- Restricted to 13-bit masks, finite-set decode equality implies exact numeric equality. -/
theorem maskToFinset13_inj_on_13bit {a b : Nat}
    (ha : a < 8192) (hb : b < 8192)
    (h : maskToFinset13 a = maskToFinset13 b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · have hx := Finset.ext_iff.mp h ⟨i, hi⟩
    rw [mem_maskToFinset13, mem_maskToFinset13] at hx
    exact Bool.eq_iff_iff.mpr hx
  · have hi13 : 13 ≤ i := Nat.le_of_not_gt hi
    rw [testBit_false_of_13bit a i ha hi13, testBit_false_of_13bit b i hb hi13]

/-- Strictly increasing active masks are pairwise distinct, so decoded rows are injective. -/
theorem strictMono_active_injective {n : ℕ} {m : Fin n → Nat}
    (hmono : StrictMono m) : Function.Injective m :=
  hmono.injective

end E19PermMaskBridge
