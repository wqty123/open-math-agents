import OMAReductions.R_toy_scan_bucket31_R1
import Mathlib

namespace BitplaneCount4

def laneBit (x i : Nat) : Bool := Nat.testBit x i

theorem laneBit_land (x y i : Nat) : laneBit (x &&& y) i = (laneBit x i && laneBit y i) := by
  simp [laneBit]
theorem laneBit_lor (x y i : Nat) : laneBit (x ||| y) i = (laneBit x i || laneBit y i) := by
  simp [laneBit]
theorem laneBit_xor (x y i : Nat) : laneBit (x ^^^ y) i = (laneBit x i != laneBit y i) := by
  simp [laneBit]

def bval (b : Bool) : Nat := if b then 1 else 0

structure Vec4 where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat

def val4 (v : Vec4) (lane : Nat) : Nat :=
  bval (laneBit v.b0 lane) + 2*bval (laneBit v.b1 lane) +
    4*bval (laneBit v.b2 lane) + 8*bval (laneBit v.b3 lane)

def zero4 : Vec4 := ⟨0,0,0,0⟩

def inc4 (v : Vec4) (b : Nat) : Vec4 :=
  let c0 := v.b0 &&& b
  let s0 := v.b0 ^^^ b
  let c1 := v.b1 &&& c0
  let s1 := v.b1 ^^^ c0
  let c2 := v.b2 &&& c1
  let s2 := v.b2 ^^^ c1
  let s3 := v.b3 ^^^ c2
  ⟨s0,s1,s2,s3⟩

theorem inc4_correct (v : Vec4) (b lane : Nat) :
    val4 (inc4 v b) lane = (val4 v lane + bval (laneBit b lane)) % 16 := by
  simp [inc4, val4, laneBit_land, laneBit_xor]
  cases h0 : laneBit v.b0 lane <;>
  cases h1 : laneBit v.b1 lane <;>
  cases h2 : laneBit v.b2 lane <;>
  cases h3 : laneBit v.b3 lane <;>
  cases hb : laneBit b lane <;> simp [bval]

def count4 : List Nat → Vec4
  | [] => zero4
  | b :: bs => inc4 (count4 bs) b

def countVal (bits : List Nat) (lane : Nat) : Nat :=
  (bits.map fun b => bval (laneBit b lane)).sum

theorem val4_zero4 (lane : Nat) : val4 zero4 lane = 0 := by
  simp [val4, zero4, laneBit, bval]

theorem count4_mod_correct (bits : List Nat) (lane : Nat) :
    val4 (count4 bits) lane = countVal bits lane % 16 := by
  induction bits with
  | nil =>
      simp [count4, countVal, val4_zero4]
  | cons b bs ih =>
      simp [count4, countVal, List.map_cons, List.sum_cons]
      rw [inc4_correct, ih]
      
      (cases hb : laneBit b lane <;> simp [bval, countVal]); omega

theorem countVal_le_length (bits : List Nat) (lane : Nat) :
    countVal bits lane ≤ bits.length := by
  induction bits with
  | nil => simp [countVal]
  | cons b bs ih =>
      simp [countVal, List.map_cons, List.sum_cons]
      change bval (laneBit b lane) + countVal bs lane ≤ bs.length + 1
      have hb : bval (laneBit b lane) ≤ 1 := by
        cases laneBit b lane <;> simp [bval]
      omega

theorem count4_correct_of_le (bits : List Nat) (lane : Nat)
    (h : countVal bits lane ≤ 15) :
    val4 (count4 bits) lane = countVal bits lane := by
  rw [count4_mod_correct]
  exact Nat.mod_eq_of_lt (by omega)

theorem count4_correct_of_length_le_15 (bits : List Nat) (lane : Nat)
    (h : bits.length ≤ 15) :
    val4 (count4 bits) lane = countVal bits lane := by
  apply count4_correct_of_le
  have hb := countVal_le_length bits lane
  omega


end BitplaneCount4

namespace BitplaneCompare4
open BitplaneCount4

def fullMask (width : Nat) : Nat := (1 <<< width) - 1

theorem laneBit_fullMask {width lane : Nat} (h : lane < width) :
    laneBit (fullMask width) lane = true := by
  unfold fullMask laneBit
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp [h]

def bn (full x : Nat) : Nat := full ^^^ x

theorem laneBit_bn {full x lane : Nat} (hf : laneBit full lane = true) :
    laneBit (bn full x) lane = !laneBit x lane := by
  have hf' : full.testBit lane = true := hf
  simp [bn, laneBit, hf']

def gt4 (full : Nat) (a b : Vec4) : Nat :=
  let n3 := bn full b.b3
  let n2 := bn full b.b2
  let n1 := bn full b.b1
  let n0 := bn full b.b0
  let e3 := bn full (a.b3 ^^^ b.b3)
  let e2 := bn full (a.b2 ^^^ b.b2)
  let e1 := bn full (a.b1 ^^^ b.b1)
  let g3 := a.b3 &&& n3
  let g2 := a.b2 &&& n2
  let g1 := a.b1 &&& n1
  let g0 := a.b0 &&& n0
  g3 ||| (e3 &&& (g2 ||| (e2 &&& (g1 ||| (e1 &&& g0)))))

theorem gt4_correct {width lane : Nat} (hl : lane < width) (a b : Vec4) :
    laneBit (gt4 (fullMask width) a b) lane = decide (val4 a lane > val4 b lane) := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  simp [gt4, bn, val4, laneBit_land, laneBit_lor, laneBit_xor, hf]
  cases a0 : laneBit a.b0 lane <;>
  cases a1 : laneBit a.b1 lane <;>
  cases a2 : laneBit a.b2 lane <;>
  cases a3 : laneBit a.b3 lane <;>
  cases b0 : laneBit b.b0 lane <;>
  cases b1 : laneBit b.b1 lane <;>
  cases b2 : laneBit b.b2 lane <;>
  cases b3 : laneBit b.b3 lane <;> simp [bval]

def eq4 (full : Nat) (a b : Vec4) : Nat :=
  bn full (gt4 full a b ||| gt4 full b a)

theorem eq4_correct {width lane : Nat} (hl : lane < width) (a b : Vec4) :
    laneBit (eq4 (fullMask width) a b) lane = decide (val4 a lane = val4 b lane) := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  simp [eq4, laneBit_bn, hf, laneBit_lor, gt4_correct hl]
  by_cases h : val4 a lane = val4 b lane
  · simp [h]
  · have hor : val4 a lane > val4 b lane ∨ val4 b lane > val4 a lane := by omega
    cases hor with
    | inl hg => simp [h, hg]
    | inr hg => simp [h, hg]

end BitplaneCompare4

namespace BitplaneScanLogic
open BitplaneCount4 BitplaneCompare4

def foldOr : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| foldOr xs

theorem laneBit_zero (lane : Nat) : laneBit 0 lane = false := by
  simp [laneBit]

theorem laneBit_foldOr (xs : List Nat) (lane : Nat) :
    laneBit (foldOr xs) lane = xs.any (fun x => laneBit x lane) := by
  induction xs with
  | nil => simp [foldOr, laneBit_zero]
  | cons x xs ih => simp [foldOr, laneBit_lor, ih]

theorem laneBit_false_of_eq_zero (x lane : Nat) (h : x = 0) :
    laneBit x lane = false := by
  rw [h]
  exact laneBit_zero lane

end BitplaneScanLogic

namespace SizeInterMaximality

variable {V : Type} [DecidableEq V]
open scoped Classical in

def Intersects (a b : Finset V) : Prop := (a ∩ b).Nonempty

instance decIntersects (a b : Finset V) : Decidable (Intersects a b) := by
  unfold Intersects
  infer_instance

theorem intersects_comm (a b : Finset V) : Intersects a b ↔ Intersects b a := by
  unfold Intersects
  rw [Finset.inter_comm]

def interCount (F : Finset (Finset V)) (L : Finset V) : Nat :=
  ∑ m ∈ F, (if m ≠ L ∧ Intersects m L then 1 else 0)

theorem interCount_insert_self (F : Finset (Finset V)) (x : Finset V) (hx : x ∉ F) :
    interCount (insert x F) x = interCount F x := by
  unfold interCount
  rw [Finset.sum_insert hx]
  have hxterm : (if x ≠ x ∧ Intersects x x then 1 else 0) = 0 := by simp
  rw [hxterm, zero_add]

theorem interCount_insert_other (F : Finset (Finset V)) (x m : Finset V)
    (hx : x ∉ F) (hm : m ∈ F) :
    interCount (insert x F) m =
      interCount F m + (if Intersects m x then 1 else 0) := by
  have hxm : x ≠ m := by
    intro h
    subst h
    exact hx hm
  unfold interCount
  rw [Finset.sum_insert hx]
  have hterm : (if x ≠ m ∧ Intersects x m then 1 else 0) =
      (if Intersects m x then 1 else 0) := by
    by_cases hix : Intersects m x
    · have hxi : Intersects x m := (intersects_comm m x).mp hix
      simp [hxm, hix, hxi]
    · have hxi : ¬ Intersects x m := by
        intro h
        exact hix ((intersects_comm x m).mp h)
      simp [hix, hxi]
  rw [hterm]
  omega

def SizeDominates (F : Finset (Finset V)) (x : Finset V) : Prop :=
  ∀ m ∈ F, m.card ≤ x.card

def TiedPass (F : Finset (Finset V)) (x : Finset V) : Prop :=
  ∀ m ∈ F, m.card = x.card →
    interCount F x ≥ interCount F m + (if Intersects m x then 1 else 0)

def MaximalSI (H : Finset (Finset V)) (x : Finset V) : Prop :=
  x ∈ H ∧
    (∀ m ∈ H, m.card ≤ x.card) ∧
    (∀ m ∈ H, m.card = x.card → interCount H m ≤ interCount H x)



theorem pass_iff_maximalSI_insert (F : Finset (Finset V)) (x : Finset V) (hx : x ∉ F) :
    SizeDominates F x ∧ TiedPass F x ↔ MaximalSI (insert x F) x := by
  constructor
  · rintro ⟨hsz, htie⟩
    constructor
    · exact Finset.mem_insert_self x F
    constructor
    · intro m hm
      rw [Finset.mem_insert] at hm
      cases hm with
      | inl hmx =>
          rw [hmx]
      | inr hmF => exact hsz m hmF
    · intro m hm hcard
      rw [Finset.mem_insert] at hm
      cases hm with
      | inl hmx =>
          rw [hmx]
      | inr hmF =>
          have hxself := interCount_insert_self F x hx
          have hother := interCount_insert_other F x m hx hmF
          have ht := htie m hmF hcard
          rw [hxself, hother]
          exact ht
  · intro hmax
    rcases hmax with ⟨hxH, hszH, htieH⟩
    constructor
    · intro m hmF
      exact hszH m (Finset.mem_insert_of_mem hmF)
    · intro m hmF hcard
      have hxself := interCount_insert_self F x hx
      have hother := interCount_insert_other F x m hx hmF
      have ht := htieH m (Finset.mem_insert_of_mem hmF) hcard
      rw [hxself, hother] at ht
      exact ht

end SizeInterMaximality

namespace SizeInterPassAlgebra

end SizeInterPassAlgebra

namespace SizeInterListModel

variable {V : Type} [DecidableEq V]
open SizeInterMaximality

end SizeInterListModel

namespace BitplaneLaneGeometry

open BitplaneScanLogic BitplaneCount4 SizeInterMaximality

def laneLine (lv : List Nat) (lane : Nat) : Finset (Fin 13) :=
  Finset.univ.filter (fun v => laneBit (lv.getD v.val 0) lane = true)

theorem mem_laneLine (lv : List Nat) (lane : Nat) (v : Fin 13) :
    v ∈ laneLine lv lane ↔ laneBit (lv.getD v.val 0) lane = true := by
  simp [laneLine]


end BitplaneLaneGeometry

namespace E19Atomic

def clear (m : Nat) : Nat := m &&& (m-1)

def pos (w i : Nat) : Nat := (w >>> (5*i)) % 32

end E19Atomic

namespace E19AtomicMask

open E19Atomic

end E19AtomicMask

namespace E19Sat

def costof (s : Nat) : Nat := if s = 3 then 2 else if s = 4 then 5 else 9

def popc (b : Nat) : Nat :=
  (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) + ((b >>> 4) &&& 1) +
  ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1) + ((b >>> 7) &&& 1) + ((b >>> 8) &&& 1) +
  ((b >>> 9) &&& 1) + ((b >>> 10) &&& 1) + ((b >>> 11) &&& 1) + ((b >>> 12) &&& 1)

end E19Sat

namespace E19E2E

end E19E2E

namespace E19TerminalScan

open E19Sat

end E19TerminalScan

namespace E19Sat

open E19Atomic E19AtomicMask

def costL (bs : List Nat) : Nat := (bs.map (fun b => costof (popc b))).sum

def wfBlocks (bs : List Nat) : Bool := bs.all (· < 8192) && decide bs.Nodup

end E19Sat

namespace E19SatTarget

open E19Sat

end E19SatTarget

namespace E19FastSatTarget

open E19AtomicMask E19Sat

def bits (x pos len : Nat) : Nat := (x >>> pos) &&& ((1 <<< len) - 1)
end E19FastSatTarget

open Finset

namespace E19AtomicMask

open Finset E19Atomic

def encode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode (n mask : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val)

def count (mask : ℕ) : ℕ := mask.bitIndices.length

theorem testBit_encode_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

theorem testBit_encode {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j,hj,e⟩ => (Fin.ext e : j = i) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem encode_lt {n : ℕ} (A : Finset (Fin n)) : encode A < 2^n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i
  simp [decode,testBit_encode]

theorem encode_decode {n mask : ℕ} (lt : mask < 2^n) : encode (decode n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_encode_nat]
  by_cases hj : j < n
  · constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hb
      exact ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ j)))
    rw [h]
    simp only [Bool.false_eq_true,iff_false,not_exists]
    rintro i ⟨hi,he⟩
    have := i.isLt
    omega

theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,testBit_encode_nat,testBit_encode_nat,testBit_encode_nat]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨⟨i,(mem_inter.mp hi).1,e⟩,⟨i,(mem_inter.mp hi).2,e⟩⟩
  · rintro ⟨⟨i,hi,e⟩,⟨k,hk,f⟩⟩
    have eq : i = k := Fin.ext (e.trans f.symm)
    exact ⟨i,mem_inter.mpr ⟨hi,eq ▸ hk⟩,e⟩

theorem count_encode {n : ℕ} (A : Finset (Fin n)) : count (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset,Nat.mem_bitIndices,testBit_encode_nat,mem_image]
  have h := congrArg Finset.card eq
  simpa only [count,List.card_toFinset,List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h


theorem count_clear (m : ℕ) : count (clear m) = count m - 1 := by
  induction m using Nat.binaryRec with
  | zero => simp [count,clear]
  | bit b m ih =>
    cases b
    · by_cases h : m = 0
      · subst m; simp [count,clear]
      have pred : Nat.bit false m - 1 = Nat.bit true (m-1) := by
        change 2*m-1 = 2*(m-1)+1
        omega
      have eq : clear (Nat.bit false m) = Nat.bit false (clear m) := by
        simp only [clear,pred,Nat.land_bit,Bool.false_and]
      simpa only [eq,count,Nat.bitIndices_bit_false,List.length_map] using ih
    · have pred : Nat.bit true m - 1 = Nat.bit false m := by
        change 2*m+1-1 = 2*m
        omega
      have eq : clear (Nat.bit true m) = Nat.bit false m := by
        simp only [clear,pred,Nat.land_bit,Bool.true_and,Nat.and_self]
      rw [eq]
      simp only [count,Nat.bitIndices_bit_true,Nat.bitIndices_bit_false,List.length_cons,
        List.length_map,Nat.add_sub_cancel]

theorem count_zero_iff (m : ℕ) : count m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have empty : m.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices m
    simpa only [empty,List.map_nil,List.sum_nil] using s.symm
  · rintro rfl
    simp [count]

theorem clear_zero_test (m : ℕ) : (clear m == 0) = decide (count m ≤ 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← count_zero_iff,count_clear]
  omega



end E19AtomicMask

open Finset E19Atomic

namespace E19AtomicMask

open Finset

end E19AtomicMask

open Finset E19Atomic

namespace E19AtomicMask

end E19AtomicMask

open Finset E19Atomic E19AtomicMask

namespace E19Sat

theorem shift_and_one (b i : ℕ) : ((b >>> i) &&& 1) = if b.testBit i then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with h | h <;> simp [h]

theorem popc_eq_sum (b : ℕ) : popc b = ∑ i ∈ Finset.range 13, if b.testBit i then 1 else 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← shift_and_one, popc,
    Nat.shiftRight_zero, zero_add]

theorem card_decode (b : ℕ) : (decode 13 b).card = popc b := by
  have h : (decode 13 b).map Fin.valEmbedding = (Finset.range 13).filter (fun i => b.testBit i) := by
    ext i
    simp only [decode, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, hj⟩
    · rintro ⟨hi, hb⟩; exact ⟨⟨i, hi⟩, hb, rfl⟩
  rw [← card_map, h, popc_eq_sum, Finset.card_eq_sum_ones, Finset.sum_filter]

def costF (W : Finset (Finset (Fin 13))) : ℕ := ∑ U ∈ W, costof U.card

abbrev img (e : Fin 13 ≃ Fin 13) (W : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  W.image (Finset.map e.toEmbedding)

theorem dec_inj {bs : List ℕ} (hb : ∀ u ∈ bs, u < 8192) :
    Set.InjOn (decode 13) (bs.toFinset : Set ℕ) := by
  intro x hx y hy h
  have hx' : x < 2 ^ 13 := hb x (List.mem_toFinset.mp hx)
  have hy' : y < 2 ^ 13 := hb y (List.mem_toFinset.mp hy)
  rw [← encode_decode hx', ← encode_decode hy', h]

theorem costL_eq {bs : List ℕ} (hw : wfBlocks bs = true) :
    costL bs = costF (bs.toFinset.image (decode 13)) := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hb, hnd⟩ := hw
  unfold costF costL
  rw [sum_image (dec_inj hb)]
  simp only [card_decode]
  rw [List.sum_toFinset _ hnd]

end E19Sat

namespace BitplaneMaskBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4
open E19Atomic E19AtomicMask E19Sat

end BitplaneMaskBridge

namespace BitplaneScanSemanticBridge

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic BitplaneLaneGeometry
open SizeInterMaximality

end BitplaneScanSemanticBridge

namespace PermutationAction

variable {V : Type} [DecidableEq V]
open SizeInterMaximality

def permLine (π : Equiv.Perm V) (L : Finset V) : Finset V :=
  L.image π

def permFamily (π : Equiv.Perm V) (F : Finset (Finset V)) : Finset (Finset V) :=
  F.image (permLine π)

theorem permLine_injective (π : Equiv.Perm V) : Function.Injective (permLine π) := by
  intro a b h
  unfold permLine at h
  exact (Finset.image_injective π.injective).eq_iff.mp h

theorem mem_permFamily (π : Equiv.Perm V) (F : Finset (Finset V)) (M : Finset V) :
    M ∈ permFamily π F ↔ ∃ m ∈ F, permLine π m = M := by
  simp [permFamily]

theorem permLine_card (π : Equiv.Perm V) (L : Finset V) :
    (permLine π L).card = L.card := by
  unfold permLine
  exact Finset.card_image_of_injective L π.injective

theorem permLine_inter (π : Equiv.Perm V) (a b : Finset V) :
    permLine π a ∩ permLine π b = permLine π (a ∩ b) := by
  unfold permLine
  rw [Finset.image_inter a b π.injective]

theorem permLine_comp (π σ : Equiv.Perm V) (L : Finset V) :
    permLine (π * σ) L = permLine π (permLine σ L) := by
  ext v
  simp [permLine]

theorem permFamily_comp (π σ : Equiv.Perm V) (F : Finset (Finset V)) :
    permFamily (π * σ) F = permFamily π (permFamily σ F) := by
  ext L
  simp [permFamily, permLine_comp]


theorem permLine_one (L : Finset V) : permLine 1 L = L := by
  ext v
  simp [permLine]


theorem permFamily_one (F : Finset (Finset V)) : permFamily 1 F = F := by
  unfold permFamily
  calc
    Finset.image (permLine 1) F = Finset.image id F := by
      apply Finset.image_congr
      intro x hx
      exact permLine_one x
    _ = F := Finset.image_id

theorem permFamily_symm_right (π : Equiv.Perm V) (F : Finset (Finset V)) :
    permFamily π.symm (permFamily π F) = F := by
  rw [← permFamily_comp]
  change permFamily (π⁻¹ * π) F = F
  rw [inv_mul_cancel]
  rw [permFamily_one]


end PermutationAction

namespace BiglineFamilyBasic

variable {V : Type} [DecidableEq V]
open PermutationAction

def lineCost (L : Finset V) : Nat :=
  L.card * (L.card - 1) / 2 - 1

def familyCost (F : Finset (Finset V)) : Nat :=
  F.sum lineCost


def LinearFamily (F : Finset (Finset V)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1


def SizeRange (F : Finset (Finset V)) : Prop :=
  ∀ L ∈ F, 3 ≤ L.card ∧ L.card ≤ 5

theorem lineCost_permLine (π : Equiv.Perm V) (L : Finset V) :
    lineCost (permLine π L) = lineCost L := by
  unfold lineCost
  rw [permLine_card]

theorem familyCost_permFamily (π : Equiv.Perm V) (F : Finset (Finset V)) :
    familyCost (permFamily π F) = familyCost F := by
  unfold familyCost permFamily
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x hx
    exact lineCost_permLine π x
  · intro x hx y hy hxy
    exact permLine_injective π hxy

theorem familyCost_erase_le (F : Finset (Finset V)) (x : Finset V) :
    familyCost (F.erase x) ≤ familyCost F := by
  unfold familyCost
  exact Finset.sum_le_sum_of_subset (Finset.erase_subset x F)

theorem permLine_inter_card (π : Equiv.Perm V) (a b : Finset V) :
    (permLine π a ∩ permLine π b).card = (a ∩ b).card := by
  rw [permLine_inter]
  exact permLine_card π (a ∩ b)

theorem linearFamily_permFamily_of_linear (π : Equiv.Perm V) (F : Finset (Finset V))
    (h : LinearFamily F) : LinearFamily (permFamily π F) := by
  intro A hA B hB hne
  rw [mem_permFamily] at hA hB
  rcases hA with ⟨a, ha, rfl⟩
  rcases hB with ⟨b, hb, rfl⟩
  rw [permLine_inter_card]
  apply h a ha b hb
  intro hab
  apply hne
  rw [hab]

theorem linearFamily_permFamily_iff (π : Equiv.Perm V) (F : Finset (Finset V)) :
    LinearFamily (permFamily π F) ↔ LinearFamily F := by
  constructor
  · intro h
    have hback := linearFamily_permFamily_of_linear π.symm (permFamily π F) h
    rwa [permFamily_symm_right] at hback
  · intro h
    exact linearFamily_permFamily_of_linear π F h

theorem sizeRange_permFamily_of_range (π : Equiv.Perm V) (F : Finset (Finset V))
    (h : SizeRange F) : SizeRange (permFamily π F) := by
  intro A hA
  rw [mem_permFamily] at hA
  rcases hA with ⟨a, ha, rfl⟩
  rw [permLine_card]
  exact h a ha

theorem sizeRange_permFamily_iff (π : Equiv.Perm V) (F : Finset (Finset V)) :
    SizeRange (permFamily π F) ↔ SizeRange F := by
  constructor
  · intro h
    have hback := sizeRange_permFamily_of_range π.symm (permFamily π F) h
    rwa [permFamily_symm_right] at hback
  · intro h
    exact sizeRange_permFamily_of_range π F h





def ValidBigline (F : Finset (Finset V)) : Prop :=
  SizeRange F ∧ LinearFamily F ∧ familyCost F ≤ 23

theorem linearFamily_erase (F : Finset (Finset V)) (x : Finset V) :
    LinearFamily F → LinearFamily (F.erase x) := by
  intro h a ha b hb hne
  exact h a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne

theorem sizeRange_erase (F : Finset (Finset V)) (x : Finset V) :
    SizeRange F → SizeRange (F.erase x) := by
  intro h L hL
  exact h L (Finset.mem_of_mem_erase hL)

theorem validBigline_erase (H : Finset (Finset V)) (x : Finset V) :
    ValidBigline H → ValidBigline (H.erase x) := by
  intro hv
  rcases hv with ⟨hsz, hlin, hcost⟩
  exact ⟨sizeRange_erase H x hsz, linearFamily_erase H x hlin,
    (familyCost_erase_le H x).trans hcost⟩

theorem validBigline_permFamily_iff (π : Equiv.Perm V) (F : Finset (Finset V)) :
    ValidBigline (permFamily π F) ↔ ValidBigline F := by
  unfold ValidBigline
  rw [sizeRange_permFamily_iff, linearFamily_permFamily_iff, familyCost_permFamily]

theorem familyCost_insert (F : Finset (Finset V)) (x : Finset V) (hx : x ∉ F) :
    familyCost (insert x F) = lineCost x + familyCost F := by
  unfold familyCost
  exact Finset.sum_insert hx

end BiglineFamilyBasic

namespace SizeInterScanSemantics

variable {V : Type} [DecidableEq V]
open BiglineFamilyBasic SizeInterMaximality

structure ScanInsertionOK (Fset : Finset (Finset V)) (x : Finset V) : Prop where
  notMem : x ∉ Fset
  sizeOk : 3 ≤ x.card ∧ x.card ≤ 5
  pairLegal : ∀ m ∈ Fset, (x ∩ m).card ≤ 1
  costOk : lineCost x + familyCost Fset ≤ 23
  sizeMax : SizeDominates Fset x
  tiedPass : TiedPass Fset x




theorem scanInsertionOK_of_valid_and_maximal
    {Fset : Finset (Finset V)} {x : Finset V}
    (hparent : ValidBigline Fset) (hxnot : x ∉ Fset)
    (hvalid : ValidBigline (insert x Fset))
    (hmax : MaximalSI (insert x Fset) x) :
    ScanInsertionOK Fset x := by
  rcases hvalid with ⟨hsz, hlin, hcostins⟩
  have hxsize : 3 ≤ x.card ∧ x.card ≤ 5 :=
    hsz x (Finset.mem_insert_self x Fset)
  have hpair : ∀ m ∈ Fset, (x ∩ m).card ≤ 1 := by
    intro m hm
    have hne : x ≠ m := by
      intro h
      subst h
      exact hxnot hm
    exact hlin x (Finset.mem_insert_self x Fset) m (Finset.mem_insert_of_mem hm) hne
  have hcost : lineCost x + familyCost Fset ≤ 23 := by
    rwa [familyCost_insert Fset x hxnot] at hcostins
  have hpass : SizeDominates Fset x ∧ TiedPass Fset x :=
    (pass_iff_maximalSI_insert Fset x hxnot).mpr hmax
  exact ⟨hxnot, hxsize, hpair, hcost, hpass.1, hpass.2⟩

end SizeInterScanSemantics

namespace BitplaneScanInsertionBridge

open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 BitplaneLaneGeometry
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic

end BitplaneScanInsertionBridge

namespace BitplaneMaskLaneInput

open BitplaneLaneGeometry
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

structure LaneInput where
  lane : Nat
  lineVertexPlanes : List (List Nat)
  masks : List Nat
  maskConsistent : List.Forall₂ (fun lv mask => ∀ v : Fin 13,
    laneBit (lv.getD v.val 0) lane = mask.testBit v.val) lineVertexPlanes masks
  masksBounded : ∀ m ∈ masks, m < 8192
  masksNodup : masks.Nodup

namespace LaneInput

def Fset (I : LaneInput) : Finset (Finset (Fin 13)) :=
  I.masks.toFinset.image (decode 13)

end LaneInput
end BitplaneMaskLaneInput

namespace BitplaneUniformScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

end BitplaneUniformScanBridge

namespace BitplaneCardinality

open BitplaneCount4 BitplaneCompare4 BitplaneLaneGeometry

theorem countP_eq_sum_bval {α} (p : α → Bool) : ∀ xs : List α,
    List.countP p xs = (xs.map fun x => bval (p x)).sum
  | [] => rfl
  | x :: xs => by
      simp [List.countP_cons, countP_eq_sum_bval p xs]
      cases p x <;> simp [bval]
      omega


def vertexPlanesFin (lv : List Nat) : List Nat :=
  (List.finRange 13).map fun v => lv.getD v.val 0

theorem countVal_vertexPlanesFin_eq_countP (lv : List Nat) (lane : Nat) :
    countVal (vertexPlanesFin lv) lane =
      List.countP (fun v => laneBit (lv.getD v.val 0) lane) (List.finRange 13) := by
  rw [countP_eq_sum_bval]
  rfl




theorem countVal_vertexPlanesFin_eq_card_laneLine (lv : List Nat) (lane : Nat) :
    countVal (vertexPlanesFin lv) lane = (laneLine lv lane).card := by
  rw [countVal_vertexPlanesFin_eq_countP]
  unfold laneLine
  have hu : (Finset.univ : Finset (Fin 13)) = (List.finRange 13).toFinset := by simp
  rw [hu]
  have hconv :
      List.countP (fun v => laneBit (lv.getD v.val 0) lane) (List.finRange 13) =
        List.countP (fun v => decide (laneBit (lv.getD v.val 0) lane = true)) (List.finRange 13) := by
    apply List.countP_congr
    intro v hv
    cases hb : laneBit (lv.getD v.val 0) lane <;> simp [hb]
  rw [hconv]
  exact (List.Nodup.card_eq_countP
    (P := fun v : Fin 13 => laneBit (lv.getD v.val 0) lane = true)
    (List.nodup_finRange 13)).symm


def cardVecOfPlanes (lv : List Nat) : Vec4 := count4 (vertexPlanesFin lv)

theorem cardVecOfPlanes_correct (lv : List Nat) (lane : Nat) :
    val4 (cardVecOfPlanes lv) lane = (laneLine lv lane).card := by
  unfold cardVecOfPlanes
  have hlen : (vertexPlanesFin lv).length ≤ 15 := by simp [vertexPlanesFin]
  rw [count4_correct_of_length_le_15 _ lane hlen]
  exact countVal_vertexPlanesFin_eq_card_laneLine lv lane


def constVec4 (width n : Nat) : Vec4 :=
  ⟨if n % 2 = 1 then fullMask width else 0,
   if (n / 2) % 2 = 1 then fullMask width else 0,
   if (n / 4) % 2 = 1 then fullMask width else 0,
   if (n / 8) % 2 = 1 then fullMask width else 0⟩

theorem val4_constVec4 {width lane n : Nat} (hl : lane < width) (hn : n < 16) :
    val4 (constVec4 width n) lane = n := by
  have hf : (fullMask width).testBit lane = true := laneBit_fullMask hl
  interval_cases n <;> norm_num [constVec4, val4, hf, laneBit, bval]


end BitplaneCardinality

namespace BitplaneTiedScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic BitplaneCardinality
open E19Atomic E19AtomicMask E19Sat

end BitplaneTiedScanBridge

namespace BitplaneLegalityBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 SizeInterMaximality

end BitplaneLegalityBridge

namespace BitplaneTakeScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

end BitplaneTakeScanBridge

namespace BitplaneBatchInput

open BitplaneMaskLaneInput BitplaneLaneGeometry
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

namespace BatchInput

end BatchInput
end BitplaneBatchInput

namespace BitplanePlaneInput

open BitplaneLaneGeometry BitplaneMaskLaneInput
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open E19Atomic E19AtomicMask

def foldAnd (full : Nat) : List Nat → Nat
  | [] => full
  | x :: xs => x &&& foldAnd full xs

theorem laneBit_foldAnd (full : Nat) {lane : Nat}
    (hf : laneBit full lane = true) : ∀ xs : List Nat,
    laneBit (foldAnd full xs) lane = xs.all (fun x => laneBit x lane)
  | [] => by simp [foldAnd, hf]
  | x :: xs => by
      simp [foldAnd, laneBit_land, laneBit_foldAnd full hf xs]


def eqPlane (full x y : Nat) : Nat := bn full (x ^^^ y)

theorem laneBit_eqPlane {full x y lane : Nat}
    (hf : laneBit full lane = true) :
    laneBit (eqPlane full x y) lane = (laneBit x lane == laneBit y lane) := by
  rw [eqPlane, laneBit_bn hf, laneBit_xor]
  cases hx : laneBit x lane <;> cases hy : laneBit y lane <;> rfl


def lineEqPlane (full : Nat) (lv1 lv2 : List Nat) : Nat :=
  foldAnd full ((List.range 13).map fun v =>
    eqPlane full (lv1.getD v 0) (lv2.getD v 0))

theorem lineEqPlane_correct {width lane : Nat} (hl : lane < width)
    (lv1 lv2 : List Nat) :
    laneBit (lineEqPlane (fullMask width) lv1 lv2) lane = true ↔
      laneLine lv1 lane = laneLine lv2 lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  rw [lineEqPlane, laneBit_foldAnd _ hf, List.all_map, List.all_eq_true]
  constructor
  · intro h
    apply Finset.ext
    intro v
    have hv := h v.val (List.mem_range.mpr v.isLt)
    change laneBit (eqPlane (fullMask width) (lv1.getD v.val 0) (lv2.getD v.val 0)) lane = true at hv
    rw [laneBit_eqPlane hf] at hv
    have hbeq : laneBit (lv1.getD v.val 0) lane = laneBit (lv2.getD v.val 0) lane :=
      beq_iff_eq.mp hv
    rw [mem_laneLine, mem_laneLine, hbeq]
  · intro hline x hx
    have hv13 : x < 13 := List.mem_range.mp hx
    let v : Fin 13 := ⟨x, hv13⟩
    have hm := Finset.ext_iff.mp hline v
    rw [mem_laneLine, mem_laneLine] at hm
    have hb : laneBit (lv1.getD x 0) lane = laneBit (lv2.getD x 0) lane :=
      Bool.eq_iff_iff.mpr hm
    change laneBit (eqPlane (fullMask width) (lv1.getD x 0) (lv2.getD x 0)) lane = true
    rw [laneBit_eqPlane hf]
    exact beq_iff_eq.mpr hb


def masksAtPlanes (rows : List (List Nat)) (lane : Nat) : List Nat :=
  rows.map fun lv => encode (laneLine lv lane)

end BitplanePlaneInput

namespace BitplaneWindowEquality

open BitplaneCount4 BitplaneCompare4 BitplaneLaneGeometry BitplanePlaneInput

end BitplaneWindowEquality

namespace BitplaneFamilySetEquality

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic BitplaneLaneGeometry
open BitplanePlaneInput

def indexPairsL (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range' (i+1) (n-i-1)).map fun j => (i,j)



def exactlyOnePlane (full : Nat) (sels : List Nat) : Nat :=
  (foldOr sels) &&& bn full (foldOr ((indexPairsL sels.length).map fun ij =>
    (sels.getD ij.1 0) &&& (sels.getD ij.2 0)))




def familySetEqPlane (full : Nat) (rows1 rows2 : List (List Nat)) : Nat :=
  let rowOK := foldAnd full (rows1.map fun r1 =>
    exactlyOnePlane full (rows2.map fun r2 => lineEqPlane full r1 r2))
  let colOK := foldAnd full (rows2.map fun r2 =>
    exactlyOnePlane full (rows1.map fun r1 => lineEqPlane full r1 r2))
  rowOK &&& colOK

theorem exists_selector_of_laneBit_exactlyOnePlane
    {width lane : Nat} (hl : lane < width) {sels : List Nat}
    (h : laneBit (exactlyOnePlane (fullMask width) sels) lane = true) :
    ∃ x ∈ sels, laneBit x lane = true := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold exactlyOnePlane at h
  rw [laneBit_land] at h
  rw [Bool.and_eq_true] at h
  have hor : laneBit (foldOr sels) lane = true := h.1
  rw [laneBit_foldOr] at hor
  exact List.any_eq_true.mp hor

theorem row_match_of_laneBit_familySetEqPlane
    {width lane : Nat} (hl : lane < width)
    {rows1 rows2 : List (List Nat)} {r1 : List Nat}
    (hr1 : r1 ∈ rows1)
    (h : laneBit (familySetEqPlane (fullMask width) rows1 rows2) lane = true) :
    ∃ r2 ∈ rows2, laneLine r1 lane = laneLine r2 lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold familySetEqPlane at h
  rw [laneBit_land] at h
  rw [Bool.and_eq_true] at h
  have hboth := h
  have hrow : laneBit (foldAnd (fullMask width)
      (rows1.map fun a =>
        exactlyOnePlane (fullMask width)
          (rows2.map fun r2 => lineEqPlane (fullMask width) a r2))) lane = true := hboth.1
  rw [laneBit_foldAnd _ hf] at hrow
  have hm1 : exactlyOnePlane (fullMask width)
      (rows2.map fun r2 => lineEqPlane (fullMask width) r1 r2) ∈
      (rows1.map fun a =>
        exactlyOnePlane (fullMask width)
          (rows2.map fun r2 => lineEqPlane (fullMask width) a r2)) :=
    List.mem_map.mpr ⟨r1, hr1, rfl⟩
  have hsel : laneBit (exactlyOnePlane (fullMask width)
      (rows2.map fun r2 => lineEqPlane (fullMask width) r1 r2)) lane = true :=
    (List.all_eq_true.mp hrow) _ hm1
  rcases exists_selector_of_laneBit_exactlyOnePlane hl hsel with ⟨x,hxmem,hxtrue⟩
  rcases List.mem_map.mp hxmem with ⟨r2,hr2,rfl⟩
  exact ⟨r2,hr2,(lineEqPlane_correct hl r1 r2).mp hxtrue⟩

theorem col_match_of_laneBit_familySetEqPlane
    {width lane : Nat} (hl : lane < width)
    {rows1 rows2 : List (List Nat)} {r2 : List Nat}
    (hr2 : r2 ∈ rows2)
    (h : laneBit (familySetEqPlane (fullMask width) rows1 rows2) lane = true) :
    ∃ r1 ∈ rows1, laneLine r1 lane = laneLine r2 lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold familySetEqPlane at h
  rw [laneBit_land] at h
  rw [Bool.and_eq_true] at h
  have hcol : laneBit (foldAnd (fullMask width)
      (rows2.map fun b =>
        exactlyOnePlane (fullMask width)
          (rows1.map fun a => lineEqPlane (fullMask width) a b))) lane = true := h.2
  rw [laneBit_foldAnd _ hf] at hcol
  have hm2 : exactlyOnePlane (fullMask width)
      (rows1.map fun r1 => lineEqPlane (fullMask width) r1 r2) ∈
      (rows2.map fun b =>
        exactlyOnePlane (fullMask width)
          (rows1.map fun r1 => lineEqPlane (fullMask width) r1 b)) :=
    List.mem_map.mpr ⟨r2, hr2, rfl⟩
  have hsel : laneBit (exactlyOnePlane (fullMask width)
      (rows1.map fun r1 => lineEqPlane (fullMask width) r1 r2)) lane = true :=
    (List.all_eq_true.mp hcol) _ hm2
  rcases exists_selector_of_laneBit_exactlyOnePlane hl hsel with ⟨x,hxmem,hxtrue⟩
  rcases List.mem_map.mp hxmem with ⟨r1,hr1,rfl⟩
  exact ⟨r1,hr1,(lineEqPlane_correct hl r1 r2).mp hxtrue⟩


theorem laneLines_toFinset_eq_of_laneBit_familySetEqPlane
    {width lane : Nat} (hl : lane < width)
    {rows1 rows2 : List (List Nat)}
    (h : laneBit (familySetEqPlane (fullMask width) rows1 rows2) lane = true) :
    (rows1.map fun lv => laneLine lv lane).toFinset =
      (rows2.map fun lv => laneLine lv lane).toFinset := by
  apply Finset.ext
  intro m
  constructor
  · intro hm
    rw [List.mem_toFinset] at hm ⊢
    rcases List.mem_map.mp hm with ⟨r1,hr1,rfl⟩
    rcases row_match_of_laneBit_familySetEqPlane hl hr1 h with ⟨r2,hr2,hline⟩
    apply List.mem_map.mpr
    exact ⟨r2,hr2,hline.symm⟩
  · intro hm
    rw [List.mem_toFinset] at hm ⊢
    rcases List.mem_map.mp hm with ⟨r2,hr2,rfl⟩
    rcases col_match_of_laneBit_familySetEqPlane hl hr2 h with ⟨r1,hr1,hline⟩
    apply List.mem_map.mpr
    exact ⟨r1,hr1,hline⟩


end BitplaneFamilySetEquality

namespace BitplaneCardinalityValidation

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality BitplaneScanLogic BitplaneLaneGeometry

end BitplaneCardinalityValidation

namespace BitplaneMixedCostValidation

open BitplaneMaskLaneInput BitplaneLaneGeometry
open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic
open BiglineFamilyBasic SizeInterMaximality

end BitplaneMixedCostValidation

namespace BitplaneFamilyValidity

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality
open BitplaneScanLogic BitplaneLaneGeometry BiglineFamilyBasic BitplaneMaskLaneInput

def rowIndexPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range' (i+1) (n-i-1)).map fun j => (i,j)

theorem mem_rowIndexPairs {n i j : Nat} :
    (i, j) ∈ rowIndexPairs n ↔ i < n ∧ i < j ∧ j < n := by
  unfold rowIndexPairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hb⟩
    rw [List.mem_range] at ha
    rw [List.mem_map] at hb
    rcases hb with ⟨b, hb, hab⟩
    rw [List.mem_range'] at hb
    rcases hb with ⟨t, ht, rfl⟩
    have hi : a = i := congrArg Prod.fst hab
    have hj : a + 1 + 1 * t = j := congrArg Prod.snd hab
    omega
  · rintro ⟨hin, hij, hjn⟩
    refine ⟨i, ?_, ?_⟩
    · rw [List.mem_range]; exact hin
    · rw [List.mem_map]
      refine ⟨j, ?_, rfl⟩
      rw [List.mem_range']
      refine ⟨j-i-1, ?_, ?_⟩
      · omega
      · omega


end BitplaneFamilyValidity

namespace BitplaneLaneVaryingPerm

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic BitplaneLaneGeometry
open BitplanePlaneInput BitplaneFamilySetEquality

def digitEqPlane (full : Nat) (bits : List Nat) (x : Nat) : Nat :=
  foldAnd full ((List.range 4).map fun b =>
    let p := bits.getD b 0
    if x.testBit b then p else bn full p)


def digitVal4 (bits : List Nat) (lane : Nat) : Nat :=
  (laneBit (bits.getD 0 0) lane).toNat +
  2 * (laneBit (bits.getD 1 0) lane).toNat +
  4 * (laneBit (bits.getD 2 0) lane).toNat +
  8 * (laneBit (bits.getD 3 0) lane).toNat


def muxVertexPlane (full : Nat) (lv : List Nat) (pdigs : List (List Nat)) (z : Nat) : Nat :=
  foldOr ((List.range 13).map fun v =>
    digitEqPlane full (pdigs.getD z []) v &&& (lv.getD v 0))


def muxRowPlanes (full : Nat) (lv : List Nat) (pdigs : List (List Nat)) : List Nat :=
  (List.range 13).map fun z => muxVertexPlane full lv pdigs z


def muxRowsPlanes (full : Nat) (rows : List (List Nat)) (pdigs : List (List Nat)) : List (List Nat) :=
  rows.map fun lv => muxRowPlanes full lv pdigs

theorem digitVal4_lt_16 (bits : List Nat) (lane : Nat) : digitVal4 bits lane < 16 := by
  unfold digitVal4
  cases laneBit (bits.getD 0 0) lane <;>
  cases laneBit (bits.getD 1 0) lane <;>
  cases laneBit (bits.getD 2 0) lane <;>
  cases laneBit (bits.getD 3 0) lane <;> simp


theorem digitVal4_testBit0 (bits : List Nat) (lane : Nat) :
    (digitVal4 bits lane).testBit 0 = laneBit (bits.getD 0 0) lane := by
  unfold digitVal4
  cases laneBit (bits.getD 0 0) lane <;>
  cases laneBit (bits.getD 1 0) lane <;>
  cases laneBit (bits.getD 2 0) lane <;>
  cases laneBit (bits.getD 3 0) lane <;> decide

theorem digitVal4_testBit1 (bits : List Nat) (lane : Nat) :
    (digitVal4 bits lane).testBit 1 = laneBit (bits.getD 1 0) lane := by
  unfold digitVal4
  cases laneBit (bits.getD 0 0) lane <;>
  cases laneBit (bits.getD 1 0) lane <;>
  cases laneBit (bits.getD 2 0) lane <;>
  cases laneBit (bits.getD 3 0) lane <;> decide

theorem digitVal4_testBit2 (bits : List Nat) (lane : Nat) :
    (digitVal4 bits lane).testBit 2 = laneBit (bits.getD 2 0) lane := by
  unfold digitVal4
  cases laneBit (bits.getD 0 0) lane <;>
  cases laneBit (bits.getD 1 0) lane <;>
  cases laneBit (bits.getD 2 0) lane <;>
  cases laneBit (bits.getD 3 0) lane <;> decide

theorem digitVal4_testBit3 (bits : List Nat) (lane : Nat) :
    (digitVal4 bits lane).testBit 3 = laneBit (bits.getD 3 0) lane := by
  unfold digitVal4
  cases laneBit (bits.getD 0 0) lane <;>
  cases laneBit (bits.getD 1 0) lane <;>
  cases laneBit (bits.getD 2 0) lane <;>
  cases laneBit (bits.getD 3 0) lane <;> decide

theorem digitVal4_eq_of_testBit_eq_four (bits : List Nat) (lane x : Nat) (hx : x < 16)
    (h0 : laneBit (bits.getD 0 0) lane = x.testBit 0)
    (h1 : laneBit (bits.getD 1 0) lane = x.testBit 1)
    (h2 : laneBit (bits.getD 2 0) lane = x.testBit 2)
    (h3 : laneBit (bits.getD 3 0) lane = x.testBit 3) :
    digitVal4 bits lane = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 4
  · interval_cases i
    · rw [digitVal4_testBit0, h0]
    · rw [digitVal4_testBit1, h1]
    · rw [digitVal4_testBit2, h2]
    · rw [digitVal4_testBit3, h3]
  · have hi4 : 4 ≤ i := by omega
    have hpow : 16 ≤ 2 ^ i := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi4
    have hdig : (digitVal4 bits lane).testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (digitVal4_lt_16 bits lane) hpow)
    have hxb : x.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hpow)
    rw [hdig, hxb]


theorem laneBit_digitBitSelector {width lane : Nat} (hl : lane < width)
    (p x : Nat) (b : Nat) :
    laneBit (if x.testBit b then p else bn (fullMask width) p) lane = true ↔
      laneBit p lane = x.testBit b := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  cases hb : x.testBit b <;> cases hp : laneBit p lane <;> simp [hb, hp, laneBit_bn, hf]

theorem laneBit_digitEqPlane_iff {width lane : Nat} (hl : lane < width)
    (bits : List Nat) (x : Nat) (hx : x < 16) :
    laneBit (digitEqPlane (fullMask width) bits x) lane = true ↔
      digitVal4 bits lane = x := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold digitEqPlane
  rw [laneBit_foldAnd _ hf, List.all_map, List.all_eq_true]
  constructor
  · intro hall
    have hbit : ∀ b < 4, laneBit (bits.getD b 0) lane = x.testBit b := by
      intro b hb
      have hb'' : laneBit (if x.testBit b then bits.getD b 0 else bn (fullMask width) (bits.getD b 0)) lane = true :=
        hall b (List.mem_range.mpr hb)
      exact (laneBit_digitBitSelector hl (bits.getD b 0) x b).mp hb''
    exact digitVal4_eq_of_testBit_eq_four bits lane x hx
      (hbit 0 (by decide)) (hbit 1 (by decide)) (hbit 2 (by decide)) (hbit 3 (by decide))
  · intro heq b hbmem
    have hb : b < 4 := List.mem_range.mp hbmem
    have hbit : laneBit (bits.getD b 0) lane = x.testBit b := by
      rw [← heq]
      interval_cases b
      · exact (digitVal4_testBit0 bits lane).symm
      · exact (digitVal4_testBit1 bits lane).symm
      · exact (digitVal4_testBit2 bits lane).symm
      · exact (digitVal4_testBit3 bits lane).symm
    exact (laneBit_digitBitSelector hl (bits.getD b 0) x b).mpr hbit



theorem laneBit_muxVertexPlane_eq_selected {width lane : Nat} (hl : lane < width)
    (lv : List Nat) (pdigs : List (List Nat)) (z : Nat)
    (hdigit : digitVal4 (pdigs.getD z []) lane < 13) :
    laneBit (muxVertexPlane (fullMask width) lv pdigs z) lane =
      laneBit (lv.getD (digitVal4 (pdigs.getD z []) lane) 0) lane := by
  rw [Bool.eq_iff_iff]
  unfold muxVertexPlane
  rw [laneBit_foldOr, List.any_map, List.any_eq_true]
  constructor
  · intro h
    rcases h with ⟨v, hv, hboth⟩
    simp only [Function.comp_apply] at hboth
    rw [laneBit_land, Bool.and_eq_true] at hboth
    have hv13 : v < 13 := List.mem_range.mp hv
    have heq : digitVal4 (pdigs.getD z []) lane = v :=
      (laneBit_digitEqPlane_iff hl (pdigs.getD z []) v (by omega : v < 16)).mp hboth.1
    rw [← heq] at hboth
    exact hboth.2
  · intro hsel
    refine ⟨digitVal4 (pdigs.getD z []) lane, List.mem_range.mpr hdigit, ?_⟩
    change laneBit (digitEqPlane (fullMask width) (pdigs.getD z []) (digitVal4 (pdigs.getD z []) lane) &&&
        lv.getD (digitVal4 (pdigs.getD z []) lane) 0) lane = true
    rw [laneBit_land, Bool.and_eq_true]
    constructor
    · exact (laneBit_digitEqPlane_iff hl (pdigs.getD z [])
        (digitVal4 (pdigs.getD z []) lane) (by omega : digitVal4 (pdigs.getD z []) lane < 16)).mpr rfl
    · exact hsel

theorem laneBit_muxRowPlanes_selected {width lane : Nat} (hl : lane < width)
    (lv : List Nat) (pdigs : List (List Nat)) (z : Fin 13)
    (hdigit : digitVal4 (pdigs.getD z.val []) lane < 13) :
    laneBit ((muxRowPlanes (fullMask width) lv pdigs).getD z.val 0) lane =
      laneBit (lv.getD (digitVal4 (pdigs.getD z.val []) lane) 0) lane := by
  unfold muxRowPlanes
  have hz : z.val < ((List.range 13).map fun z => muxVertexPlane (fullMask width) lv pdigs z).length := by
    simp [z.isLt]
  rw [List.getD_eq_getElem _ 0 hz]
  rw [List.getElem_map]
  have hzr : z.val < (List.range 13).length := by simp [z.isLt]
  rw [List.getElem_range hzr]
  exact laneBit_muxVertexPlane_eq_selected hl lv pdigs z.val hdigit




def digitInvalidPlane (bits : List Nat) : Nat :=
  (bits.getD 3 0) &&& (bits.getD 2 0) &&& ((bits.getD 1 0) ||| (bits.getD 0 0))

theorem digitInvalidPlane_true_of_digitVal4_ge13 (bits : List Nat) (lane : Nat)
    (h : 13 ≤ digitVal4 bits lane) :
    laneBit (digitInvalidPlane bits) lane = true := by
  unfold digitVal4 at h
  unfold digitInvalidPlane
  rw [laneBit_land, laneBit_land, laneBit_lor]
  simp only [List.getD] at h ⊢
  cases b0 : laneBit (bits[0]?.getD 0) lane <;>
  cases b1 : laneBit (bits[1]?.getD 0) lane <;>
  cases b2 : laneBit (bits[2]?.getD 0) lane <;>
  cases b3 : laneBit (bits[3]?.getD 0) lane <;>
  simp [b0, b1, b2, b3] at h ⊢

theorem digitVal4_lt_13_of_digitInvalidPlane_false (bits : List Nat) (lane : Nat)
    (h : laneBit (digitInvalidPlane bits) lane = false) :
    digitVal4 bits lane < 13 := by
  by_contra hlt
  have hge : 13 ≤ digitVal4 bits lane := by omega
  rw [digitInvalidPlane_true_of_digitVal4_ge13 bits lane hge] at h
  contradiction


def digitValueEqPlane (full : Nat) (a b : List Nat) : Nat :=
  foldAnd full ((List.range 4).map fun i =>
    eqPlane full (a.getD i 0) (b.getD i 0))

theorem digitVal4_eq_digitVal4_of_bit_eq_four (a b : List Nat) (lane : Nat)
    (h0 : laneBit (a.getD 0 0) lane = laneBit (b.getD 0 0) lane)
    (h1 : laneBit (a.getD 1 0) lane = laneBit (b.getD 1 0) lane)
    (h2 : laneBit (a.getD 2 0) lane = laneBit (b.getD 2 0) lane)
    (h3 : laneBit (a.getD 3 0) lane = laneBit (b.getD 3 0) lane) :
    digitVal4 a lane = digitVal4 b lane := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 4
  · interval_cases i
    · rw [digitVal4_testBit0, digitVal4_testBit0, h0]
    · rw [digitVal4_testBit1, digitVal4_testBit1, h1]
    · rw [digitVal4_testBit2, digitVal4_testBit2, h2]
    · rw [digitVal4_testBit3, digitVal4_testBit3, h3]
  · have hi4 : 4 ≤ i := by omega
    have hpow : 16 ≤ 2 ^ i := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi4
    have ha : (digitVal4 a lane).testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (digitVal4_lt_16 a lane) hpow)
    have hb : (digitVal4 b lane).testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (digitVal4_lt_16 b lane) hpow)
    rw [ha, hb]

theorem laneBit_digitValueEqPlane_iff {width lane : Nat} (hl : lane < width)
    (a b : List Nat) :
    laneBit (digitValueEqPlane (fullMask width) a b) lane = true ↔
      digitVal4 a lane = digitVal4 b lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold digitValueEqPlane
  rw [laneBit_foldAnd _ hf, List.all_map, List.all_eq_true]
  constructor
  · intro hall
    have hbit : ∀ i < 4, laneBit (a.getD i 0) lane = laneBit (b.getD i 0) lane := by
      intro i hi
      have hb'' : laneBit (eqPlane (fullMask width) (a.getD i 0) (b.getD i 0)) lane = true :=
        hall i (List.mem_range.mpr hi)
      rw [laneBit_eqPlane hf] at hb''
      exact beq_iff_eq.mp hb''
    exact digitVal4_eq_digitVal4_of_bit_eq_four a b lane
      (hbit 0 (by decide)) (hbit 1 (by decide)) (hbit 2 (by decide)) (hbit 3 (by decide))
  · intro heq i hi
    have hbit : laneBit (a.getD i 0) lane = laneBit (b.getD i 0) lane := by
      have hi4 : i < 4 := List.mem_range.mp hi
      interval_cases i
      · rw [← digitVal4_testBit0 a lane, ← digitVal4_testBit0 b lane, heq]
      · rw [← digitVal4_testBit1 a lane, ← digitVal4_testBit1 b lane, heq]
      · rw [← digitVal4_testBit2 a lane, ← digitVal4_testBit2 b lane, heq]
      · rw [← digitVal4_testBit3 a lane, ← digitVal4_testBit3 b lane, heq]
    change laneBit (eqPlane (fullMask width) (a.getD i 0) (b.getD i 0)) lane = true
    rw [laneBit_eqPlane hf]
    exact beq_iff_eq.mpr hbit




def digitNePlane (full : Nat) (a b : List Nat) : Nat :=
  bn full (digitValueEqPlane full a b)



def permValidPlane (full : Nat) (pdigs : List (List Nat)) : Nat :=
  foldAnd full (
    (pdigs.map fun bits => bn full (digitInvalidPlane bits)) ++
    ((BitplaneFamilyValidity.rowIndexPairs pdigs.length).map fun ij =>
      digitNePlane full (pdigs.getD ij.1 []) (pdigs.getD ij.2 [])))

theorem digit_bound_of_permValidPlane {width lane : Nat} (hl : lane < width)
    {pdigs : List (List Nat)} {z : Nat} (hz : z < pdigs.length)
    (hvalid : laneBit (permValidPlane (fullMask width) pdigs) lane = true) :
    digitVal4 (pdigs.getD z []) lane < 13 := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold permValidPlane at hvalid
  rw [laneBit_foldAnd _ hf, List.all_eq_true] at hvalid
  have hzmem : pdigs.getD z [] ∈ pdigs := by
    have hq : pdigs.getD z [] = pdigs[z] := List.getD_eq_getElem _ _ hz
    rw [hq]
    exact List.getElem_mem hz
  have hmem : bn (fullMask width) (digitInvalidPlane (pdigs.getD z [])) ∈
      (pdigs.map fun bits => bn (fullMask width) (digitInvalidPlane bits)) ++
      ((BitplaneFamilyValidity.rowIndexPairs pdigs.length).map fun ij =>
        digitNePlane (fullMask width) (pdigs.getD ij.1 []) (pdigs.getD ij.2 [])) := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨pdigs.getD z [], hzmem, rfl⟩
  have hclear : laneBit (bn (fullMask width) (digitInvalidPlane (pdigs.getD z []))) lane = true :=
    hvalid _ hmem
  rw [laneBit_bn hf] at hclear
  apply digitVal4_lt_13_of_digitInvalidPlane_false
  cases hdig : laneBit (digitInvalidPlane (pdigs.getD z [])) lane
  · rfl
  · rw [hdig] at hclear
    contradiction

theorem digit_ne_of_permValidPlane {width lane : Nat} (hl : lane < width)
    {pdigs : List (List Nat)} {i j : Nat}
    (hi : i < pdigs.length) (hij : i < j) (hj : j < pdigs.length)
    (hvalid : laneBit (permValidPlane (fullMask width) pdigs) lane = true) :
    digitVal4 (pdigs.getD i []) lane ≠ digitVal4 (pdigs.getD j []) lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold permValidPlane at hvalid
  rw [laneBit_foldAnd _ hf, List.all_eq_true] at hvalid
  have hpair : (i,j) ∈ BitplaneFamilyValidity.rowIndexPairs pdigs.length := by
    exact BitplaneFamilyValidity.mem_rowIndexPairs.mpr ⟨hi, hij, hj⟩
  have hmem : digitNePlane (fullMask width) (pdigs.getD i []) (pdigs.getD j []) ∈
      (pdigs.map fun bits => bn (fullMask width) (digitInvalidPlane bits)) ++
      ((BitplaneFamilyValidity.rowIndexPairs pdigs.length).map fun ij =>
        digitNePlane (fullMask width) (pdigs.getD ij.1 []) (pdigs.getD ij.2 [])) := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(i,j), hpair, rfl⟩
  have hnebit : laneBit (digitNePlane (fullMask width) (pdigs.getD i []) (pdigs.getD j [])) lane = true :=
    hvalid _ hmem
  unfold digitNePlane at hnebit
  rw [laneBit_bn hf] at hnebit
  intro heq
  have heqbit : laneBit (digitValueEqPlane (fullMask width) (pdigs.getD i []) (pdigs.getD j [])) lane = true :=
    (laneBit_digitValueEqPlane_iff hl (pdigs.getD i []) (pdigs.getD j [])).mpr heq
  rw [heqbit] at hnebit
  contradiction



theorem exists_equiv_of_permValidPlane {width lane : Nat} (hl : lane < width)
    {pdigs : List (List Nat)} (hlen : pdigs.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pdigs) lane = true) :
    ∃ e : Fin 13 ≃ Fin 13,
      ∀ z : Fin 13, (e z).val = digitVal4 (pdigs.getD z.val []) lane := by
  let f : Fin 13 → Fin 13 := fun z =>
    ⟨digitVal4 (pdigs.getD z.val []) lane,
      digit_bound_of_permValidPlane hl (by rw [hlen]; exact z.isLt) hvalid⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have hvals : digitVal4 (pdigs.getD a.val []) lane = digitVal4 (pdigs.getD b.val []) lane :=
      congrArg Fin.val hab
    by_cases hlt : a.val < b.val
    · exfalso
      exact digit_ne_of_permValidPlane hl (by rw [hlen]; exact a.isLt) hlt (by rw [hlen]; exact b.isLt) hvalid hvals
    · by_cases hgt : b.val < a.val
      · exfalso
        exact digit_ne_of_permValidPlane hl (by rw [hlen]; exact b.isLt) hgt (by rw [hlen]; exact a.isLt) hvalid hvals.symm
      · omega
  refine ⟨Equiv.ofBijective f (Function.Injective.bijective_of_finite hinj), ?_⟩
  intro z
  rfl

theorem laneLine_muxRowPlanes_eq_perm_symm_of_digitEquiv {width lane : Nat} (hl : lane < width)
    (lv : List Nat) {pdigs : List (List Nat)} (hlen : pdigs.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pdigs) lane = true)
    (e : Fin 13 ≃ Fin 13)
    (he : ∀ z : Fin 13, (e z).val = digitVal4 (pdigs.getD z.val []) lane) :
    laneLine (muxRowPlanes (fullMask width) lv pdigs) lane =
      (laneLine lv lane).map e.symm.toEmbedding := by
  apply Finset.ext
  intro j
  rw [mem_laneLine]
  have hbound : digitVal4 (pdigs.getD j.val []) lane < 13 :=
    digit_bound_of_permValidPlane hl (by rw [hlen]; exact j.isLt) hvalid
  rw [laneBit_muxRowPlanes_selected hl lv pdigs j hbound]
  rw [← he j]
  have horig : laneBit (lv.getD (e j).val 0) lane = true ↔ e j ∈ laneLine lv lane :=
    (mem_laneLine lv lane (e j)).symm
  rw [horig]
  constructor
  · intro h
    exact Finset.mem_map.mpr ⟨e j, h, e.symm_apply_apply j⟩
  · intro h
    rcases Finset.mem_map.mp h with ⟨i, hi, hij⟩
    have hij' : e.symm i = j := by
      simpa using hij
    have hcongr := congrArg e hij'
    have hfi : i = e j := by
      simpa using hcongr
    rw [hfi] at hi
    exact hi


end BitplaneLaneVaryingPerm

namespace BitplaneBucket31Compute

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality
open BitplaneScanLogic BitplaneLaneGeometry BitplaneLaneVaryingPerm BitplaneFamilySetEquality

def constVertexPlanes (width mask : Nat) : List Nat :=
  (List.range 13).map fun v => if mask.testBit v then fullMask width else 0

def b31ParentPlanes (width : Nat) : List Nat := constVertexPlanes width 31

def selectPlane (full sel yes no : Nat) : Nat :=
  (sel &&& yes) ||| ((bn full sel) &&& no)

def selectVertexPlanes (full sel : Nat) (yes no : List Nat) : List Nat :=
  (List.range 13).map fun v =>
    selectPlane full sel (yes.getD v 0) (no.getD v 0)

def b31TargetPlanes (width sel : Nat) : List (List Nat) :=
  let full := fullMask width
  let rowA1 := constVertexPlanes width 31
  let rowA2 := constVertexPlanes width 481
  let rowB1 := constVertexPlanes width 31
  let rowB2 := constVertexPlanes width 992
  [selectVertexPlanes full sel rowB1 rowA1,
   selectVertexPlanes full sel rowB2 rowA2]

def overlapPlanes (lv cv : List Nat) : List Nat :=
  (List.finRange 13).map fun v => (lv.getD v.val 0) &&& (cv.getD v.val 0)


theorem countVal_overlapPlanes_eq_card_inter (lv cv : List Nat) (lane : Nat) :
    countVal (overlapPlanes lv cv) lane =
      ((laneLine lv lane) ∩ (laneLine cv lane)).card := by
  unfold overlapPlanes countVal
  rw [← countP_eq_sum_bval]
  have hset : laneLine lv lane ∩ laneLine cv lane =
      ((List.finRange 13).toFinset.filter fun v =>
        laneBit (lv.getD v.val 0) lane = true ∧ laneBit (cv.getD v.val 0) lane = true) := by
    ext v
    simp [laneLine]
  rw [hset]
  rw [List.Nodup.card_eq_countP
    (P := fun v : Fin 13 =>
      laneBit (lv.getD v.val 0) lane = true ∧ laneBit (cv.getD v.val 0) lane = true)
    (List.nodup_finRange 13)]
  rw [List.countP_map]
  apply List.countP_congr
  intro v hv
  simp [laneBit_land]

def le1Plane (full width : Nat) (x : Vec4) : Nat :=
  bn full (gt4 full x (constVec4 width 1))

def b31CandidateScanPlane (width : Nat) (cv : List Nat) : Nat :=
  let full := fullMask width
  let sizeOK := eq4 full (cardVecOfPlanes cv) (constVec4 width 5)
  let overlap := overlapPlanes (b31ParentPlanes width) cv
  let interOK := le1Plane full width (count4 overlap)
  sizeOK &&& interOK

def b31PlaneCheck (width active : Nat) (cv : List Nat) (pdigs : List (List Nat)) (childB : Nat) : Nat :=
  let full := fullMask width
  let queryRows := [b31ParentPlanes width, cv]
  let muxed := muxRowsPlanes full queryRows pdigs
  let target := b31TargetPlanes width childB
  b31CandidateScanPlane width cv &&&
    permValidPlane full pdigs &&&
    familySetEqPlane full muxed target &&&
    active

end BitplaneBucket31Compute

namespace E19BiglineBridge

open BiglineFamilyBasic PermutationAction E19Sat

theorem lineCost_eq_costof_of_size_range (L : Finset (Fin 13))
    (h3 : 3 ≤ L.card) (h5 : L.card ≤ 5) :
    lineCost L = costof L.card := by
  have hc : L.card = 3 ∨ L.card = 4 ∨ L.card = 5 := by omega
  rcases hc with h | h | h <;> (unfold lineCost costof; rw [h]; norm_num)

theorem familyCost_eq_costF (F : Finset (Finset (Fin 13))) (h : SizeRange F) :
    familyCost F = costF F := by
  unfold familyCost costF
  apply Finset.sum_congr rfl
  intro L hL
  exact lineCost_eq_costof_of_size_range L (h L hL).1 (h L hL).2

theorem permLine_eq_map (e : Fin 13 ≃ Fin 13) (L : Finset (Fin 13)) :
    permLine e L = L.map e.toEmbedding := by
  rw [Finset.map_eq_image]
  apply Finset.image_congr
  intro x hx
  rfl

theorem permFamily_eq_img (e : Fin 13 ≃ Fin 13) (F : Finset (Finset (Fin 13))) :
    permFamily e F = img e F := by
  unfold permFamily img
  apply Finset.image_congr
  intro L hL
  exact permLine_eq_map e L


end E19BiglineBridge

namespace SizeInterNoOmission

variable {V : Type} [DecidableEq V]
open SizeInterMaximality

end SizeInterNoOmission

namespace PermutationNoOmission

variable {V : Type} [DecidableEq V]
open SizeInterMaximality PermutationAction

def SameOrbit (F G : Finset (Finset V)) : Prop :=
  ∃ π : Equiv.Perm V, permFamily π F = G

def CertOrbit (Certified : Finset (Finset V) → Prop) (H : Finset (Finset V)) : Prop :=
  ∃ R, Certified R ∧ SameOrbit R H

theorem sameOrbit_refl (F : Finset (Finset V)) : SameOrbit F F := by
  refine ⟨1, ?_⟩
  exact permFamily_one F

theorem certOrbit_self (Certified : Finset (Finset V) → Prop) {H : Finset (Finset V)}
    (h : Certified H) : CertOrbit Certified H := by
  exact ⟨H, h, sameOrbit_refl H⟩




theorem certOrbit_of_referenceEdge
    (Certified : Finset (Finset V) → Prop)
    {child representative : Finset (Finset V)} (π : Equiv.Perm V)
    (hrep : Certified representative)
    (hmap : permFamily π child = representative) :
    CertOrbit Certified child := by
  refine ⟨representative, hrep, π.symm, ?_⟩
  rw [← hmap]
  exact permFamily_symm_right π child









end PermutationNoOmission

namespace MaskReferenceBridge

open E19Atomic E19AtomicMask E19BiglineBridge PermutationAction PermutationNoOmission

def maskFamily (blocks : List Nat) : Finset (Finset (Fin 13)) :=
  blocks.toFinset.image (decode 13)




end MaskReferenceBridge

namespace BitplaneLaneVaryingReference

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic BitplaneLaneGeometry
open BitplanePlaneInput BitplaneFamilySetEquality
open BitplaneLaneVaryingPerm MaskReferenceBridge PermutationNoOmission PermutationAction
open E19Atomic E19AtomicMask E19BiglineBridge

theorem maskFamily_masksAtPlanes (rows : List (List Nat)) (lane : Nat) :
    maskFamily (masksAtPlanes rows lane) =
      (rows.map fun lv => laneLine lv lane).toFinset := by
  unfold maskFamily masksAtPlanes
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, hmx⟩
    rw [List.mem_toFinset] at hm
    rcases List.mem_map.mp hm with ⟨lv, hlv, rfl⟩
    rw [decode_encode] at hmx
    rw [← hmx]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨lv, hlv, rfl⟩)
  · intro hx
    rw [List.mem_toFinset] at hx
    rcases List.mem_map.mp hx with ⟨lv, hlv, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨encode (laneLine lv lane), ?_, decode_encode _⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨lv, hlv, rfl⟩)


theorem permFamily_symm_maskFamily_muxRows {width lane : Nat}
    (e : Fin 13 ≃ Fin 13) (rows : List (List Nat)) (pdigs : List (List Nat))
    (hrow : ∀ lv ∈ rows,
      laneLine (muxRowPlanes (fullMask width) lv pdigs) lane =
        (laneLine lv lane).map e.symm.toEmbedding) :
    permFamily e.symm (maskFamily (masksAtPlanes rows lane)) =
      maskFamily (masksAtPlanes (muxRowsPlanes (fullMask width) rows pdigs) lane) := by
  rw [maskFamily_masksAtPlanes, maskFamily_masksAtPlanes]
  rw [permFamily_eq_img]
  unfold muxRowsPlanes
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, hax⟩
    rw [List.mem_toFinset] at ha
    rcases List.mem_map.mp ha with ⟨lv, hlv, rfl⟩
    have hm := hrow lv hlv
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨muxRowPlanes (fullMask width) lv pdigs, List.mem_map.mpr ⟨lv, hlv, rfl⟩, ?_⟩
    rw [hm]
    rw [← hax]
  · intro hx
    rw [List.mem_toFinset] at hx
    rcases List.mem_map.mp hx with ⟨mlv, hmlv, rfl⟩
    rcases List.mem_map.mp hmlv with ⟨lv, hlv, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨laneLine lv lane, ?_, ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨lv, hlv, rfl⟩)
    · rw [hrow lv hlv]




end BitplaneLaneVaryingReference

namespace L3EndpointAdapters

open SizeInterMaximality SizeInterScanSemantics E19Sat

variable {V : Type} [DecidableEq V]

theorem filterIntersects_card_eq_interCount_add_one
    (H : Finset (Finset V)) {x : Finset V}
    (hx : x ∈ H) (hnonempty : x.Nonempty) :
    (H.filter fun b => Intersects b x).card = interCount H x + 1 := by
  classical
  have hcount : interCount H x = ((H.erase x).filter fun b => Intersects b x).card := by
    unfold interCount
    rw [Finset.sum_boole (fun m => m ≠ x ∧ Intersects m x) H]
    have hfs : H.filter (fun m => m ≠ x ∧ Intersects m x) =
        (H.erase x).filter fun m => Intersects m x := by
      ext m
      simp [Finset.mem_filter, Finset.mem_erase, and_comm, and_left_comm, and_assoc]
    rw [hfs]
    simp
  have hset : H.filter (fun b => Intersects b x) =
      insert x ((H.erase x).filter fun b => Intersects b x) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hb
      by_cases hbxy : b = x
      · exact Or.inl hbxy
      · exact Or.inr ⟨⟨hbxy, hb.1⟩, hb.2⟩
    · intro hb
      rcases hb with rfl | ⟨⟨hbne, hbH⟩, hbint⟩
      · exact ⟨hx, by simpa [Intersects] using hnonempty⟩
      · exact ⟨hbH, hbint⟩
  have hxnot : x ∉ (H.erase x).filter fun b => Intersects b x := by
    simp
  rw [hset, Finset.card_insert_of_notMem hxnot, ← hcount]



theorem maximalSI_iff_filterIntersects
    {H : Finset (Finset V)} {x : Finset V}
    (hx : x ∈ H) (hnonempty : ∀ a ∈ H, a.Nonempty) :
    ((∀ m ∈ H, m.card ≤ x.card) ∧
      (∀ m ∈ H, m.card = x.card →
        (H.filter fun b => Intersects b m).card ≤
          (H.filter fun b => Intersects b x).card)) ↔
    (∀ m ∈ H, m.card ≤ x.card) ∧
      (∀ m ∈ H, m.card = x.card → interCount H m ≤ interCount H x) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro m hm hcard
    have hz := h.2 m hm hcard
    rw [filterIntersects_card_eq_interCount_add_one H hm (hnonempty m hm),
      filterIntersects_card_eq_interCount_add_one H hx (hnonempty x hx)] at hz
    omega
  · intro h
    refine ⟨h.1, ?_⟩
    intro m hm hcard
    have hz := h.2 m hm hcard
    rw [filterIntersects_card_eq_interCount_add_one H hm (hnonempty m hm),
      filterIntersects_card_eq_interCount_add_one H hx (hnonempty x hx)]
    omega


theorem map_symm_map_eq_id (e : Fin 13 ≃ Fin 13) (x : Finset (Fin 13)) :
    (x.map e.toEmbedding).map e.symm.toEmbedding = x := by
  ext v
  simp

end L3EndpointAdapters

namespace OrbitClosureAdapter

open PermutationAction PermutationNoOmission E19Sat

abbrev Fam13 := Finset (Finset (Fin 13))

theorem permLine_eq_map (π : Fin 13 ≃ Fin 13) (L : Finset (Fin 13)) :
    permLine π L = L.map π.toEmbedding := by
  unfold permLine
  rw [Finset.map_eq_image π.toEmbedding]
  rfl

theorem permFamily_eq_img (π : Fin 13 ≃ Fin 13) (F : Fam13) :
    permFamily π F = img π F := by
  unfold permFamily img
  congr 1
  funext L
  exact permLine_eq_map π L


def orbitClosure (C0 : Finset Fam13) : Finset Fam13 :=
  (Finset.univ : Finset (Fin 13 ≃ Fin 13)).biUnion fun π => C0.image (img π)

theorem mem_orbitClosure {C0 : Finset Fam13} {F : Fam13} :
    F ∈ orbitClosure C0 ↔ ∃ π : Fin 13 ≃ Fin 13, ∃ R ∈ C0, img π R = F := by
  unfold orbitClosure
  simp

theorem base_subset_orbitClosure (C0 : Finset Fam13) :
    C0 ⊆ orbitClosure C0 := by
  intro F hF
  rw [mem_orbitClosure]
  refine ⟨1, F, hF, ?_⟩
  rw [← permFamily_eq_img]
  exact permFamily_one F

theorem mem_orbitClosure_of_mem_base {C0 : Finset Fam13} {F : Fam13}
    (h : F ∈ C0) : F ∈ orbitClosure C0 :=
  base_subset_orbitClosure C0 h

theorem mem_orbitClosure_of_certOrbit {C0 : Finset Fam13} {F : Fam13}
    (h : CertOrbit (fun R => R ∈ C0) F) : F ∈ orbitClosure C0 := by
  rcases h with ⟨R, hR, π, hπ⟩
  rw [mem_orbitClosure]
  refine ⟨π, R, hR, ?_⟩
  rw [← permFamily_eq_img]
  exact hπ


end OrbitClosureAdapter

namespace L3ScanEndpointAdapter

open BiglineFamilyBasic SizeInterMaximality
open L3EndpointAdapters OrbitClosureAdapter PermutationAction PermutationNoOmission

abbrev Fam13 := Finset (Finset (Fin 13))

theorem chooseCost_eq_lineCost (a : Finset (Fin 13)) :
    a.card.choose 2 - 1 = lineCost a := by
  unfold lineCost
  rw [Nat.choose_two_right]

theorem chooseCost_sum_eq_familyCost (F : Fam13) :
    (∑ a ∈ F, (a.card.choose 2 - 1)) = familyCost F := by
  unfold familyCost
  apply Finset.sum_congr rfl
  intro a ha
  exact chooseCost_eq_lineCost a

theorem validBigline_of_endpoint
    {F : Fam13}
    (hsize : ∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23) :
    ValidBigline F := by
  refine ⟨hsize, hlinear, ?_⟩
  rwa [chooseCost_sum_eq_familyCost] at hcost

theorem nonempty_of_size_lower {a : Finset (Fin 13)} (h : 3 ≤ a.card) : a.Nonempty := by
  rw [← Finset.card_pos]
  omega




theorem endpoint_scanClosure_of_labeled
    (C0 : Finset Fam13)
    (bucket : Fam13 → Prop)
    (scanStep : ∀ F x, CertOrbit (fun Q => Q ∈ C0) F → x ∉ F →
      ValidBigline (insert x F) → MaximalSI (insert x F) x → bucket F →
      CertOrbit (fun Q => Q ∈ C0) (insert x F))
    {F : Fam13} {x : Finset (Fin 13)}
    (hF : F ∈ orbitClosure C0)
    (hxnot : x ∉ F)
    (hsize : ∀ a ∈ insert x F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ insert x F, ∀ b ∈ insert x F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ insert x F, (a.card.choose 2 - 1)) ≤ 23)
    (hdom : ∀ m ∈ insert x F, m.card ≤ x.card)
    (htied : ∀ m ∈ insert x F, m.card = x.card →
      ((insert x F).filter fun b => (b ∩ m).Nonempty).card ≤
        ((insert x F).filter fun b => (b ∩ x).Nonempty).card)
    (hbucket : bucket F) :
    ∃ F' ∈ orbitClosure C0, ∃ e : Fin 13 ≃ Fin 13,
      insert x F = F'.image (Finset.map e.toEmbedding) := by
  have hvalid : ValidBigline (insert x F) :=
    validBigline_of_endpoint hsize hlinear hcost
  have hmemx : x ∈ insert x F := Finset.mem_insert_self x F
  have hnonempty : ∀ a ∈ insert x F, a.Nonempty := by
    intro a ha
    exact nonempty_of_size_lower (hsize a ha).1
  have hmaxpair := (maximalSI_iff_filterIntersects hmemx hnonempty).mp ⟨hdom, htied⟩
  have hmax : MaximalSI (insert x F) x := ⟨hmemx, hmaxpair.1, hmaxpair.2⟩
  have hparentOrbit : CertOrbit (fun Q => Q ∈ C0) F := by
    rw [mem_orbitClosure] at hF
    rcases hF with ⟨π, R, hR, himg⟩
    refine ⟨R, hR, π, ?_⟩
    rw [permFamily_eq_img]
    exact himg
  have hchildOrbit := scanStep F x hparentOrbit hxnot hvalid hmax hbucket
  have hchildmem := mem_orbitClosure_of_certOrbit hchildOrbit
  rw [mem_orbitClosure] at hchildmem
  rcases hchildmem with ⟨e, R, hR, himg⟩
  refine ⟨R, mem_orbitClosure_of_mem_base hR, e, ?_⟩
  exact himg.symm




theorem endpoint_coverage_of_certCoverage
    (C0 : Finset Fam13)
    (bucket : Fam13 → Prop)
    (coverage : ∀ F : Fam13, ValidBigline F → bucket F →
      CertOrbit (fun Q => Q ∈ C0) F)
    {F : Fam13}
    (hsize : ∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23)
    (hbucket : bucket F) :
    F ∈ orbitClosure C0 := by
  exact mem_orbitClosure_of_certOrbit
    (coverage F (validBigline_of_endpoint hsize hlinear hcost) hbucket)








theorem root_mem_orbitClosure {C0 : Finset Fam13}
    (hroot : (∅ : Fam13) ∈ C0) : (∅ : Fam13) ∈ orbitClosure C0 :=
  mem_orbitClosure_of_mem_base hroot






theorem endpoint_member_validity_orbitClosure
    {C0 : Finset Fam13}
    (hvalid0 : ∀ R ∈ C0, ValidBigline R)
    {F : Fam13} (hF : F ∈ orbitClosure C0) :
    (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 := by
  rw [mem_orbitClosure] at hF
  rcases hF with ⟨π, R, hR, himg⟩
  have hvalidR := hvalid0 R hR
  have hvalidPerm : ValidBigline (permFamily π R) :=
    (validBigline_permFamily_iff π R).mpr hvalidR
  rw [permFamily_eq_img] at hvalidPerm
  rw [himg] at hvalidPerm
  rcases hvalidPerm with ⟨hsize, hlinear, hcost⟩
  refine ⟨hsize, hlinear, ?_⟩
  rwa [chooseCost_sum_eq_familyCost]


end L3ScanEndpointAdapter

namespace L3ColoringOrbitAdapter

open E19Sat L3EndpointAdapters OrbitClosureAdapter

abbrev Fam13 := Finset (Finset (Fin 13))

theorem map_map_symm_eq_id2 (e : Fin 13 ≃ Fin 13) (x : Finset (Fin 13)) :
    (x.map e.symm.toEmbedding).map e.toEmbedding = x := by
  have h := map_symm_map_eq_id e.symm x
  simpa using h



def implicitPairs (F : Fam13) : Finset (Finset (Fin 13)) :=
  (Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a


def colorObjects (F : Fam13) : Finset (Finset (Fin 13)) :=
  F ∪ implicitPairs F


def ProperColoring13 (F : Fam13) : Prop :=
  ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
    A ∈ colorObjects F →
    B ∈ colorObjects F →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

theorem mem_implicitPairs_map_symm_iff (π : Fin 13 ≃ Fin 13)
    {R : Fam13} {A : Finset (Fin 13)} :
    A.map π.symm.toEmbedding ∈ implicitPairs R ↔
      A ∈ implicitPairs (img π R) := by
  constructor
  · intro h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard] at h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard]
    have hcard : A.card = 2 := by
      have hc := h.1.2
      rw [Finset.card_map] at hc
      exact hc
    refine ⟨⟨Finset.subset_univ A, hcard⟩, ?_⟩
    intro a ha hsub
    simp [img] at ha
    rcases ha with ⟨r, hr, rfl⟩
    have hm : A.map π.symm.toEmbedding ⊆ r := by
      have hm0 := (Finset.map_subset_map (f := π.symm.toEmbedding)
        (s₁ := A) (s₂ := r.map π.toEmbedding)).mpr hsub
      rw [map_symm_map_eq_id π r] at hm0
      exact hm0
    exact h.2 r hr hm
  · intro h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard] at h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard]
    have hcard : (A.map π.symm.toEmbedding).card = 2 := by
      rw [Finset.card_map]
      exact h.1.2
    refine ⟨⟨Finset.subset_univ _, hcard⟩, ?_⟩
    intro r hr hsub
    have hm : A ⊆ r.map π.toEmbedding := by
      have hm0 := (Finset.map_subset_map (f := π.toEmbedding)
        (s₁ := A.map π.symm.toEmbedding) (s₂ := r)).mpr hsub
      rw [map_map_symm_eq_id2 π A] at hm0
      exact hm0
    have hamem : r.map π.toEmbedding ∈ img π R := by
      unfold img
      rw [Finset.mem_image]
      exact ⟨r, hr, rfl⟩
    exact h.2 _ hamem hm

theorem mem_colorObjects_map_symm_iff (π : Fin 13 ≃ Fin 13)
    {R : Fam13} {A : Finset (Fin 13)} :
    A.map π.symm.toEmbedding ∈ colorObjects R ↔
      A ∈ colorObjects (img π R) := by
  unfold colorObjects
  simp only [Finset.mem_union]
  constructor
  · intro h
    rcases h with hbig | hpair
    · refine Or.inl ?_
      unfold img
      rw [Finset.mem_image]
      refine ⟨A.map π.symm.toEmbedding, hbig, ?_⟩
      exact map_map_symm_eq_id2 π A
    · exact Or.inr ((mem_implicitPairs_map_symm_iff π).mp hpair)
  · intro h
    rcases h with hbig | hpair
    · rw [Finset.mem_image] at hbig
      rcases hbig with ⟨r, hr, hrA⟩
      refine Or.inl ?_
      have hreq : A.map π.symm.toEmbedding = r := by
        rw [← hrA]
        exact map_symm_map_eq_id π r
      rw [hreq]
      exact hr
    · exact Or.inr ((mem_implicitPairs_map_symm_iff π).mpr hpair)


theorem properColoring13_img {R : Fam13} (π : Fin 13 ≃ Fin 13)
    (h : ProperColoring13 R) : ProperColoring13 (img π R) := by
  rcases h with ⟨c0, hc0⟩
  refine ⟨fun A => c0 (A.map π.symm.toEmbedding), ?_⟩
  intro A B hA hB hne hinter
  have hA0 : A.map π.symm.toEmbedding ∈ colorObjects R :=
    (mem_colorObjects_map_symm_iff π).mpr hA
  have hB0 : B.map π.symm.toEmbedding ∈ colorObjects R :=
    (mem_colorObjects_map_symm_iff π).mpr hB
  have hne0 : A.map π.symm.toEmbedding ≠ B.map π.symm.toEmbedding := by
    intro heq
    apply hne
    have hmap := congrArg (fun z => z.map π.toEmbedding) heq
    rw [map_map_symm_eq_id2 π A, map_map_symm_eq_id2 π B] at hmap
    exact hmap
  have hinter0 : (A.map π.symm.toEmbedding ∩ B.map π.symm.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]
    exact hinter.map
  exact hc0 _ _ hA0 hB0 hne0 hinter0


theorem card_img (e : Fin 13 ≃ Fin 13) (F : Fam13) :
    (img e F).card = F.card := by
  unfold img
  exact Finset.card_image_of_injective F (Finset.map_injective e.toEmbedding)

theorem card_biUnion_img (e : Fin 13 ≃ Fin 13) (F : Fam13) :
    ((img e F).biUnion id).card = (F.biUnion id).card := by
  have hset : (img e F).biUnion id = (F.biUnion id).map e.toEmbedding := by
    ext x
    simp only [img, Finset.mem_biUnion, Finset.mem_image, id, Finset.mem_map]
    constructor
    · rintro ⟨A, ⟨U, hU, rfl⟩, hx⟩
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact ⟨y, ⟨U, hU, hy⟩, rfl⟩
    · rintro ⟨y, ⟨U, hU, hy⟩, rfl⟩
      exact ⟨U.map e.toEmbedding, ⟨U, hU, rfl⟩, Finset.mem_map_of_mem _ hy⟩
  rw [hset, Finset.card_map]



theorem properColoring13_orbitClosure_of_dense
    {C0 : Finset Fam13}
    (hcolor0 : ∀ R ∈ C0, 6 ≤ R.card → R.card ≤ 11 →
      (R.biUnion id).card = 12 → ProperColoring13 R)
    {F : Fam13} (hF : F ∈ orbitClosure C0)
    (h6 : 6 ≤ F.card) (h11 : F.card ≤ 11)
    (hsupport : (F.biUnion id).card = 12) :
    ProperColoring13 F := by
  rw [mem_orbitClosure] at hF
  rcases hF with ⟨π, R, hR, himg⟩
  have hcardR : R.card = F.card := by
    rw [← himg, card_img]
  have hsuppR : (R.biUnion id).card = 12 := by
    have hs := congrArg Finset.card (congrArg (Finset.biUnion · id) himg)
    rw [card_biUnion_img] at hs
    omega
  have hR6 : 6 ≤ R.card := by omega
  have hR11 : R.card ≤ 11 := by omega
  rw [← himg]
  exact properColoring13_img π (hcolor0 R hR hR6 hR11 hsuppR)


end L3ColoringOrbitAdapter

namespace L3EndpointAssembly

open BiglineFamilyBasic SizeInterMaximality
open L3EndpointAdapters L3ScanEndpointAdapter L3ColoringOrbitAdapter
open PermutationNoOmission OrbitClosureAdapter

abbrev Fam13 := Finset (Finset (Fin 13))


def bucketCode (F : Fam13) : Nat :=
  ∑ a ∈ F, ∑ v ∈ a, 2 ^ v.val


def LeafEndpoint (LO HI : Nat) : Prop :=
  ∃ C : Finset (Finset (Finset (Fin 13))),
    (∅ : Finset (Finset (Fin 13))) ∈ C ∧
    (∀ F ∈ C, (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23) ∧
    (∀ F ∈ C, ∀ x : Finset (Fin 13), x ∉ F →
      (∀ a ∈ insert x F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ insert x F, ∀ b ∈ insert x F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ insert x F, (a.card.choose 2 - 1)) ≤ 23 →
      (∀ m ∈ insert x F, m.card ≤ x.card) →
      (∀ m ∈ insert x F, m.card = x.card →
        ((insert x F).filter fun b => (b ∩ m).Nonempty).card ≤
        ((insert x F).filter fun b => (b ∩ x).Nonempty).card) →
      LO ≤ bucketCode F ∧ bucketCode F < HI →
      ∃ F' ∈ C, ∃ e : Fin 13 ≃ Fin 13,
        insert x F = F'.image (Finset.map e.toEmbedding)) ∧
    (∀ F ∈ C,
      (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 →
      6 ≤ F.card → F.card ≤ 11 → (F.biUnion id).card = 12 →
      ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
        A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
        B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
        A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
    (∀ F : Finset (Finset (Fin 13)),
      (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 →
      LO ≤ bucketCode F ∧ bucketCode F < HI →
      F ∈ C)





theorem leafEndpoint_of_bucketWitnesses
    (LO HI : Nat)
    (C0 : Finset Fam13)
    (hroot : (∅ : Fam13) ∈ C0)
    (hvalid0 : ∀ R ∈ C0, ValidBigline R)
    (scanStep : ∀ F x, CertOrbit (fun Q => Q ∈ C0) F → x ∉ F →
      ValidBigline (insert x F) → MaximalSI (insert x F) x →
      LO ≤ bucketCode F → bucketCode F < HI →
      CertOrbit (fun Q => Q ∈ C0) (insert x F))
    (coverage : ∀ F : Fam13, ValidBigline F →
      LO ≤ bucketCode F → bucketCode F < HI →
      CertOrbit (fun Q => Q ∈ C0) F)
    (hcolor0 : ∀ R ∈ C0, 6 ≤ R.card → R.card ≤ 11 →
      (R.biUnion id).card = 12 → ProperColoring13 R) :
    LeafEndpoint LO HI := by
  refine ⟨orbitClosure C0, ?_, ?_, ?_, ?_, ?_⟩
  · exact root_mem_orbitClosure hroot
  · intro F hF
    exact endpoint_member_validity_orbitClosure hvalid0 hF
  · intro F hFC x hxnot hsize hlinear hcost hdom htied hbucket
    exact endpoint_scanClosure_of_labeled C0 (fun G => LO ≤ bucketCode G ∧ bucketCode G < HI)
      (fun G y hy hyn hv hm hb => scanStep G y hy hyn hv hm hb.1 hb.2)
      hFC hxnot hsize hlinear hcost hdom htied hbucket
  · intro F hF _hsize _hlinear _hcost hc6 hc11 hsupport
    rcases properColoring13_orbitClosure_of_dense hcolor0 hF hc6 hc11 hsupport with ⟨c, hc⟩
    exact ⟨c, hc⟩
  · intro F hsize hlinear hcost hbucket
    exact endpoint_coverage_of_certCoverage C0
      (fun G => LO ≤ bucketCode G ∧ bucketCode G < HI)
      (fun G hv hb => coverage G hv hb.1 hb.2)
      hsize hlinear hcost hbucket


end L3EndpointAssembly

namespace L3Bucket31Coverage

open Finset
open BiglineFamilyBasic
open L3EndpointAssembly
open E19Atomic E19AtomicMask

abbrev Fam13 := Finset (Finset (Fin 13))

def incidenceAt (F : Fam13) (v : Fin 13) : Nat :=
  (F.filter fun a => v ∈ a).card

def vertexWeight (v : Fin 13) : Nat := 2 ^ v.val

theorem incidenceAt_weighted_eq_sum (F : Fam13) (v : Fin 13) :
    incidenceAt F v * vertexWeight v =
      ∑ a ∈ F, if v ∈ a then vertexWeight v else 0 := by
  unfold incidenceAt
  rw [Finset.card_filter]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : v ∈ a <;> simp [h]

theorem line_weight_eq_indicator_sum (a : Finset (Fin 13)) :
    (∑ v ∈ a, vertexWeight v) = ∑ v : Fin 13, if v ∈ a then vertexWeight v else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp



theorem incidenceAt_eq_sum_indicator (F : Fam13) (v : Fin 13) :
    incidenceAt F v = ∑ a ∈ F, (if v ∈ a then 1 else 0) := by
  unfold incidenceAt
  rw [Finset.card_filter]

theorem line_card_eq_indicator_sum (a : Finset (Fin 13)) :
    a.card = ∑ v : Fin 13, (if v ∈ a then 1 else 0) := by
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp

theorem incidence_sum_eq_line_card_sum (F : Fam13) :
    (∑ v : Fin 13, incidenceAt F v) = ∑ a ∈ F, a.card := by
  calc
    (∑ v : Fin 13, incidenceAt F v)
        = ∑ v : Fin 13, ∑ a ∈ F, (if v ∈ a then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro v hv
          exact incidenceAt_eq_sum_indicator F v
    _ = ∑ a ∈ F, ∑ v : Fin 13, (if v ∈ a then 1 else 0) := by
          exact Finset.sum_comm
    _ = ∑ a ∈ F, a.card := by
          apply Finset.sum_congr rfl
          intro a ha
          exact (line_card_eq_indicator_sum a).symm

theorem incidence_sum_eq_low_of_high_zero (F : Fam13)
    (hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0) :
    (∑ v : Fin 13, incidenceAt F v) =
      incidenceAt F ⟨0, by norm_num⟩ + incidenceAt F ⟨1, by norm_num⟩ +
        incidenceAt F ⟨2, by norm_num⟩ + incidenceAt F ⟨3, by norm_num⟩ +
        incidenceAt F ⟨4, by norm_num⟩ := by
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]
  have h5 := hhigh ⟨5, by norm_num⟩ (by norm_num)
  have h6 := hhigh ⟨6, by norm_num⟩ (by norm_num)
  have h7 := hhigh ⟨7, by norm_num⟩ (by norm_num)
  have h8 := hhigh ⟨8, by norm_num⟩ (by norm_num)
  have h9 := hhigh ⟨9, by norm_num⟩ (by norm_num)
  have h10 := hhigh ⟨10, by norm_num⟩ (by norm_num)
  have h11 := hhigh ⟨11, by norm_num⟩ (by norm_num)
  have h12 := hhigh ⟨12, by norm_num⟩ (by norm_num)
  rw [h5,h6,h7,h8,h9,h10,h11,h12]
  simp

theorem line_card_sum_bounds (F : Fam13) (hsize : SizeRange F) :
    3 * F.card ≤ (∑ a ∈ F, a.card) ∧ (∑ a ∈ F, a.card) ≤ 5 * F.card := by
  constructor
  · calc
      3 * F.card = ∑ a ∈ F, 3 := by simp; omega
      _ ≤ ∑ a ∈ F, a.card := by
        apply Finset.sum_le_sum
        intro a ha
        exact (hsize a ha).1
  · calc
      (∑ a ∈ F, a.card) ≤ ∑ a ∈ F, 5 := by
        apply Finset.sum_le_sum
        intro a ha
        exact (hsize a ha).2
      _ = 5 * F.card := by simp; omega

theorem incidence_le_card (F : Fam13) (v : Fin 13) :
    incidenceAt F v ≤ F.card := by
  unfold incidenceAt
  exact Finset.card_filter_le F fun a => v ∈ a


theorem incidence_arithmetic_cases (m0 m1 m2 m3 m4 n : Nat)
    (hw : m0 + 2*m1 + 4*m2 + 8*m3 + 16*m4 = 31)
    (h0 : m0 ≤ n) (h1 : m1 ≤ n) (h2 : m2 ≤ n) (h3 : m3 ≤ n) (h4 : m4 ≤ n)
    (hn : 1 ≤ n) (b0 : m0 ≤ 31) (b1 : m1 ≤ 15) (b2 : m2 ≤ 7)
    (b3 : m3 ≤ 3) (b4 : m4 ≤ 1)
    (hlo : 3*n ≤ m0+m1+m2+m3+m4)
    (hhi : m0+m1+m2+m3+m4 ≤ 5*n) :
    (m0=1 ∧ m1=1 ∧ m2=1 ∧ m3=1 ∧ m4=1 ∧ n=1) ∨
    (m0=3 ∧ m1=2 ∧ m2=2 ∧ m3=2 ∧ m4=0 ∧ n=3) := by
  interval_cases m4 <;> interval_cases m3 <;> interval_cases m2 <;> omega

theorem incidence_eq_zero_of_weighted31 {F : Fam13} {v : Fin 13}
    (hsum : (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = 31)
    (hv : 5 ≤ v.val) :
    incidenceAt F v = 0 := by
  by_contra hz
  have hpos : 0 < incidenceAt F v := Nat.pos_of_ne_zero hz
  have htermle : incidenceAt F v * vertexWeight v ≤
      ∑ v : Fin 13, incidenceAt F v * vertexWeight v := by
    exact Finset.single_le_sum (f := fun i => incidenceAt F i * vertexWeight i) (fun i hi => Nat.zero_le _) (Finset.mem_univ v)
  have hpow : 32 ≤ vertexWeight v := by
    unfold vertexWeight
    have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hv
    norm_num at hp
    exact hp
  have hterm : 32 ≤ incidenceAt F v * vertexWeight v := by
    calc
      32 ≤ vertexWeight v := hpow
      _ = 1 * vertexWeight v := by omega
      _ ≤ incidenceAt F v * vertexWeight v := Nat.mul_le_mul_right _ hpos
  omega

theorem weighted_sum_eq_low_of_high_zero (F : Fam13)
    (hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0) :
    (∑ v : Fin 13, incidenceAt F v * vertexWeight v) =
      incidenceAt F ⟨0, by norm_num⟩ + 2 * incidenceAt F ⟨1, by norm_num⟩ +
        4 * incidenceAt F ⟨2, by norm_num⟩ + 8 * incidenceAt F ⟨3, by norm_num⟩ +
        16 * incidenceAt F ⟨4, by norm_num⟩ := by
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ, vertexWeight]
  have h5 := hhigh ⟨5, by norm_num⟩ (by norm_num)
  have h6 := hhigh ⟨6, by norm_num⟩ (by norm_num)
  have h7 := hhigh ⟨7, by norm_num⟩ (by norm_num)
  have h8 := hhigh ⟨8, by norm_num⟩ (by norm_num)
  have h9 := hhigh ⟨9, by norm_num⟩ (by norm_num)
  have h10 := hhigh ⟨10, by norm_num⟩ (by norm_num)
  have h11 := hhigh ⟨11, by norm_num⟩ (by norm_num)
  have h12 := hhigh ⟨12, by norm_num⟩ (by norm_num)
  rw [h5,h6,h7,h8,h9,h10,h11,h12]
  omega

theorem weighted_incidence_sum_eq_bucketCode (F : Fam13) :
    (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = bucketCode F := by
  calc
    (∑ v : Fin 13, incidenceAt F v * vertexWeight v)
        = ∑ v : Fin 13, ∑ a ∈ F, if v ∈ a then vertexWeight v else 0 := by
          apply Finset.sum_congr rfl
          intro v hv
          exact incidenceAt_weighted_eq_sum F v
    _ = ∑ a ∈ F, ∑ v : Fin 13, if v ∈ a then vertexWeight v else 0 := by
          exact Finset.sum_comm
    _ = bucketCode F := by
          unfold bucketCode
          apply Finset.sum_congr rfl
          intro a ha
          exact (line_weight_eq_indicator_sum a).symm

theorem incidence_profile_classification (F : Fam13)
    (hsize : SizeRange F) (hbucket : bucketCode F = 31) :
    let m0 := incidenceAt F ⟨0, by norm_num⟩
    let m1 := incidenceAt F ⟨1, by norm_num⟩
    let m2 := incidenceAt F ⟨2, by norm_num⟩
    let m3 := incidenceAt F ⟨3, by norm_num⟩
    let m4 := incidenceAt F ⟨4, by norm_num⟩
    (m0=1 ∧ m1=1 ∧ m2=1 ∧ m3=1 ∧ m4=1 ∧ F.card=1) ∨
    (m0=3 ∧ m1=2 ∧ m2=2 ∧ m3=2 ∧ m4=0 ∧ F.card=3) := by
  let m0 := incidenceAt F ⟨0, by norm_num⟩
  let m1 := incidenceAt F ⟨1, by norm_num⟩
  let m2 := incidenceAt F ⟨2, by norm_num⟩
  let m3 := incidenceAt F ⟨3, by norm_num⟩
  let m4 := incidenceAt F ⟨4, by norm_num⟩
  have hwsum : (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = 31 := by
    rw [weighted_incidence_sum_eq_bucketCode F]
    exact hbucket
  have hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0 := by
    intro v hv
    exact incidence_eq_zero_of_weighted31 hwsum hv
  have hw : m0 + 2*m1 + 4*m2 + 8*m3 + 16*m4 = 31 := by
    have h := weighted_sum_eq_low_of_high_zero F hhigh
    rw [hwsum] at h
    simpa [m0,m1,m2,m3,m4] using h.symm
  have hsuminc : (∑ v : Fin 13, incidenceAt F v) = ∑ a ∈ F, a.card :=
    incidence_sum_eq_line_card_sum F
  have hlowsum : m0+m1+m2+m3+m4 = ∑ a ∈ F, a.card := by
    have h := incidence_sum_eq_low_of_high_zero F hhigh
    rw [hsuminc] at h
    simpa [m0,m1,m2,m3,m4] using h.symm
  have hbounds := line_card_sum_bounds F hsize
  have hlo : 3*F.card ≤ m0+m1+m2+m3+m4 := by
    rw [hlowsum]
    exact hbounds.1
  have hhi : m0+m1+m2+m3+m4 ≤ 5*F.card := by
    rw [hlowsum]
    exact hbounds.2
  have hn : 1 ≤ F.card := by
    by_contra hz
    have hc0 : F.card = 0 := by omega
    have hF : F = ∅ := Finset.card_eq_zero.mp hc0
    have hb0 : bucketCode F = 0 := by simp [hF, bucketCode]
    omega
  have h0 : m0 ≤ F.card := by simpa [m0] using incidence_le_card F ⟨0, by norm_num⟩
  have h1 : m1 ≤ F.card := by simpa [m1] using incidence_le_card F ⟨1, by norm_num⟩
  have h2 : m2 ≤ F.card := by simpa [m2] using incidence_le_card F ⟨2, by norm_num⟩
  have h3 : m3 ≤ F.card := by simpa [m3] using incidence_le_card F ⟨3, by norm_num⟩
  have h4 : m4 ≤ F.card := by simpa [m4] using incidence_le_card F ⟨4, by norm_num⟩
  have b0 : m0 ≤ 31 := by omega
  have b1 : m1 ≤ 15 := by omega
  have b2 : m2 ≤ 7 := by omega
  have b3 : m3 ≤ 3 := by omega
  have b4 : m4 ≤ 1 := by omega
  exact incidence_arithmetic_cases m0 m1 m2 m3 m4 F.card hw h0 h1 h2 h3 h4 hn b0 b1 b2 b3 b4 hlo hhi



def bucket31Line : Finset (Fin 13) :=
  Finset.univ.filter fun v => v.val < 5

def bucket31Family : Fam13 := {bucket31Line}

theorem mem_of_singleton_incidence_eq_one {L : Finset (Fin 13)} {v : Fin 13}
    (h : incidenceAt {L} v = 1) : v ∈ L := by
  by_contra hv
  have h0 : incidenceAt {L} v = 0 := by
    simp [incidenceAt, hv]
  omega

theorem notmem_of_singleton_incidence_eq_zero {L : Finset (Fin 13)} {v : Fin 13}
    (h : incidenceAt {L} v = 0) : v ∉ L := by
  by_contra hv
  have hfil : ({L} : Fam13).filter (fun a => v ∈ a) = {L} := by
    rw [Finset.filter_eq_self]
    intro x hx
    simp at hx
    subst x
    exact hv
  have h1 : incidenceAt {L} v = 1 := by
    simp [incidenceAt, hfil]
  omega

theorem incidence_nonzero_le_one_of_all_zero_mem (F : Fam13)
    (hlin : LinearFamily F)
    (hall0 : ∀ a ∈ F, (0 : Fin 13) ∈ a)
    {v : Fin 13} (hv : v ≠ 0) :
    incidenceAt F v ≤ 1 := by
  unfold incidenceAt
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  have haF : a ∈ F := (Finset.mem_filter.mp ha).1
  have hbF : b ∈ F := (Finset.mem_filter.mp hb).1
  have hav : v ∈ a := (Finset.mem_filter.mp ha).2
  have hbv : v ∈ b := (Finset.mem_filter.mp hb).2
  have ha0 : (0 : Fin 13) ∈ a := hall0 a haF
  have hb0 : (0 : Fin 13) ∈ b := hall0 b hbF
  have hpair : ({0, v} : Finset (Fin 13)) ⊆ a ∩ b := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · simp [ha0, hb0]
    · simp [hav, hbv]
  have hcardpair : (({0, v} : Finset (Fin 13))).card = 2 := Finset.card_pair hv.symm
  have hlepair := Finset.card_le_card hpair
  have hlinab := hlin a haF b hbF hne
  omega

theorem eq_bucket31Family_of_profile_one (F : Fam13)
    (hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0)
    (h0 : incidenceAt F 0 = 1) (h1 : incidenceAt F 1 = 1)
    (h2 : incidenceAt F 2 = 1) (h3 : incidenceAt F 3 = 1)
    (h4 : incidenceAt F 4 = 1)
    (hc : F.card = 1) :
    F = bucket31Family := by
  rcases Finset.card_eq_one.mp hc with ⟨L, hL⟩
  subst F
  have hm0 : (0 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h0
  have hm1 : (1 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h1
  have hm2 : (2 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h2
  have hm3 : (3 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h3
  have hm4 : (4 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h4
  have hn5 : (5 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 5 (by norm_num))
  have hn6 : (6 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 6 (by norm_num))
  have hn7 : (7 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 7 (by norm_num))
  have hn8 : (8 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 8 (by norm_num))
  have hn9 : (9 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 9 (by norm_num))
  have hn10 : (10 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 10 (by norm_num))
  have hn11 : (11 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 11 (by norm_num))
  have hn12 : (12 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 12 (by norm_num))
  congr 1
  ext v
  fin_cases v <;> simp [bucket31Line, hm0, hm1, hm2, hm3, hm4,
    hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

theorem false_of_profile_three (F : Fam13)
    (hlin : LinearFamily F)
    (h0 : incidenceAt F 0 = 3) (h1 : incidenceAt F 1 = 2)
    (hc : F.card = 3) : False := by
  have h0card : incidenceAt F 0 = F.card := by omega
  have hall0 : ∀ a ∈ F, (0 : Fin 13) ∈ a := by
    unfold incidenceAt at h0card
    exact Finset.card_filter_eq_iff.mp h0card
  have hle1 : incidenceAt F 1 ≤ 1 := by
    apply incidence_nonzero_le_one_of_all_zero_mem F hlin hall0
    norm_num
  omega



theorem bucket31_family_unique (F : Fam13)
    (hvalid : ValidBigline F) (hbucket : bucketCode F = 31) :
    F = bucket31Family := by
  have hclass := incidence_profile_classification F hvalid.1 hbucket
  rcases hclass with hcase | hcase
  · rcases hcase with ⟨h0, h1, h2, h3, h4, hc⟩
    have hwsum : (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = 31 := by
      rw [weighted_incidence_sum_eq_bucketCode F]
      exact hbucket
    have hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0 := by
      intro v hv
      exact incidence_eq_zero_of_weighted31 hwsum hv
    exact eq_bucket31Family_of_profile_one F hhigh h0 h1 h2 h3 h4 hc
  · rcases hcase with ⟨h0, h1, h2, h3, h4, hc⟩
    exact False.elim (false_of_profile_three F hvalid.2.1 h0 h1 hc)

end L3Bucket31Coverage

namespace BitplaneBucket31Semantic

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality
open BitplaneScanLogic BitplaneLaneGeometry BitplaneLaneVaryingPerm BitplaneFamilySetEquality
open BitplaneBucket31Compute BitplaneLaneVaryingReference BitplaneLaneVaryingPerm MaskReferenceBridge PermutationNoOmission PermutationAction BiglineFamilyBasic SizeInterScanSemantics SizeInterMaximality
open L3Bucket31Coverage Finset E19Atomic E19AtomicMask

def b31Fam : Finset (Finset (Fin 13)) := {bucket31Line}

theorem mask31_testBit_lt5 (v : Fin 13) :
    (31 : Nat).testBit v.val = decide (v.val < 5) := by
  fin_cases v <;> decide

theorem laneLine_b31ParentPlanes {width lane : Nat} (hl : lane < width) :
    laneLine (b31ParentPlanes width) lane = bucket31Line := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  ext v
  simp [b31ParentPlanes, constVertexPlanes, laneLine, bucket31Line, laneBit, mask31_testBit_lt5]
  by_cases hv : v.val < 5
  · simp [hv]
    exact laneBit_fullMask hl
  · simp [hv]



theorem card_eq5_and_inter_le1_of_b31CandidateScanPlane
    {width lane : Nat} (hl : lane < width) (cv : List Nat)
    (hscan : laneBit (b31CandidateScanPlane width cv) lane = true) :
    (laneLine cv lane).card = 5 ∧
      ((laneLine cv lane) ∩ bucket31Line).card ≤ 1 := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  have h0 := hscan
  unfold b31CandidateScanPlane at h0
  rw [laneBit_land, Bool.and_eq_true] at h0
  have hsizebit := h0.1
  have hinterbit := h0.2
  have hsize : (laneLine cv lane).card = 5 := by
    rw [eq4_correct hl, cardVecOfPlanes_correct,
      val4_constVec4 hl (by omega : 5 < 16)] at hsizebit
    exact of_decide_eq_true hsizebit
  have hinter : ((laneLine cv lane) ∩ bucket31Line).card ≤ 1 := by
    unfold le1Plane at hinterbit
    rw [laneBit_bn hf] at hinterbit
    have hgtfalse : laneBit (gt4 (fullMask width)
        (count4 (overlapPlanes (b31ParentPlanes width) cv)) (constVec4 width 1)) lane = false := by
      cases hb : laneBit (gt4 (fullMask width)
        (count4 (overlapPlanes (b31ParentPlanes width) cv)) (constVec4 width 1)) lane
      · rfl
      · rw [hb] at hinterbit
        contradiction
    have hgt := gt4_correct hl (count4 (overlapPlanes (b31ParentPlanes width) cv))
      (constVec4 width 1)
    rw [hgt] at hgtfalse
    have hlen : (overlapPlanes (b31ParentPlanes width) cv).length ≤ 15 := by
      simp [overlapPlanes]
    have hcnt : val4 (count4 (overlapPlanes (b31ParentPlanes width) cv)) lane =
        countVal (overlapPlanes (b31ParentPlanes width) cv) lane :=
      count4_correct_of_length_le_15 _ lane hlen
    rw [hcnt, val4_constVec4 hl (by omega : 1 < 16)] at hgtfalse
    have hcard := countVal_overlapPlanes_eq_card_inter (b31ParentPlanes width) cv lane
    rw [hcard] at hgtfalse
    have hparent := laneLine_b31ParentPlanes hl
    have hswap : (laneLine (b31ParentPlanes width) lane ∩ laneLine cv lane) =
        (laneLine cv lane ∩ bucket31Line) := by
      rw [Finset.inter_comm, hparent]
    rw [hswap] at hgtfalse
    have hnot : ¬ ((laneLine cv lane ∩ bucket31Line).card > 1) :=
      of_decide_eq_false hgtfalse
    omega
  exact ⟨hsize, hinter⟩


theorem b31CandidateScanPlane_lane_of_card5_inter
    {width lane : Nat} (hl : lane < width) (cv : List Nat)
    (hcard : (laneLine cv lane).card = 5)
    (hinter : ((laneLine cv lane) ∩ bucket31Line).card ≤ 1) :
    laneBit (b31CandidateScanPlane width cv) lane = true := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold b31CandidateScanPlane
  rw [laneBit_land, Bool.and_eq_true]
  constructor
  · rw [eq4_correct hl, cardVecOfPlanes_correct,
      val4_constVec4 hl (by omega : 5 < 16)]
    simp [hcard]
  · unfold le1Plane
    rw [laneBit_bn hf]
    have hlen : (overlapPlanes (b31ParentPlanes width) cv).length ≤ 15 := by
      simp [overlapPlanes]
    have hcnt : val4 (count4 (overlapPlanes (b31ParentPlanes width) cv)) lane =
        countVal (overlapPlanes (b31ParentPlanes width) cv) lane :=
      count4_correct_of_length_le_15 _ lane hlen
    have hswap : (laneLine (b31ParentPlanes width) lane ∩ laneLine cv lane) =
        (laneLine cv lane ∩ bucket31Line) := by
      rw [Finset.inter_comm, laneLine_b31ParentPlanes hl]
    have hnotgt : ¬ ((laneLine (b31ParentPlanes width) lane ∩ laneLine cv lane).card > 1) := by
      rw [hswap]
      omega
    rw [gt4_correct hl, hcnt, val4_constVec4 hl (by omega : 1 < 16),
      countVal_overlapPlanes_eq_card_inter]
    simp [hnotgt]


theorem scanInsertionOK_bucket31_of_card5_inter
    (x : Finset (Fin 13))
    (hcard : x.card = 5) (hinter : (x ∩ bucket31Line).card ≤ 1) :
    ScanInsertionOK b31Fam x := by
  have hpcard : bucket31Line.card = 5 := by
    decide +kernel
  have hcostx : lineCost x = 9 := by
    unfold lineCost
    rw [hcard]
  have hcostp : lineCost bucket31Line = 9 := by
    unfold lineCost
    rw [hpcard]
  have hxnot : x ∉ b31Fam := by
    intro hx
    have hxeq : x = bucket31Line := by
      simpa [b31Fam] using hx
    subst x
    rw [Finset.inter_self] at hinter
    omega
  refine {
    notMem := hxnot
    sizeOk := by omega
    pairLegal := by
      intro m hm
      have hmEq : m = bucket31Line := by
        simpa [b31Fam] using hm
      subst m
      exact hinter
    costOk := by
      have hfam : familyCost b31Fam = 9 := by
        simp [familyCost, b31Fam, hcostp]
      rw [hcostx, hfam]
      omega
    sizeMax := by
      intro m hm
      have hmEq : m = bucket31Line := by
        simpa [b31Fam] using hm
      subst m
      omega
    tiedPass := by
      intro m hm hcardm
      have hmEq : m = bucket31Line := by
        simpa [b31Fam] using hm
      subst m
      have hxne : x ≠ bucket31Line := by
        intro h
        exact hxnot (by rw [h]; simp [b31Fam])
      have hleft : interCount b31Fam x =
          (if Intersects bucket31Line x then 1 else 0) := by
        unfold interCount
        simp only [b31Fam, Finset.sum_singleton]
        have hpne : bucket31Line ≠ x := Ne.symm hxne
        by_cases hi : Intersects bucket31Line x
        · simp [hpne, hi]
        · simp [hi]
      have hright : interCount b31Fam bucket31Line = 0 := by
        unfold interCount
        simp only [b31Fam, Finset.sum_singleton]
        simp
      rw [hleft, hright]
      by_cases hi : Intersects bucket31Line x <;> simp [hi]
  }



theorem laneLine_constVertexPlanes {width lane mask : Nat} (hl : lane < width) :
    laneLine (constVertexPlanes width mask) lane = decode 13 mask := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  ext v
  simp [constVertexPlanes, laneLine, decode, laneBit]
  by_cases hb : mask.testBit v.val
  · simp [hb]
    exact laneBit_fullMask hl
  · simp [hb]


theorem laneBit_selectPlane {width lane sel yes no : Nat} (hl : lane < width) :
    laneBit (selectPlane (fullMask width) sel yes no) lane =
      (if laneBit sel lane then laneBit yes lane else laneBit no lane) := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold selectPlane
  rw [laneBit_lor, laneBit_land, laneBit_land, laneBit_bn hf]
  cases hs : laneBit sel lane <;> cases hy : laneBit yes lane <;> cases hn : laneBit no lane <;> simp [hs, hy, hn]



theorem laneLine_selectVertexPlanes {width lane : Nat} (hl : lane < width)
    (sel : Nat) (yes no : List Nat) :
    laneLine (selectVertexPlanes (fullMask width) sel yes no) lane =
      (if laneBit sel lane then laneLine yes lane else laneLine no lane) := by
  ext v
  rw [mem_laneLine]
  have hg : (selectVertexPlanes (fullMask width) sel yes no).getD v.val 0 =
      selectPlane (fullMask width) sel (yes.getD v.val 0) (no.getD v.val 0) := by
    unfold selectVertexPlanes
    simpa using List.getD_map (List.range 13) 0 (fun z =>
      selectPlane (fullMask width) sel (yes.getD z 0) (no.getD z 0))
  rw [hg, laneBit_selectPlane hl]
  cases hs : laneBit sel lane
  · simp [hs, mem_laneLine]
  · simp [hs, mem_laneLine]



theorem b31TargetFamily_eq_child_rows {width lane : Nat} (hl : lane < width) (sel : Nat) :
    ((b31TargetPlanes width sel).map fun lv => laneLine lv lane).toFinset =
      (if laneBit sel lane then
        (([31, 992] : List Nat).map fun m => decode 13 m).toFinset
      else
        (([31, 481] : List Nat).map fun m => decode 13 m).toFinset) := by
  cases hs : laneBit sel lane
  · simp [b31TargetPlanes, hs, laneLine_selectVertexPlanes hl,
      laneLine_constVertexPlanes hl]
  · simp [b31TargetPlanes, hs, laneLine_selectVertexPlanes hl,
      laneLine_constVertexPlanes hl]



theorem scanInsertionOK_of_b31CandidateScanPlane_lane
    {width lane : Nat} (hl : lane < width) (cv : List Nat)
    (hscan : laneBit (b31CandidateScanPlane width cv) lane = true) :
    ScanInsertionOK b31Fam (laneLine cv lane) := by
  rcases card_eq5_and_inter_le1_of_b31CandidateScanPlane hl cv hscan with ⟨hcard, hinter⟩
  exact scanInsertionOK_bucket31_of_card5_inter _ hcard hinter


theorem certOrbit_of_laneVaryingUnorderedReference
    (Certified : Finset (Finset (Fin 13)) → Prop)
    {width lane : Nat} (hl : lane < width)
    (queryRows targetRows : List (List Nat)) (pdigs : List (List Nat))
    (hlenpdigs : pdigs.length = 13)
    (hpermvalid : laneBit (permValidPlane (fullMask width) pdigs) lane = true)
    (hseteq : laneBit (familySetEqPlane (fullMask width)
      (muxRowsPlanes (fullMask width) queryRows pdigs) targetRows) lane = true)
    (hrep : Certified ((targetRows.map fun lv => laneLine lv lane).toFinset)) :
    CertOrbit Certified ((queryRows.map fun lv => laneLine lv lane).toFinset) := by
  rcases exists_equiv_of_permValidPlane hl hlenpdigs hpermvalid with ⟨e, he⟩
  have hrow : ∀ lv ∈ queryRows,
      laneLine (muxRowPlanes (fullMask width) lv pdigs) lane =
        (laneLine lv lane).map e.symm.toEmbedding := by
    intro lv hlv
    exact laneLine_muxRowPlanes_eq_perm_symm_of_digitEquiv hl lv hlenpdigs hpermvalid e he
  have hperm := permFamily_symm_maskFamily_muxRows e queryRows pdigs hrow
  rw [maskFamily_masksAtPlanes, maskFamily_masksAtPlanes] at hperm
  have hset := laneLines_toFinset_eq_of_laneBit_familySetEqPlane hl hseteq
  have hmap : permFamily e.symm ((queryRows.map fun lv => laneLine lv lane).toFinset) =
      ((targetRows.map fun lv => laneLine lv lane).toFinset) := by
    rw [hperm, hset]
  exact certOrbit_of_referenceEdge Certified e.symm hrep hmap



theorem queryFamily_b31_eq_insert {width lane : Nat} (hl : lane < width) (cv : List Nat) :
    (([b31ParentPlanes width, cv].map fun lv => laneLine lv lane).toFinset) =
      insert (laneLine cv lane) b31Fam := by
  ext y
  have hp := laneLine_b31ParentPlanes hl
  simp [b31Fam, hp]
  exact or_comm


theorem scan_and_certOrbit_insert_of_b31PlaneCheck_lane
    (Certified : Finset (Finset (Fin 13)) → Prop)
    {width lane : Nat} (hl : lane < width)
    (active : Nat) (cv : List Nat) (pdigs : List (List Nat)) (childB : Nat)
    (hlenpdigs : pdigs.length = 13)
    (hrepA : Certified ((([31, 481] : List Nat).map fun m => decode 13 m).toFinset))
    (hrepB : Certified ((([31, 992] : List Nat).map fun m => decode 13 m).toFinset))
    (hcheck : laneBit (b31PlaneCheck width active cv pdigs childB) lane = true) :
    ScanInsertionOK b31Fam (laneLine cv lane) ∧
      CertOrbit Certified (insert (laneLine cv lane) b31Fam) := by
  have h0 := hcheck
  unfold b31PlaneCheck at h0
  rw [laneBit_land, Bool.and_eq_true] at h0
  rcases h0 with ⟨hleft, hactive⟩
  rw [laneBit_land, Bool.and_eq_true] at hleft
  rcases hleft with ⟨hleft2, hfam⟩
  rw [laneBit_land, Bool.and_eq_true] at hleft2
  rcases hleft2 with ⟨hscan, hperm⟩
  have hscanok := scanInsertionOK_of_b31CandidateScanPlane_lane hl cv hscan
  have htargetcert : Certified (((b31TargetPlanes width childB).map fun lv => laneLine lv lane).toFinset) := by
    have ht := b31TargetFamily_eq_child_rows hl childB
    cases hs : laneBit childB lane
    · rw [ht]
      simp [hs]
      exact hrepA
    · rw [ht]
      simp [hs]
      exact hrepB
  have hc := certOrbit_of_laneVaryingUnorderedReference Certified hl
    [b31ParentPlanes width, cv] (b31TargetPlanes width childB) pdigs
    hlenpdigs hperm hfam htargetcert
  rw [queryFamily_b31_eq_insert hl cv] at hc
  exact ⟨hscanok, hc⟩




def extractBit13 (lv : List Nat) (lane v : Nat) : Nat :=
  if laneBit (lv.getD v 0) lane then 1 <<< v else 0


def extractMask13 (lv : List Nat) (lane : Nat) : Nat :=
  extractBit13 lv lane 0 |||
    (extractBit13 lv lane 1 |||
      (extractBit13 lv lane 2 |||
        (extractBit13 lv lane 3 |||
          (extractBit13 lv lane 4 |||
            (extractBit13 lv lane 5 |||
              (extractBit13 lv lane 6 |||
                (extractBit13 lv lane 7 |||
                  (extractBit13 lv lane 8 |||
                    (extractBit13 lv lane 9 |||
                      (extractBit13 lv lane 10 |||
                        (extractBit13 lv lane 11 |||
                          extractBit13 lv lane 12)))))))))))

theorem laneBit_extractBit13 (lv : List Nat) (lane v j : Nat) :
    laneBit (extractBit13 lv lane v) j =
      (laneBit (lv.getD v 0) lane && decide (v = j)) := by
  unfold extractBit13
  cases h : laneBit (lv.getD v 0) lane
  · simp [laneBit]
  · simp [laneBit, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem laneBit_extractMask13 (lv : List Nat) (lane v : Nat) (hv : v < 13) :
    laneBit (extractMask13 lv lane) v = laneBit (lv.getD v 0) lane := by
  unfold extractMask13
  interval_cases v <;> simp [laneBit_lor, laneBit_extractBit13]

theorem extractBit13_lt_8192 (lv : List Nat) (lane v : Nat) (hv : v < 13) :
    extractBit13 lv lane v < 2 ^ 13 := by
  unfold extractBit13
  cases h : laneBit (lv.getD v 0) lane
  · simp
  · simp [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hv

theorem extractMask13_lt_8192 (lv : List Nat) (lane : Nat) :
    extractMask13 lv lane < 2 ^ 13 := by
  unfold extractMask13
  exact Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 0 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 1 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 2 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 3 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 4 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 5 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 6 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 7 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 8 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 9 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 10 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 11 (by decide))
      (extractBit13_lt_8192 lv lane 12 (by decide)))))))))))))

theorem extractMask13_high_testBit_false (lv : List Nat) (lane j : Nat) (hj : 13 ≤ j) :
    (extractMask13 lv lane).testBit j = false := by
  have hsmall : extractMask13 lv lane < 2 ^ j :=
    (extractMask13_lt_8192 lv lane).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  exact Nat.testBit_lt_two_pow hsmall

theorem encode_laneLine_eq_extractMask13 (lv : List Nat) (lane : Nat) :
    encode (laneLine lv lane) = extractMask13 lv lane := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 13
  · rw [Bool.eq_iff_iff]
    rw [testBit_encode (laneLine lv lane) ⟨j, hj⟩]
    have hx := laneBit_extractMask13 lv lane j hj
    rw [laneBit] at hx
    rw [hx]
    exact mem_laneLine lv lane ⟨j, hj⟩
  · have hjge : 13 ≤ j := Nat.le_of_not_lt hj
    have hsmall : encode (laneLine lv lane) < 2 ^ j :=
      (encode_lt _).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hjge)
    rw [Nat.testBit_lt_two_pow hsmall, extractMask13_high_testBit_false lv lane j hjge]

theorem laneLine_eq_decode_extractMask13 (lv : List Nat) (lane : Nat) :
    laneLine lv lane = decode 13 (extractMask13 lv lane) := by
  calc
    laneLine lv lane = decode 13 (encode (laneLine lv lane)) := (decode_encode _).symm
    _ = decode 13 (extractMask13 lv lane) := by rw [encode_laneLine_eq_extractMask13]


end BitplaneBucket31Semantic

namespace BitplaneCounterPlanes

open BitplaneCount4 BitplaneCompare4

def counterPlane : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v =>
      if v = n then
        fullMask (2^n) <<< (2^n)
      else if v < n then
        let p := counterPlane n v
        p ||| (p <<< (2^n))
      else
        0

theorem testBit_fullMask_false {width lane : Nat} (h : width ≤ lane) :
    (fullMask width).testBit lane = false := by
  unfold fullMask
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp [Nat.not_lt_of_le h]

theorem counterPlane_high_false : ∀ n v lane,
    2^n ≤ lane → (counterPlane n v).testBit lane = false := by
  intro n
  induction n with
  | zero =>
      intro v lane hl
      simp [counterPlane]
  | succ n ih =>
      intro v lane hl
      change (if v = n then
        fullMask (2^n) <<< (2^n)
      else if v < n then
        let p := counterPlane n v
        p ||| (p <<< (2^n))
      else
        0 : Nat).testBit lane = false
      by_cases hvn : v = n
      · subst v
        rw [if_pos rfl, Nat.testBit_shiftLeft]
        have hhalf : 2^n ≤ lane := by
          have hp : 2^n ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        have hbase : 2^n ≤ lane - 2^n := by omega
        have hf : (fullMask (2^n)).testBit (lane - 2^n) = false :=
          testBit_fullMask_false hbase
        simp [hhalf, hf]
      · by_cases hlt : v < n
        · rw [if_neg hvn, if_pos hlt]
          rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
          have hhalf : 2^n ≤ lane := by
            have hp : 2^n ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          have hdirect : (counterPlane n v).testBit lane = false := ih v lane hhalf
          have hshiftbase : (counterPlane n v).testBit (lane - 2^n) = false := ih v (lane - 2^n) (by omega)
          simp [hhalf, hdirect, hshiftbase]
        · rw [if_neg hvn, if_neg hlt]
          simp

theorem laneBit_counterPlane_eq_testBit : ∀ n v lane,
    v < n → lane < 2^n →
    laneBit (counterPlane n v) lane = lane.testBit v := by
  intro n
  induction n with
  | zero =>
      intro v lane hv hl
      omega
  | succ n ih =>
      intro v lane hv hl
      change laneBit (if v = n then
        fullMask (2^n) <<< (2^n)
      else if v < n then
        let p := counterPlane n v
        p ||| (p <<< (2^n))
      else
        0 : Nat) lane = lane.testBit v
      by_cases hvn : v = n
      · subst v
        rw [if_pos rfl]
        unfold laneBit
        rw [Nat.testBit_shiftLeft]
        by_cases hge : lane ≥ 2^n
        · have hlow : lane - 2^n < 2^n := by
            have hp : 2^(n+1) = 2^n + 2^n := by
              rw [Nat.pow_succ]
              omega
            omega
          have hf : (fullMask (2^n)).testBit (lane - 2^n) = true := by
            unfold fullMask
            rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
            simp [hlow]
          have ht : lane.testBit n = true := by
            apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hge
            exact hl
          simp [hge, hf, ht]
        · have hltlane : lane < 2^n := by omega
          have ht : lane.testBit n = false := Nat.testBit_lt_two_pow hltlane
          simp [hge, ht]
      · have hlt : v < n := by omega
        rw [if_neg hvn, if_pos hlt]
        unfold laneBit
        rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
        by_cases hge : lane ≥ 2^n
        · have hlow : lane - 2^n < 2^n := by
            have hp : 2^(n+1) = 2^n + 2^n := by
              rw [Nat.pow_succ]
              omega
            omega
          have hih := ih v (lane - 2^n) hlt hlow
          change (counterPlane n v).testBit (lane - 2^n) = (lane - 2^n).testBit v at hih
          have hhighfalse : (counterPlane n v).testBit lane = false :=
            counterPlane_high_false n v lane (by omega)
          have hdecomp : lane = 2^n + (lane - 2^n) := by omega
          have hbit : lane.testBit v = (lane - 2^n).testBit v := by
            conv_lhs => rw [hdecomp]
            exact Nat.testBit_two_pow_add_gt hlt (lane - 2^n)
          simp [hge, hhighfalse, hbit, hih]
        · have hltlane : lane < 2^n := by omega
          have hih := ih v lane hlt hltlane
          change (counterPlane n v).testBit lane = lane.testBit v at hih
          simp [hge, hih]

end BitplaneCounterPlanes

open Finset E19AtomicMask

namespace B31PositiveCompleteness

def b31PositiveMasks : List Nat := [481,482,484,488,496,737,738,740,744,752,865,866,868,872,880,929,930,932,936,944,961,962,964,968,976,992,1249,1250,1252,1256,1264,1377,1378,1380,1384,1392,1441,1442,1444,1448,1456,1473,1474,1476,1480,1488,1504,1633,1634,1636,1640,1648,1697,1698,1700,1704,1712,1729,1730,1732,1736,1744,1760,1825,1826,1828,1832,1840,1857,1858,1860,1864,1872,1888,1921,1922,1924,1928,1936,1952,1984,2273,2274,2276,2280,2288,2401,2402,2404,2408,2416,2465,2466,2468,2472,2480,2497,2498,2500,2504,2512,2528,2657,2658,2660,2664,2672,2721,2722,2724,2728,2736,2753,2754,2756,2760,2768,2784,2849,2850,2852,2856,2864,2881,2882,2884,2888,2896,2912,2945,2946,2948,2952,2960,2976,3008,3169,3170,3172,3176,3184,3233,3234,3236,3240,3248,3265,3266,3268,3272,3280,3296,3361,3362,3364,3368,3376,3393,3394,3396,3400,3408,3424,3457,3458,3460,3464,3472,3488,3520,3617,3618,3620,3624,3632,3649,3650,3652,3656,3664,3680,3713,3714,3716,3720,3728,3744,3776,3841,3842,3844,3848,3856,3872,3904,3968,4321,4322,4324,4328,4336,4449,4450,4452,4456,4464,4513,4514,4516,4520,4528,4545,4546,4548,4552,4560,4576,4705,4706,4708,4712,4720,4769,4770,4772,4776,4784,4801,4802,4804,4808,4816,4832,4897,4898,4900,4904,4912,4929,4930,4932,4936,4944,4960,4993,4994,4996,5000,5008,5024,5056,5217,5218,5220,5224,5232,5281,5282,5284,5288,5296,5313,5314,5316,5320,5328,5344,5409,5410,5412,5416,5424,5441,5442,5444,5448,5456,5472,5505,5506,5508,5512,5520,5536,5568,5665,5666,5668,5672,5680,5697,5698,5700,5704,5712,5728,5761,5762,5764,5768,5776,5792,5824,5889,5890,5892,5896,5904,5920,5952,6016,6241,6242,6244,6248,6256,6305,6306,6308,6312,6320,6337,6338,6340,6344,6352,6368,6433,6434,6436,6440,6448,6465,6466,6468,6472,6480,6496,6529,6530,6532,6536,6544,6560,6592,6689,6690,6692,6696,6704,6721,6722,6724,6728,6736,6752,6785,6786,6788,6792,6800,6816,6848,6913,6914,6916,6920,6928,6944,6976,7040,7201,7202,7204,7208,7216,7233,7234,7236,7240,7248,7264,7297,7298,7300,7304,7312,7328,7360,7425,7426,7428,7432,7440,7456,7488,7552,7681,7682,7684,7688,7696,7712,7744,7808,7936]



def positivePlaneOfMasks : List Nat → Nat
  | [] => 0
  | m :: ms => (1 <<< m) ||| positivePlaneOfMasks ms

theorem testBit_positivePlaneOfMasks_iff_mem (ms : List Nat) (lane : Nat) :
    (positivePlaneOfMasks ms).testBit lane = true ↔ lane ∈ ms := by
  induction ms with
  | nil => simp [positivePlaneOfMasks]
  | cons m ms ih =>
      simp [positivePlaneOfMasks, Nat.testBit_lor, ih]
      constructor
      · intro h
        rcases h with h | h
        · have hz : lane - m = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h.2
          have hm : lane = m := by omega
          exact Or.inl hm
        · exact Or.inr h
      · intro h
        rcases h with rfl | h
        · exact Or.inl ⟨Nat.le_refl lane, by
              have hz : lane - lane = 0 := by omega
              rw [hz]
              exact Nat.testBit_one_zero⟩
        · exact Or.inr h

def b31PositivePlane : Nat := positivePlaneOfMasks b31PositiveMasks

end B31PositiveCompleteness

namespace B31PositiveCompleteness

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality BitplaneLaneGeometry BitplaneScanLogic
open BitplaneBucket31Compute BitplaneBucket31Semantic BitplaneCounterPlanes
open B31PositiveCompleteness E19AtomicMask L3Bucket31Coverage

def b31CounterPlanes : List Nat :=
  (List.range 13).map fun v => counterPlane 13 v

theorem getD_b31CounterPlanes (v : Nat) (hv : v < 13) :
    b31CounterPlanes.getD v 0 = counterPlane 13 v := by
  simp [b31CounterPlanes, List.getD_map, hv]

theorem extractMask13_b31CounterPlanes_eq_lane (lane : Nat) (hl : lane < 8192) :
    extractMask13 b31CounterPlanes lane = lane := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 13
  · change laneBit (extractMask13 b31CounterPlanes lane) j = lane.testBit j
    rw [laneBit_extractMask13 b31CounterPlanes lane j hj]
    rw [getD_b31CounterPlanes j hj]
    exact laneBit_counterPlane_eq_testBit 13 j lane hj hl
  · have hjge : 13 ≤ j := Nat.le_of_not_lt hj
    have h13 : lane < 2^13 := by
      norm_num at hl ⊢
      exact hl
    have hsmall : lane < 2^j :=
      lt_of_lt_of_le h13 (Nat.pow_le_pow_right (by decide : 0 < 2) hjge)
    rw [extractMask13_high_testBit_false b31CounterPlanes lane j hjge,
      Nat.testBit_lt_two_pow hsmall]

theorem laneLine_b31CounterPlanes_eq_decode (lane : Nat) (hl : lane < 8192) :
    laneLine b31CounterPlanes lane = decode 13 lane := by
  calc
    laneLine b31CounterPlanes lane = decode 13 (extractMask13 b31CounterPlanes lane) :=
      laneLine_eq_decode_extractMask13 b31CounterPlanes lane
    _ = decode 13 lane := by rw [extractMask13_b31CounterPlanes_eq_lane lane hl]

def b31PositiveCoveragePlane : Nat :=
  b31CandidateScanPlane 8192 b31CounterPlanes &&&
    bn (fullMask 8192) b31PositivePlane

theorem b31PositiveCoveragePlane_zero :
    b31PositiveCoveragePlane = 0 := by
  decide +kernel

theorem b31PositivePlane_bit_of_scan_lane {lane : Nat} (hl : lane < 8192)
    (hscan : laneBit (b31CandidateScanPlane 8192 b31CounterPlanes) lane = true) :
    b31PositivePlane.testBit lane = true := by
  have hf : laneBit (fullMask 8192) lane = true := laneBit_fullMask hl
  have hzbit : laneBit b31PositiveCoveragePlane lane = false :=
    laneBit_false_of_eq_zero _ lane b31PositiveCoveragePlane_zero
  unfold b31PositiveCoveragePlane at hzbit
  rw [laneBit_land] at hzbit
  cases hp : b31PositivePlane.testBit lane
  · have hbn : laneBit (bn (fullMask 8192) b31PositivePlane) lane = true := by
      rw [laneBit_bn hf]
      simp [laneBit, hp]
    rw [hscan, hbn] at hzbit
    contradiction
  · rfl

theorem b31_positive_mask_mem_of_card_inter (x : Finset (Fin 13))
    (hcard : x.card = 5) (hinter : (x ∩ decode 13 31).card ≤ 1) :
    encode x ∈ b31PositiveMasks := by
  let m := encode x
  have hm : m < 8192 := by
    change encode x < 8192
    exact encode_lt x
  have hline31 : bucket31Line = decode 13 31 := by
    decide +kernel
  have hinterB : (x ∩ bucket31Line).card ≤ 1 := by
    rw [hline31]
    exact hinter
  have hlane : laneLine b31CounterPlanes m = x := by
    change laneLine b31CounterPlanes m = x
    rw [laneLine_b31CounterPlanes_eq_decode m hm]
    exact decode_encode x
  have hcardlane : (laneLine b31CounterPlanes m).card = 5 := by
    rw [hlane]
    exact hcard
  have hinterlane : ((laneLine b31CounterPlanes m) ∩ bucket31Line).card ≤ 1 := by
    rw [hlane]
    exact hinterB
  have hscan := b31CandidateScanPlane_lane_of_card5_inter hm b31CounterPlanes hcardlane hinterlane
  have hbit := b31PositivePlane_bit_of_scan_lane hm hscan
  change encode x ∈ b31PositiveMasks
  exact (testBit_positivePlaneOfMasks_iff_mem b31PositiveMasks (encode x)).mp hbit



end B31PositiveCompleteness

namespace B31RawPlane512

open BitplaneBucket31Compute

def activeMask : Nat := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def candPlanes : List Nat := [0x2020410808104204108210808104204108210810420842084210102084082104210208410841084204108210821084108421, 0x4040821010208408210421010208408210421020841084108420204108104208420410821082108408210421042108210842, 0x8081042020410810420842020410810420842041082108210840408210208410840821042104210810420842084210421084, 0x10102084040821020841084040821020841084082104210421080810420410821081042084208421020841084108420842108, 0x20204108081042041082108081042041082108104208420842101020840821042102084108410842041082108210841084210, 0x4040820f902083e820fc1ff902083e820fc1ffa083f07ff07fff204107d041f83ff4107e0ffe0fffe820fc1ffc1fffe0fffff, 0x808103f02040fc103f07e0fa040fc103f07e0fc0fc1f83ff83ff4081f8207e0fc1f81f83f07ff07ff03f07e0ffe0ffff07fff, 0x10101fc00407f001fc007ff0407f001fc007ff07f001ffc1ffc1f80fe003f800ffe0fe003ff83ff83ffc007ff07ff07fff83ff, 0x201fe00007f80001ffff80007f80001ffff80007fffe0001fffe0ff00003ffff0000ffffc0003fffc1ffff80007fff83fffc1f, 0x3fe0000007fffffe000000007fffffe000000007fffffffe00000ffffffc00000000ffffffffc00001ffffffff800003ffffe0, 0x3ffffffff8000000000000007ffffffffffffff80000000000000fffffffffffffff00000000000001fffffffffffffc000000, 0x3fffffffffffffffffffffff80000000000000000000000000000ffffffffffffffffffffffffffffe00000000000000000000, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000]
def childBPlane : Nat := 0x3c1c1820070608018200400070608018200400060801000100000e0c100304008000c100200020000182004000400002000000
def permDigitPlanes : List (List Nat) := [[0x141428a5050a29428a514a5050a29428a514a50a29452945294a0a14528514a294a14528a528a529428a514a514a528a5294a, 0x181830c6060c31830c618c6060c31830c618c60c31863186318c0c18630618c318c18630c630c631830c618c618c630c6318c, 0x20204108081042041082108081042041082108104208420842101020840821042102084108410842041082108210841084210, 0x0], [0x3c3c38610f0e18438610c210f0e18438610c210e1843084308421e1c30870c218421c30861086108438610c210c21086108421, 0x0, 0x0, 0x0], [0x383871ce0e1c73871ce39ce0e1c73871ce39ce1c738e738e739c1c38e70e39c739c38e71ce71ce73871ce39ce39ce71ce739c, 0x3c7c78e31f1e38c78e31c631f1e38c78e31c631e38c718c718c63e3c718f1c638c63c718e318e318c78e31c631c6318e318c63, 0x0, 0x0], [0x3cfcf9e73f3e79cf9e73ce73f3e79cf9e73ce73e79cf39cf39ce7e7cf39f3ce79ce7cf39e739e739cf9e73ce73ce739e739ce7, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x0, 0x0], [0x20204108081042041082108081042041082108104208420842101020840821042102084108410842041082108210841084210, 0x20204108081042041082108081042041082108104208420842101020840821042102084108410842041082108210841084210, 0x3dfdfbef7f7efbdfbef7def7f7efbdfbef7def7efbdf7bdf7bdefefdf7bf7defbdefdf7bef7bef7bdfbef7def7def7bef7bdef, 0x0], [0x17f40fe0fd03f83efe0fc1ffd03f83efe0fc1ffbf83f07ff07fffa07f07dfc1f83ff7f07e0ffe0fffefe0fc1ffc1fffe0fffff, 0x181817df0605f7c17df03e00605f7c17df03e005f7c0f800f8000c0bef82fbe07c00bef81f001f00017df03e003e0001f00000, 0x1c1c1fffff07fffffffffffff07ffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffffffffffffffff, 0x23e3e00000f80000000000000f8000000000000000000000000001f00000000000000000000000000000000000000000000000], [0x3c00180000fff7ff80003ff00fff7ff80003ff060000ffc0ffc001ffefff00007fe0c0001ff81ff80180003ff03ff001ff8000, 0x3e3fffff806080182007fff806080182007fffe0801fffffffff00c10030400ffffc1003fffffffff82007fffffffffffffff, 0x18200006080182007fff806080182007fffe0801fffffffff00c10030400ffffc1003fffffffff82007fffffffffffffff, 0x3fffe7dffff9f7fe7dff80007f9f7fe7dff80001f7fe000000000ff3effcfbff00003effc0000000007dff8000000000000000], [0x3e3e7dffffffffe7dfffffff060800000040001f7ffffff0001fe0c1000000080003effffffe0003e7dffffffc0007e0003ff, 0x3ffffffff8f9f7fe7dffffff8f9f7fe7dffffff8000100010001f1f3effcfbffffff0000200020003e0000400040007e0003ff, 0x40000000000000040000000100010001f0000000000080000000200020003e0000400040007e0003ff, 0x3fffffffffffffffffffbffffffffffffffbfffffffefffefffe0fffffffffff7fffffffdfffdfffc1ffffbfffbfff81fffc00], [0x3c1c18200706080182004000000000000000000608010000000001f3effcfbff7fffffffffffdfffff82004000000001ffffe0, 0x3c1c1820070608018200400070608018200400000000000000000fffffffffffffff3effdfffdffffe7dffbfffbffffc000000, 0x3e3e7dff8f9f7fe7dffbfff8f9f7fe7dffbfff9f7fefffefffff0000000000000000000000000000000000000000000000000, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff], [0x3e3e7df00f9f7c07df03e0f8f9f7c07df03e0f9f7c0f83ef83e0fffff83ffe0fc1ffff83f07ff07c07df03e0fbe0f83f07c1f, 0xf800003e000f81ff800003e000f81ff8003e07fe07fe0e0c107f041f83ffc107e0ffe0ffc1820fc1ffc1ff800ffc00, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffe01f3effcfbff7fff3effdfffdfffc07dffbfffbfff81fffc00, 0x3c1c182007060801820040007060801820040006080100010001fe0c100304008000c100200020003f8200400040007e0003ff], [0x3818103ffe040fff03ff80006040fff03ff800040ffe0001fffffc081ffe07ff000081ffc0003fffff03ff80007ffffc000000, 0x7e7effff9fbfffeffff80001fbfffeffff80003fffe0000000003f7fffdffff00007fffc000000000ffff8000000003ffffff, 0x3fffffffffffffffffff80007ffffffffff80007fffe000000000fffffffffff0000ffffc000000001ffff8000000000000000, 0x7fff800000000007fff80001fffffffff00000000000ffff00003ffffffffe00007fffffffffffffff], [0xfefe00003f80001ffffffffbf80001ffffffff800000000000007f00003ffffffff00000000000001ffffffffffffffffffff, 0x3fffe00007f80000000000007f80000000000007fffffffffffffff0000000000000ffffffffffffffffffffffffffffffffff, 0x3fffe00007f80000000000007f800000000000000000000000000ff00000000000000000000000000000000000000000000000, 0x1ffff807ffffffffffff807ffffffffffffffffffffffffff00fffffffffffffffffffffffffffffffffffffffffffffff], [0x201ffffff8000000000000007ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000, 0x2000000007fffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffff, 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]

theorem check_sat :
    b31PlaneCheck 512 activeMask candPlanes permDigitPlanes childBPlane = activeMask := by
  decide +kernel


end B31RawPlane512

namespace MaskValidReflect

open E19Sat E19Atomic

def pairwiseLinearBits : List Nat → Bool
  | [] => true
  | b :: bs => bs.all (fun u => clear (b &&& u) == 0) && pairwiseLinearBits bs

def sizeRangeBits (bs : List Nat) : Bool :=
  bs.all fun b => decide (3 ≤ popc b) && decide (popc b ≤ 5)


def validBlocksBits (bs : List Nat) : Bool :=
  wfBlocks bs && sizeRangeBits bs && decide (costL bs ≤ 23) && pairwiseLinearBits bs


end MaskValidReflect

namespace MaskValidReflect

open E19Sat E19Atomic E19AtomicMask BiglineFamilyBasic
open Finset

theorem wfBlocks_bounds_local {bs : List Nat} (hw : wfBlocks bs = true) :
    ∀ m ∈ bs, m < 8192 := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  exact hw.1

theorem count_inter_le_one_of_pairwiseLinearBits {bs : List Nat}
    (h : pairwiseLinearBits bs = true) :
    ∀ a ∈ bs, ∀ b ∈ bs, a ≠ b → count (a &&& b) ≤ 1 := by
  induction bs with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [pairwiseLinearBits, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨hx, hxs⟩
    intro a ha b hb hab
    rw [List.mem_cons] at ha hb
    rcases ha with rfl | haxs
    · rcases hb with rfl | hbxs
      · contradiction
      · have hh := hx b hbxs
        rw [clear_zero_test] at hh
        exact of_decide_eq_true hh
    · rcases hb with rfl | hbxs
      · have hh := hx a haxs
        rw [clear_zero_test] at hh
        have hc : count _ ≤ 1 := of_decide_eq_true hh
        rw [Nat.and_comm] at hc
        exact hc
      · exact ih hxs a haxs b hbxs hab

theorem pairwise_linear_of_pairwiseLinearBits {bs : List Nat}
    (hw : wfBlocks bs = true) (h : pairwiseLinearBits bs = true) :
    LinearFamily (bs.toFinset.image (decode 13)) := by
  intro A hA B hB hne
  rw [mem_image] at hA hB
  rcases hA with ⟨a, ha, rfl⟩
  rcases hB with ⟨b, hb, rfl⟩
  have hbnd := wfBlocks_bounds_local hw
  have ha13 : a < 2 ^ 13 := hbnd a (List.mem_toFinset.mp ha)
  have hb13 : b < 2 ^ 13 := hbnd b (List.mem_toFinset.mp hb)
  have habmask : a ≠ b := by
    intro hmask
    apply hne
    rw [hmask]
  have hcnt := count_inter_le_one_of_pairwiseLinearBits h a
    (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) habmask
  have henc : encode (decode 13 a ∩ decode 13 b) = a &&& b := by
    rw [encode_inter, encode_decode ha13, encode_decode hb13]
  have hcard : (decode 13 a ∩ decode 13 b).card = count (a &&& b) := by
    rw [← count_encode (decode 13 a ∩ decode 13 b), henc]
  rw [hcard]
  exact hcnt

theorem sizeRange_of_sizeRangeBits {bs : List Nat} (h : sizeRangeBits bs = true) :
    SizeRange (bs.toFinset.image (decode 13)) := by
  simp only [sizeRangeBits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro L hL
  rw [mem_image] at hL
  rcases hL with ⟨b, hb, rfl⟩
  have hb' := h b (List.mem_toFinset.mp hb)
  rw [card_decode]
  exact hb'

theorem validBigline_of_validBlocksBits {bs : List Nat}
    (h : validBlocksBits bs = true) :
    ValidBigline (bs.toFinset.image (decode 13)) := by
  simp only [validBlocksBits, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hw, hsize⟩, hcost⟩, hpair⟩
  refine ⟨sizeRange_of_sizeRangeBits hsize,
    pairwise_linear_of_pairwiseLinearBits hw hpair, ?_⟩
  have hcostL : costL bs = costF (bs.toFinset.image (decode 13)) := costL_eq hw
  have hfam : familyCost (bs.toFinset.image (decode 13)) =
      costF (bs.toFinset.image (decode 13)) :=
    E19BiglineBridge.familyCost_eq_costF _ (sizeRange_of_sizeRangeBits hsize)
  rw [hfam, ← hcostL]
  exact hcost


end MaskValidReflect

namespace B31PlaneAssembly

open Finset E19Atomic E19AtomicMask
open L3Bucket31Coverage BitplaneBucket31Compute BitplaneBucket31Semantic
open SizeInterScanSemantics B31PositiveCompleteness B31RawPlane512
open BiglineFamilyBasic SizeInterMaximality PermutationNoOmission L3EndpointAssembly L3ColoringOrbitAdapter
open BitplaneCount4 BitplaneLaneGeometry

theorem valid_b31Fam : ValidBigline b31Fam := by
  change ValidBigline (([31] : List Nat).toFinset.image (decode 13))
  exact MaskValidReflect.validBigline_of_validBlocksBits (by decide +kernel : MaskValidReflect.validBlocksBits [31] = true)


theorem bucket31Line_eq_decode31 : bucket31Line = decode 13 31 := by
  decide +kernel

theorem positive_mask_mem_of_scanInsertionOK {x : Finset (Fin 13)}
    (hscan : ScanInsertionOK b31Fam x) :
    encode x ∈ b31PositiveMasks := by
  have hpmem : bucket31Line ∈ b31Fam := by simp [b31Fam]
  have hle : bucket31Line.card ≤ x.card := hscan.sizeMax bucket31Line hpmem
  have hpcard : bucket31Line.card = 5 := by decide +kernel
  have hxle : x.card ≤ 5 := hscan.sizeOk.2
  have hcard : x.card = 5 := by omega
  have hinter0 : (x ∩ bucket31Line).card ≤ 1 := hscan.pairLegal bucket31Line hpmem
  rw [bucket31Line_eq_decode31] at hinter0
  exact b31_positive_mask_mem_of_card_inter x hcard hinter0


def b31LaneExtractionMasks : List Nat :=
  (List.range 406).map fun lane => extractMask13 candPlanes lane

theorem b31LaneExtractionMasks_correct :
    b31LaneExtractionMasks = b31PositiveMasks := by
  decide +kernel


theorem activeMask_eq_low406 : activeMask = 2 ^ 406 - 1 := by
  decide +kernel

theorem laneBit_activeMask_of_lt406 {lane : Nat} (hl : lane < 406) :
    laneBit activeMask lane = true := by
  unfold laneBit
  rw [activeMask_eq_low406, Nat.testBit_two_pow_sub_one]
  simp [hl]

theorem planeCheck_lane_true_of_lt406 {lane : Nat} (hl : lane < 406) :
    laneBit (b31PlaneCheck 512 activeMask candPlanes permDigitPlanes childBPlane) lane = true := by
  rw [check_sat]
  exact laneBit_activeMask_of_lt406 hl


def b31PlaneChildA : Finset (Finset (Fin 13)) :=
  (([31, 481] : List Nat).map fun m => decode 13 m).toFinset

def b31PlaneChildB : Finset (Finset (Fin 13)) :=
  (([31, 992] : List Nat).map fun m => decode 13 m).toFinset

def b31PlaneCatalog : Finset (Finset (Finset (Fin 13))) :=
  {(∅ : Finset (Finset (Fin 13))), b31Fam, b31PlaneChildA, b31PlaneChildB}

def b31PlaneCertified (F : Finset (Finset (Fin 13))) : Prop :=
  F ∈ b31PlaneCatalog

theorem b31PlaneCertified_childA : b31PlaneCertified b31PlaneChildA := by
  simp [b31PlaneCertified, b31PlaneCatalog]

theorem b31PlaneCertified_childB : b31PlaneCertified b31PlaneChildB := by
  simp [b31PlaneCertified, b31PlaneCatalog]

theorem permDigitPlanes_length : permDigitPlanes.length = 13 := by
  rfl

theorem extraction_lane_eq_of_positive_mem {x : Finset (Fin 13)}
    (hmem : encode x ∈ b31PositiveMasks) :
    ∃ lane < 406, extractMask13 candPlanes lane = encode x := by
  rcases (List.mem_iff_getElem).mp hmem with ⟨i, hi, hix⟩
  have hlen : b31PositiveMasks.length = 406 := by decide +kernel
  have hi406 : i < 406 := by omega
  refine ⟨i, hi406, ?_⟩
  have hcongr := congrArg (fun l => l.getD i 0) b31LaneExtractionMasks_correct
  have hleft : b31LaneExtractionMasks.getD i 0 = extractMask13 candPlanes i := by
    simp [b31LaneExtractionMasks, hi406]
  have hright : b31PositiveMasks.getD i 0 = encode x := by
    rw [List.getD_eq_getElem _ _ hi]
    exact hix
  rw [hleft, hright] at hcongr
  exact hcongr

theorem laneLine_cand_eq_of_extraction {x : Finset (Fin 13)} {lane : Nat}
    (hex : extractMask13 candPlanes lane = encode x) :
    laneLine candPlanes lane = x := by
  rw [laneLine_eq_decode_extractMask13, hex, decode_encode]


theorem b31Plane_scanStep_bucket31 (x : Finset (Fin 13))
    (hxnot : x ∉ b31Fam)
    (hvalid : ValidBigline (insert x b31Fam))
    (hmax : MaximalSI (insert x b31Fam) x) :
    CertOrbit b31PlaneCertified (insert x b31Fam) := by
  have hscan0 := scanInsertionOK_of_valid_and_maximal valid_b31Fam hxnot hvalid hmax
  have hmem := positive_mask_mem_of_scanInsertionOK hscan0
  rcases extraction_lane_eq_of_positive_mem hmem with ⟨lane, hlane, hextract⟩
  have hcheck := planeCheck_lane_true_of_lt406 hlane
  have hcert := scan_and_certOrbit_insert_of_b31PlaneCheck_lane
    b31PlaneCertified (width := 512) (lane := lane) (by omega : lane < 512)
    activeMask candPlanes permDigitPlanes childBPlane
    permDigitPlanes_length b31PlaneCertified_childA b31PlaneCertified_childB hcheck
  have hxline : laneLine candPlanes lane = x := laneLine_cand_eq_of_extraction hextract
  rw [hxline] at hcert
  exact hcert.2



theorem valid_b31PlaneChildA : ValidBigline b31PlaneChildA := by
  change ValidBigline (([31, 481] : List Nat).toFinset.image (decode 13))
  exact MaskValidReflect.validBigline_of_validBlocksBits
    (by decide +kernel : MaskValidReflect.validBlocksBits [31, 481] = true)

theorem valid_b31PlaneChildB : ValidBigline b31PlaneChildB := by
  change ValidBigline (([31, 992] : List Nat).toFinset.image (decode 13))
  exact MaskValidReflect.validBigline_of_validBlocksBits
    (by decide +kernel : MaskValidReflect.validBlocksBits [31, 992] = true)

theorem valid_emptyFam13 : ValidBigline (∅ : Finset (Finset (Fin 13))) := by
  constructor
  · intro a ha
    simp at ha
  constructor
  · intro a ha
    simp at ha
  · simp [familyCost]

theorem b31PlaneCatalog_valid :
    ∀ R ∈ b31PlaneCatalog, ValidBigline R := by
  intro R hR
  simp [b31PlaneCatalog] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact valid_emptyFam13
  · exact valid_b31Fam
  · exact valid_b31PlaneChildA
  · exact valid_b31PlaneChildB


theorem bucket31Family_eq_b31Fam : bucket31Family = b31Fam := rfl

theorem b31Plane_scanStep_orbit_bucket31 (F : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hcF : CertOrbit b31PlaneCertified F)
    (hxnot : x ∉ F)
    (hvalid : ValidBigline (insert x F))
    (hmax : MaximalSI (insert x F) x)
    (hlo : 31 ≤ bucketCode F) (hhi : bucketCode F < 32) :
    CertOrbit b31PlaneCertified (insert x F) := by
  have hb : bucketCode F = 31 := by omega
  have hvF0 : ValidBigline ((insert x F).erase x) := validBigline_erase (insert x F) x hvalid
  have herase : (insert x F).erase x = F := Finset.erase_insert hxnot
  have hvF : ValidBigline F := by
    rwa [herase] at hvF0
  have hu := bucket31_family_unique F hvF hb
  rw [hu, bucket31Family_eq_b31Fam] at hxnot hvalid hmax ⊢
  exact b31Plane_scanStep_bucket31 x hxnot hvalid hmax


theorem b31PlaneCoverage_bucket31 (F : Finset (Finset (Fin 13)))
    (hvalid : ValidBigline F)
    (hlo : 31 ≤ bucketCode F) (hhi : bucketCode F < 32) :
    CertOrbit b31PlaneCertified F := by
  have hb : bucketCode F = 31 := by omega
  have hu := bucket31_family_unique F hvalid hb
  rw [hu, bucket31Family_eq_b31Fam]
  exact certOrbit_self b31PlaneCertified (by
    simp [b31PlaneCertified, b31PlaneCatalog])


theorem b31PlaneCatalog_coloring :
    ∀ R ∈ b31PlaneCatalog, 6 ≤ R.card → R.card ≤ 11 →
      (R.biUnion id).card = 12 → ProperColoring13 R := by
  intro R hR h6 h11 hsupport
  simp [b31PlaneCatalog] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exfalso
    have hcard : (∅ : Finset (Finset (Fin 13))).card = 0 := by simp
    omega
  · exfalso
    have hcard : b31Fam.card = 1 := by rfl
    omega
  · exfalso
    have hcard : b31PlaneChildA.card = 2 := by decide +kernel
    omega
  · exfalso
    have hcard : b31PlaneChildB.card = 2 := by decide +kernel
    omega


theorem b31PlaneLeafEndpoint : LeafEndpoint 31 32 :=
  leafEndpoint_of_bucketWitnesses 31 32 b31PlaneCatalog
    (by simp [b31PlaneCatalog])
    b31PlaneCatalog_valid
    (fun F x hcF hxnot hv hmax hlo hhi =>
      b31Plane_scanStep_orbit_bucket31 F x hcF hxnot hv hmax hlo hhi)
    (fun F hv hlo hhi => b31PlaneCoverage_bucket31 F hv hlo hhi)
    b31PlaneCatalog_coloring


end B31PlaneAssembly
theorem OMA.solution : OMA.R_toy_scan_bucket31_R1.H1 := by
  exact B31PlaneAssembly.b31PlaneLeafEndpoint
