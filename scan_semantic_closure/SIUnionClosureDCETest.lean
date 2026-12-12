import Mathlib

namespace E19Atomic

def clear (m : Nat) : Nat := m &&& (m-1)

def pos (w i : Nat) : Nat := (w >>> (5*i)) % 32

def permOK (n w : Nat) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

def allPairsBool {α : Type} [DecidableEq α] (xs : List α) (p : α → α → Bool) : Bool :=
  xs.all fun x => xs.all fun y => p x y

end E19Atomic

namespace E19AtomicMask

open E19Atomic

def applyPosGo (w b : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | i :: is, acc => applyPosGo w b is (if b.testBit i then acc ||| (1 <<< pos w i) else acc)

def applyMaskPos (n w b : Nat) : Nat := applyPosGo w b (List.range n) 0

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

open E19Sat E19E2E

end E19TerminalScan

namespace E19Sat

open E19Atomic E19AtomicMask

def costL (bs : List Nat) : Nat := (bs.map (fun b => costof (popc b))).sum

def legalBits (bs : List Nat) (b : Nat) : Bool :=
  decide (b < 8192) && decide (3 ≤ popc b) && decide (popc b ≤ 5) &&
    bs.all (fun u => clear (b &&& u) == 0) && decide (costL bs + costof (popc b) ≤ 23)

def wfBlocks (bs : List Nat) : Bool := bs.all (· < 8192) && decide bs.Nodup

def candList (core : List Nat) : List Nat := (List.range 8192).filter (legalBits core)

def candCost (candL : List Nat) : List (Nat × Nat) := candL.map fun b => (b, costof (popc b))

end E19Sat

namespace E19SatTarget

open E19Sat E19E2E

end E19SatTarget

open Finset

namespace E19Atomic

variable {α : Type*} [Fintype α] [DecidableEq α]

end E19Atomic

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

structure TRow where
  blocks : List ℕ
  colBits : List ℕ
  extensions : List (ℕ × ℕ × ℕ)
  packed : ℕ
deriving Inhabited

inductive Tree where
  | leaf : Tree
  | node : Tree → TRow → Tree → Tree

structure AEntry where
  hit : ℕ
  zero : ℕ
  dst : ℕ
  canon : ℕ

structure ARow where
  blocks : List ℕ
  entries : List AEntry

end E19AtomicMask

open Finset E19Atomic

namespace E19AtomicMask

open Finset

theorem testBit_applyPosGo (w b j : ℕ) :
    ∀ (L : List ℕ) (acc : ℕ), (applyPosGo w b L acc).testBit j = true ↔
      acc.testBit j = true ∨ ∃ i ∈ L, b.testBit i = true ∧ pos w i = j := by
  intro L
  induction L with
  | nil => intro acc; simp [applyPosGo]
  | cons i is ih =>
    intro acc
    rw [applyPosGo, ih]
    by_cases hb : b.testBit i = true
    · simp only [hb, if_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨k, hk, hbk, hpk⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, Or.inl rfl, hb, h⟩
        · exact Or.inr ⟨k, Or.inr hk, hbk, hpk⟩
      · rintro (h | ⟨k, (rfl | hk), hbk, hpk⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hpk)
        · exact Or.inr ⟨k, hk, hbk, hpk⟩
    · simp only [hb, if_false, List.mem_cons]
      constructor
      · rintro (h | ⟨k, hk, hbk, hpk⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inr hk, hbk, hpk⟩
      · rintro (h | ⟨k, (rfl | hk), hbk, hpk⟩)
        · exact Or.inl h
        · exact absurd hbk hb
        · exact Or.inr ⟨k, hk, hbk, hpk⟩

theorem testBit_applyMaskPos (n w b j : ℕ) :
    (applyMaskPos n w b).testBit j = true ↔ ∃ i < n, b.testBit i = true ∧ pos w i = j := by
  rw [applyMaskPos, testBit_applyPosGo]
  simp [List.mem_range]

def posFun {n : ℕ} (hn : 0 < n) (w : ℕ) (i : Fin n) : Fin n :=
  if h : pos w i.val < n then ⟨pos w i.val, h⟩ else ⟨0, hn⟩

theorem permOK_spec {n w : ℕ} (h : permOK n w = true) :
    (∀ i < n, pos w i < n) ∧ (∀ i < n, ∀ j < n, pos w i = pos w j → i = j) := by
  simp only [permOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  refine ⟨fun i hi => (h i hi).1, fun i hi j hj hij => ?_⟩
  rcases (h i hi).2 j hj with e | e
  · exact e
  · exact absurd hij e

theorem posFun_val {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) (i : Fin n) :
    (posFun hn w i).val = pos w i.val := by
  simp [posFun, (permOK_spec h).1 i.val i.isLt]

theorem posFun_injective {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) :
    Function.Injective (posFun hn w) := by
  intro i j hij
  have := congrArg Fin.val hij
  rw [posFun_val hn h, posFun_val hn h] at this
  exact Fin.ext ((permOK_spec h).2 _ i.isLt _ j.isLt this)

noncomputable def posEquiv {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) : Fin n ≃ Fin n :=
  Equiv.ofBijective (posFun hn w) (Finite.injective_iff_bijective.mp (posFun_injective hn h))

end E19AtomicMask

open Finset E19Atomic

namespace E19AtomicMask

theorem decode_applyMaskPos {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) (b : ℕ) :
    decode n (applyMaskPos n w b) = (decode n b).map (posEquiv hn h).toEmbedding := by
  ext j
  simp only [decode, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
    testBit_applyMaskPos]
  constructor
  · rintro ⟨i, hi, hb, hp⟩
    refine ⟨⟨i, hi⟩, hb, Fin.ext ?_⟩
    show (posFun hn w ⟨i, hi⟩).val = j.val
    rw [posFun_val hn h]; exact hp
  · rintro ⟨i, hb, rfl⟩
    exact ⟨i.val, i.isLt, hb, (posFun_val hn h i).symm⟩

theorem image_relabel {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) (blocks : List ℕ) :
    (blocks.map (applyMaskPos n w)).toFinset.image (decode n) =
      (blocks.toFinset.image (decode n)).image (Finset.map (posEquiv hn h).toEmbedding) := by
  classical
  ext A
  simp only [mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨decode n b, ⟨b, hb, rfl⟩, (decode_applyMaskPos hn h b).symm⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨applyMaskPos n w b, ⟨b, hb, rfl⟩, decode_applyMaskPos hn h b⟩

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

def Legal (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Prop :=
  3 ≤ B.card ∧ B.card ≤ 5 ∧ (∀ U ∈ W, (B ∩ U).card ≤ 1) ∧ costF W + costof B.card ≤ 23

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

theorem legalBits_of_legal {bs : List ℕ} (hw : wfBlocks bs = true) {B : Finset (Fin 13)}
    (h : Legal (bs.toFinset.image (decode 13)) B) : legalBits bs (encode B) = true := by
  obtain ⟨h3, h5, hlin, hc⟩ := h
  have hb : ∀ u ∈ bs, u < 8192 := by
    have := hw; simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact this.1
  have hp : popc (encode B) = B.card := by rw [← card_decode, decode_encode]
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, hp]
  refine ⟨⟨⟨⟨encode_lt B, h3⟩, h5⟩, ?_⟩, ?_⟩
  · intro u hu
    have hu' : u < 2 ^ 13 := hb u hu
    have hmem : decode 13 u ∈ bs.toFinset.image (decode 13) :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have hcap := hlin _ hmem
    have : clear (encode B &&& u) == 0 := by
      rw [clear_zero_test, ← encode_decode hu', ← encode_inter, count_encode, decide_eq_true_eq]
      exact hcap
    exact beq_iff_eq.mp this
  · rw [costL_eq hw]; exact hc

theorem costL_append (xs ys : List ℕ) : costL (xs ++ ys) = costL xs + costL ys := by
  simp [costL, List.map_append, List.sum_append]

theorem legalBits_core {core xs : List ℕ} {b : ℕ} (h : legalBits (core ++ xs) b = true) :
    legalBits core b = true := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_append, costL_append] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, _⟩⟩, h5⟩ := h
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, by omega⟩

theorem mem_candList {core : List ℕ} {b : ℕ} (h : legalBits core b = true) :
    b ∈ candList core := by
  have hb : b < 8192 := by
    simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hb, h⟩

end E19Sat

open Finset E19Atomic E19AtomicMask

namespace E19LegalBitsReflect
open E19Sat

theorem legal_of_legalBits {bs : List ℕ} {b : ℕ}
    (hw : wfBlocks bs = true) (hb : b < 8192)
    (h : legalBits bs b = true) :
    Legal (bs.toFinset.image (decode 13)) (decode 13 b) := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨_hbnd, h3⟩, h5⟩, hlin⟩, hcost⟩
  have hbwf : ∀ u ∈ bs, u < 8192 := by
    have hw' := hw
    simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw'
    exact hw'.1
  refine ⟨?_,?_,?_, ?_⟩
  · rw [card_decode]
    exact h3
  · rw [card_decode]
    exact h5
  · intro U hU
    rw [Finset.mem_image] at hU
    rcases hU with ⟨u, hu, rfl⟩
    have huList := List.mem_toFinset.mp hu
    have hu13 : u < 8192 := hbwf u huList
    have hz : clear (b &&& u) = 0 := beq_iff_eq.mp (hlin u huList)
    have hzt : (clear (b &&& u) == 0) = true := beq_iff_eq.mpr hz
    rw [clear_zero_test] at hzt
    have hcnt : count (b &&& u) ≤ 1 := of_decide_eq_true hzt
    have henc : encode (decode 13 b ∩ decode 13 u) = b &&& u := by
      rw [encode_inter, encode_decode hb, encode_decode hu13]
    have hcard : (decode 13 b ∩ decode 13 u).card = count (b &&& u) := by
      rw [← count_encode (decode 13 b ∩ decode 13 u), henc]
    rw [hcard]
    exact hcnt
  · rw [← costL_eq hw]
    have hp : popc b = (decode 13 b).card := (card_decode b).symm
    rw [hp] at hcost
    exact hcost

theorem legalBits_iff_legal {bs : List ℕ} {b : ℕ}
    (hw : wfBlocks bs = true) (hb : b < 8192) :
    legalBits bs b = true ↔
      Legal (bs.toFinset.image (decode 13)) (decode 13 b) := by
  constructor
  · exact legal_of_legalBits hw hb
  · intro h
    have henc : encode (decode 13 b) = b := encode_decode hb
    have h' : Legal (bs.toFinset.image (decode 13)) (decode 13 (encode (decode 13 b))) := by
      rwa [decode_encode]
    have hbv := legalBits_of_legal hw h'
    simpa [henc] using hbv

end E19LegalBitsReflect

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19MaxDeletion

abbrev Fam := Finset (Finset (Fin 13))

end E19MaxDeletion

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19WeightedDegreeDeletion

abbrev Fam := Finset (Finset (Fin 13))

end E19WeightedDegreeDeletion

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19ValidBlocksBitsReflection

def validSizeBits (bs : List ℕ) : Bool :=
  bs.all fun b => decide (3 ≤ popc b) && decide (popc b ≤ 5)

def validPairwiseBits (bs : List ℕ) : Bool :=
  allPairsBool bs fun a b =>
    decide (a = b) || (clear (a &&& b) == 0)

def validCostBits (bs : List ℕ) : Bool :=
  decide (costL bs ≤ 23)

def validBlocksBits (bs : List ℕ) : Bool :=
  wfBlocks bs && validSizeBits bs && validPairwiseBits bs && validCostBits bs

end E19ValidBlocksBitsReflection

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19CatalogIndexReflection

end E19CatalogIndexReflection

namespace SizeInterMaximality

variable {V : Type} [DecidableEq V]
open scoped Classical in

def Intersects (a b : Finset V) : Prop := (a ∩ b).Nonempty

instance decIntersects (a b : Finset V) : Decidable (Intersects a b) := by
  unfold Intersects
  infer_instance

def interCount (F : Finset (Finset V)) (L : Finset V) : Nat :=
  ∑ m ∈ F, (if m ≠ L ∧ Intersects m L then 1 else 0)

def SizeDominates (F : Finset (Finset V)) (x : Finset V) : Prop :=
  ∀ m ∈ F, m.card ≤ x.card

def TiedPass (F : Finset (Finset V)) (x : Finset V) : Prop :=
  ∀ m ∈ F, m.card = x.card →
    interCount F x ≥ interCount F m + (if Intersects m x then 1 else 0)

end SizeInterMaximality

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality

namespace E19SIScanInsertionBridge

abbrev Fam := Finset (Finset (Fin 13))

theorem not_mem_of_legal {W : Fam} {x : Finset (Fin 13)}
    (hlegal : E19Sat.Legal W x) : x ∉ W := by
  intro hx
  have hv := hlegal.2.2.1 x hx
  rw [Finset.inter_self] at hv
  have h3 := hlegal.1
  omega

def SIScanInsertionOK (R : Fam) (x : Finset (Fin 13)) : Prop :=
  x ∉ R ∧ E19Sat.Legal R x ∧ SizeDominates R x ∧ TiedPass R x

end E19SIScanInsertionBridge

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality

namespace E19QuickScanMaskReflection

def interBits (u b : ℕ) : Bool := (u &&& b) != 0

theorem interBits_eq_decide_intersects {u b : ℕ}
    (hu : u < 8192) (hb : b < 8192) :
    interBits u b = decide (Intersects (decode 13 u) (decode 13 b)) := by
  apply Bool.eq_iff_iff.mpr
  rw [interBits, bne_iff_ne, decide_eq_true_eq]
  have henc : encode (decode 13 u ∩ decode 13 b) = u &&& b := by
    rw [encode_inter, encode_decode (by simpa using hu), encode_decode (by simpa using hb)]
  have hcard : (decode 13 u ∩ decode 13 b).card = count (u &&& b) := by
    rw [← count_encode (decode 13 u ∩ decode 13 b), henc]
  constructor
  · intro hne
    have hcne : count (u &&& b) ≠ 0 := by
      intro hc
      exact hne ((count_zero_iff _).mp hc)
    have hpos : 0 < (decode 13 u ∩ decode 13 b).card := by
      rw [hcard]
      omega
    exact Finset.card_pos.mp hpos
  · intro hi hz
    have hpos : 0 < (decode 13 u ∩ decode 13 b).card := Finset.card_pos.mpr hi
    rw [hcard, hz] at hpos
    have hc0 : count 0 = 0 := by simp [count]
    omega

def interCountBits (bs : List ℕ) (b : ℕ) : ℕ :=
  (bs.map fun u => if u != b && interBits u b then 1 else 0).sum

theorem interCountBits_eq_interCount {bs : List ℕ} {b : ℕ}
    (hw : wfBlocks bs = true) (hb : b < 8192) :
    interCountBits bs b =
      interCount (bs.toFinset.image (decode 13)) (decode 13 b) := by
  have hwf0 := hw
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hbnd, hnd⟩ := hw
  unfold interCountBits interCount
  rw [Finset.sum_image (dec_inj hbnd)]
  rw [List.sum_toFinset _ hnd]
  apply congrArg List.sum
  rw [List.map_eq_map_iff]
  intro u hu
  have huList := hu
  have hu13 : u < 8192 := hbnd u huList
  have hEqBool : (u != b) = decide (decode 13 u ≠ decode 13 b) := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne, decide_eq_true_eq]
    constructor
    · intro hub hdeq
      have henc : encode (decode 13 u) = encode (decode 13 b) := by rw [hdeq]
      rw [encode_decode (by simpa using hu13), encode_decode (by simpa using hb)] at henc
      exact hub henc
    · intro hdeq hub
      subst hub
      exact hdeq rfl
  have hIntBool := interBits_eq_decide_intersects hu13 hb
  rw [hEqBool, hIntBool]
  by_cases hne : decode 13 u ≠ decode 13 b <;> by_cases hi : Intersects (decode 13 u) (decode 13 b) <;> simp [hne, hi]

def sizeDominatesBits (bs : List ℕ) (b : ℕ) : Bool :=
  bs.all fun u => decide (popc u ≤ popc b)

theorem sizeDominatesBits_iff {bs : List ℕ} {b : ℕ} :
    sizeDominatesBits bs b = true ↔
      SizeDominates (bs.toFinset.image (decode 13)) (decode 13 b) := by
  unfold sizeDominatesBits SizeDominates
  rw [List.all_eq_true]
  constructor
  · intro h m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨u, hu, rfl⟩
    have hb := h u (List.mem_toFinset.mp hu)
    rw [decide_eq_true_eq] at hb
    rwa [card_decode, card_decode]
  · intro h u hu
    rw [decide_eq_true_eq]
    have hm : decode 13 u ∈ bs.toFinset.image (decode 13) :=
      Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have hh := h _ hm
    rwa [card_decode, card_decode] at hh

def tiedPassBits (bs : List ℕ) (b : ℕ) : Bool :=
  bs.all fun u =>
    if popc u = popc b then
      decide (interCountBits bs u + (if interBits u b then 1 else 0) ≤ interCountBits bs b)
    else true

theorem tiedPassBits_iff {bs : List ℕ} {b : ℕ}
    (hw : wfBlocks bs = true) (hb : b < 8192) :
    tiedPassBits bs b = true ↔
      TiedPass (bs.toFinset.image (decode 13)) (decode 13 b) := by
  have hwf0 := hw
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hbnd, hnd⟩ := hw
  unfold tiedPassBits TiedPass
  rw [List.all_eq_true]
  constructor
  · intro h m hm hcard
    rw [Finset.mem_image] at hm
    rcases hm with ⟨u, hu, rfl⟩
    have huList := List.mem_toFinset.mp hu
    have hu13 : u < 8192 := hbnd u huList
    have hrow := h u huList
    have hpop : popc u = popc b := by simpa [card_decode] using hcard
    rw [hpop, if_pos rfl, decide_eq_true_eq] at hrow
    have hcu : interCountBits bs u = interCount (bs.toFinset.image (decode 13)) (decode 13 u) :=
      interCountBits_eq_interCount hwf0 hu13
    have hcb : interCountBits bs b = interCount (bs.toFinset.image (decode 13)) (decode 13 b) :=
      interCountBits_eq_interCount hwf0 hb
    have hib := interBits_eq_decide_intersects hu13 hb
    rw [hcu, hcb] at hrow
    by_cases hi : Intersects (decode 13 u) (decode 13 b)
    · have ht : interBits u b = true := by rw [hib]; simp [hi]
      simp [ht] at hrow
      simp [hi]
      omega
    · have ht : interBits u b = false := by
        rw [hib]
        simp [hi]
      simp [ht] at hrow
      simp [hi]
      omega
  · intro h u hu
    by_cases hs : popc u = popc b
    · rw [if_pos hs, decide_eq_true_eq]
      have hu13 : u < 8192 := hbnd u hu
      have hm : decode 13 u ∈ bs.toFinset.image (decode 13) :=
        Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)
      have hcard : (decode 13 u).card = (decode 13 b).card := by
        simpa [card_decode] using hs
      have hh := h _ hm hcard
      have hcu : interCountBits bs u = interCount (bs.toFinset.image (decode 13)) (decode 13 u) :=
        interCountBits_eq_interCount hwf0 hu13
      have hcb : interCountBits bs b = interCount (bs.toFinset.image (decode 13)) (decode 13 b) :=
        interCountBits_eq_interCount hwf0 hb
      have hib := interBits_eq_decide_intersects hu13 hb
      rw [hcu, hcb]
      by_cases hi : Intersects (decode 13 u) (decode 13 b)
      · have ht : interBits u b = true := by rw [hib]; simp [hi]
        have hh' := hh
        simp [hi] at hh'
        simp [ht]
        omega
      · have ht : interBits u b = false := by rw [hib]; simp [hi]
        have hh' := hh
        simp [hi] at hh'
        simp [ht]
        omega
    · rw [if_neg hs]

def quickScanMask (bs : List ℕ) (b : ℕ) : Bool :=
  legalBits bs b && sizeDominatesBits bs b && tiedPassBits bs b

theorem quickScanMask_iff_scanInsertionOK {bs : List ℕ}
    (hw : wfBlocks bs = true) (x : Finset (Fin 13)) :
    quickScanMask bs (encode x) = true ↔
      E19SIScanInsertionBridge.SIScanInsertionOK
        (bs.toFinset.image (decode 13)) x := by
  unfold quickScanMask E19SIScanInsertionBridge.SIScanInsertionOK
  rw [Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hlegal, hsize⟩, htie⟩
    have hlegsem := (E19LegalBitsReflect.legalBits_iff_legal hw (encode_lt x)).mp hlegal
    have hxnot := E19SIScanInsertionBridge.not_mem_of_legal hlegsem
    rw [decode_encode] at hlegsem hxnot
    refine ⟨hxnot, hlegsem, ?_, ?_⟩
    · have hs := (sizeDominatesBits_iff (bs := bs) (b := encode x)).mp hsize
      rwa [decode_encode] at hs
    · have ht := (tiedPassBits_iff hw (encode_lt x)).mp htie
      rwa [decode_encode] at ht
  · rintro ⟨hxnot, hlegal, hsize, htie⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hlegal' : Legal (bs.toFinset.image (decode 13)) (decode 13 (encode x)) := by
        rwa [decode_encode]
      exact (E19LegalBitsReflect.legalBits_iff_legal hw (encode_lt x)).mpr hlegal'
    · apply (sizeDominatesBits_iff (bs := bs) (b := encode x)).mpr
      rwa [decode_encode]
    · apply (tiedPassBits_iff hw (encode_lt x)).mpr
      rwa [decode_encode]

end E19QuickScanMaskReflection

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19SatCheckNodeWith

end E19SatCheckNodeWith

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality

namespace E19SISatStepInterface

end E19SISatStepInterface

namespace E19SIUnionStepInterface

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality E19SISatStepInterface

end E19SIUnionStepInterface

namespace E19SIUnionRowsStepInterface

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality E19SISatStepInterface

def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

def sortNatList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSortedNat x (sortNatList xs)

theorem mem_insertSortedNat (x z : Nat) : ∀ ys : List Nat,
    z ∈ insertSortedNat x ys ↔ z = x ∨ z ∈ ys
  | [] => by simp [insertSortedNat]
  | y :: ys => by
    unfold insertSortedNat
    by_cases hxy : x ≤ y
    · simp [hxy]
    · simp [hxy, mem_insertSortedNat x z ys]
      constructor
      · rintro (rfl | rfl | hz)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz)
      · rintro (rfl | rfl | hz)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz)

theorem mem_sortNatList (z : Nat) : ∀ xs : List Nat,
    z ∈ sortNatList xs ↔ z ∈ xs
  | [] => by simp [sortNatList]
  | x :: xs => by
    simp [sortNatList, mem_insertSortedNat, mem_sortNatList z xs]

def deriveChildRows (perms : List Nat) (bs : List Nat) (b pid : Nat) : List Nat :=
  sortNatList ((b :: bs).map (applyMaskPos 13 (perms.getD pid 0)))

def attemptOKDerived (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat) (b pid : Nat) : Bool :=
  decide (pid < perms.length) && mem (deriveChildRows perms bs b pid)

def checkNodeScanStream2 (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool) :
    List (Nat × Nat) → List Nat → Bool
  | [], ws => ws.isEmpty
  | bc :: cs, ws =>
    if quickScan bs bc then
      if costL bs + bc.2 ≤ 21 then
        match ws with
        | pid :: ws' => attemptOKDerived perms mem bs bc.1 pid &&
            checkNodeScanStream2 perms mem bs quickScan cs ws'
        | [] => false
      else
        (E19ValidBlocksBitsReflection.validBlocksBits (bc.1 :: bs) && decide (22 ≤ costL (bc.1 :: bs))) &&
          checkNodeScanStream2 perms mem bs quickScan cs ws
    else checkNodeScanStream2 perms mem bs quickScan cs ws

theorem checkNodeScanStream2_sound {perms : List Nat} {mem : List Nat → Bool} {bs : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool} :
    ∀ (cs : List (Nat × Nat)) (ws : List Nat),
      checkNodeScanStream2 perms mem bs quickScan cs ws = true →
      ∀ bc ∈ cs, quickScan bs bc = true → costL bs + bc.2 ≤ 21 →
        ∃ pid, attemptOKDerived perms mem bs bc.1 pid = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hq hc
    unfold checkNodeScanStream2 at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hq, if_pos hc] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons pid ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨pid, h.1⟩
    · by_cases hqc : quickScan bs c = true
      · rw [if_pos hqc] at h
        by_cases hcc : costL bs + c.2 ≤ 21
        · rw [if_pos hcc] at h
          cases ws with
          | nil => exact absurd h (by simp)
          | cons pid ws' =>
            simp only [Bool.and_eq_true] at h
            exact ih ws' h.2 b hb' hq hc
        · rw [if_neg hcc] at h
          simp only [Bool.and_eq_true] at h
          exact ih ws h.2 b hb' hq hc
      · rw [if_neg hqc] at h
        exact ih ws h b hb' hq hc

def satOKScanStreamRows (candC : List (Nat × Nat)) (perms : List Nat) (mem : List Nat → Bool)
    (nodes : List (List Nat × List Nat)) : Bool :=
  decide (candC = candCost (candList [])) &&
    nodes.all fun nw =>
      E19ValidBlocksBitsReflection.validBlocksBits nw.1 &&
        checkNodeScanStream2 perms mem nw.1
          (fun bs bc => E19QuickScanMaskReflection.quickScanMask bs bc.1)
          candC nw.2

theorem sat_step_scanStreamRows {candC : List (Nat × Nat)}
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStreamRows candC perms mem nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (bs : List Nat) (ws : List Nat) (hws : (bs, ws) ∈ nodes)
    (B : Finset (Fin 13))
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK (bs.toFinset.image (decode 13)) B)
    (hcost : costL bs + costof (popc (encode B)) ≤ 21) :
    ∃ rows', mem rows' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      rows'.toFinset.image (decode 13) =
        img e' (insert B (bs.toFinset.image (decode 13))) := by
  classical
  unfold satOKScanStreamRows at hsat
  rw [Bool.and_eq_true] at hsat
  have hcc : candC = candCost (candList []) := of_decide_eq_true hsat.1
  have hnode := (List.all_eq_true.mp hsat.2) (bs,ws) hws
  rw [Bool.and_eq_true] at hnode
  obtain ⟨hvalid, hchk⟩ := hnode
  have hwf : wfBlocks bs = true := by
    simp only [E19ValidBlocksBitsReflection.validBlocksBits, Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1
  have hqscan : E19QuickScanMaskReflection.quickScanMask bs (encode B) = true :=
    (E19QuickScanMaskReflection.quickScanMask_iff_scanInsertionOK hwf B).mpr hscan
  have hlegalbits : legalBits bs (encode B) = true := by
    unfold E19QuickScanMaskReflection.quickScanMask at hqscan
    rw [Bool.and_eq_true, Bool.and_eq_true] at hqscan
    exact hqscan.1.1
  have hin : encode B ∈ candList [] := mem_candList (legalBits_core hlegalbits)
  have hinC : (encode B, costof (popc (encode B))) ∈ candC := by
    rw [hcc]
    exact List.mem_map.mpr ⟨encode B, hin, rfl⟩
  obtain ⟨pid, hatt⟩ := checkNodeScanStream2_sound candC ws hchk _ hinC hqscan hcost
  simp only [attemptOKDerived, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨hpid, hm'⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by norm_num : 0 < 13) hp with hg
  set rows' := deriveChildRows perms bs (encode B) pid with hrows
  refine ⟨rows', hm', g, ?_⟩
  have hsorted : rows'.toFinset =
      (((encode B) :: bs).map (applyMaskPos 13 (perms.getD pid 0))).toFinset := by
    ext x
    simp [hrows, deriveChildRows, mem_sortNatList]
  calc rows'.toFinset.image (decode 13)
      = ((((encode B) :: bs).map (applyMaskPos 13 (perms.getD pid 0))).toFinset.image (decode 13)) := by
          rw [hsorted]
    _ = ((((encode B) :: bs).toFinset.image (decode 13)).image (Finset.map g.toEmbedding)) :=
          image_relabel (by norm_num : 0 < 13) hp _
    _ = img g (insert B (bs.toFinset.image (decode 13))) := by
          rw [List.toFinset_cons, image_insert, decode_encode]

end E19SIUnionRowsStepInterface
