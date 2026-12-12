-- GENERATED COLORING LEAF; do not edit constants by hand
-- manifest.kind: erdos19-cyclic-coloring-leaf-compressed-v1
-- manifest.width: 6144
-- manifest.ordinals_sha256: 3ca963b9d44c1ae9601a7c4325cc725b6c3684c6f3ba809aeb52e0b19c74d61f
-- manifest.target_rows_sha256: 81f8cf938434b6634ce161a232113b8c78834463eed4d213c01170f175bacc24
-- manifest.ranked_certificates_sha256: d32ad2013ab01be65db0a86bc1b788418f8a06960aa8af348b9c07e5057dbc96
-- manifest.ranked_perms_sha256: dd977646b3f06f389ca8bc8ff501cb1a64af32467d61e3f845d9310675cf9733
-- manifest.first_ordinal: 4455761
-- manifest.last_ordinal: 4623785
-- manifest.contiguous: False
import Mathlib

namespace E19AtomicMask

open Finset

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

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq
  simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero,encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq,encode_eq_zero,nonempty_iff_ne_empty]

theorem pairMask_bit {i j v : ℕ} :
    (((1 <<< i) ||| (1 <<< j)).testBit v = true) ↔ v = i ∨ v = j := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
    Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h; rcases h with h|h <;> omega
  · intro h; rcases h with h|h <;> omega

end E19AtomicMask


/-! inlined from BitplaneCount4 -/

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
      -- arithmetic modulo step; bval is either 0 or 1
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

/-! inlined from BitplaneCompare4 -/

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

def pass4 (full : Nat) (cc mb : Vec4) (hit : Nat) : Nat :=
  gt4 full cc mb ||| (eq4 full cc mb &&& bn full hit)

theorem pass4_correct {width lane : Nat} (hl : lane < width) (cc mb : Vec4) (hit : Nat) :
    laneBit (pass4 (fullMask width) cc mb hit) lane =
      decide (val4 cc lane > val4 mb lane ∨
        (val4 cc lane = val4 mb lane ∧ laneBit hit lane = false)) := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  simp [pass4, laneBit_lor, laneBit_land, laneBit_bn, hf, gt4_correct hl, eq4_correct hl]


end BitplaneCompare4

/-! inlined from BitplaneScanLogic -/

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

def icPlanes (lineVertexPlanes : List (List Nat)) (cand : List Nat) : List Nat :=
  lineVertexPlanes.map fun lv => foldOr (cand.map fun v => lv.getD v 0)

def hitMaxPlane (ics ams : List Nat) : Nat :=
  foldOr ((ics.zip ams).map fun p => p.1 &&& p.2)

def scanPassPlane (full : Nat) (ics ams : List Nat) (mb : Vec4) : Nat :=
  pass4 full (count4 ics) mb (hitMaxPlane ics ams)

def hitMaxVal (ics ams : List Nat) (lane : Nat) : Bool :=
  ((ics.zip ams).any fun p => laneBit p.1 lane && laneBit p.2 lane)

theorem laneBit_hitMaxPlane (ics ams : List Nat) (lane : Nat) :
    laneBit (hitMaxPlane ics ams) lane = hitMaxVal ics ams lane := by
  simp [hitMaxPlane, hitMaxVal, laneBit_foldOr]
  exact List.any_congr rfl (fun p => laneBit_land p.1 p.2 lane)

theorem scanPassPlane_correct {width lane : Nat} (hl : lane < width)
    (ics ams : List Nat) (mb : Vec4) (hlen : ics.length ≤ 15) :
    laneBit (scanPassPlane (fullMask width) ics ams mb) lane =
      decide (countVal ics lane > val4 mb lane ∨
        (countVal ics lane = val4 mb lane ∧ hitMaxVal ics ams lane = false)) := by
  have hc : val4 (count4 ics) lane = countVal ics lane :=
    count4_correct_of_length_le_15 ics lane hlen
  have hh := laneBit_hitMaxPlane ics ams lane
  simp [scanPassPlane, pass4_correct hl, hc, hh]

def icPlaneFor (lv : List Nat) (cand : List Nat) : Nat :=
  foldOr (cand.map fun v => lv.getD v 0)

def icValFor (lv : List Nat) (cand : List Nat) (lane : Nat) : Bool :=
  cand.any fun v => laneBit (lv.getD v 0) lane

theorem laneBit_icPlaneFor (lv : List Nat) (cand : List Nat) (lane : Nat) :
    laneBit (icPlaneFor lv cand) lane = icValFor lv cand lane := by
  simp [icPlaneFor, icValFor, laneBit_foldOr]
  exact List.any_congr rfl (fun v => rfl)

def icPlanes'  (lineVertexPlanes : List (List Nat)) (cand : List Nat) : List Nat :=
  lineVertexPlanes.map fun lv => icPlaneFor lv cand

def icVals (lineVertexPlanes : List (List Nat)) (cand : List Nat) (lane : Nat) : List Bool :=
  lineVertexPlanes.map fun lv => icValFor lv cand lane

def countBoolVal (bits : List Bool) : Nat :=
  (bits.map bval).sum

theorem countVal_icPlanes_eq (lineVertexPlanes : List (List Nat)) (cand : List Nat) (lane : Nat) :
    countVal (icPlanes' lineVertexPlanes cand) lane = countBoolVal (icVals lineVertexPlanes cand lane) := by
  induction lineVertexPlanes with
  | nil => rfl
  | cons lv lvs ih =>
      unfold icPlanes' icVals countVal countBoolVal
      simp only [List.map_cons, List.sum_cons]
      rw [laneBit_icPlaneFor]
      have ihs : ((icPlanes' lvs cand).map fun b => bval (laneBit b lane)).sum =
          (((lvs.map fun lv => icValFor lv cand lane)).map bval).sum := by
        have := ih
        unfold icPlanes' icVals countVal countBoolVal at this
        exact this
      exact congrArg (fun z => bval (icValFor lv cand lane) + z) ihs

def lineInterPlane (lv1 lv2 : List Nat) (vertices : List Nat) : Nat :=
  foldOr (vertices.map fun v => (lv1.getD v 0) &&& (lv2.getD v 0))

def lineInterVal (lv1 lv2 : List Nat) (vertices : List Nat) (lane : Nat) : Bool :=
  vertices.any fun v => laneBit (lv1.getD v 0) lane && laneBit (lv2.getD v 0) lane

theorem laneBit_lineInterPlane (lv1 lv2 : List Nat) (vertices : List Nat) (lane : Nat) :
    laneBit (lineInterPlane lv1 lv2 vertices) lane = lineInterVal lv1 lv2 vertices lane := by
  simp [lineInterPlane, lineInterVal, laneBit_foldOr]
  exact List.any_congr rfl (fun v => laneBit_land (lv1.getD v 0) (lv2.getD v 0) lane)

def baseVecOfInters (inters : List Nat) : Vec4 := count4 inters

def baseCountVal (inters : List Nat) (lane : Nat) : Nat := countVal inters lane

theorem baseVecOfInters_correct (inters : List Nat) (lane : Nat)
    (hlen : inters.length ≤ 15) :
    val4 (baseVecOfInters inters) lane = baseCountVal inters lane := by
  simp [baseVecOfInters, baseCountVal, count4_correct_of_length_le_15 inters lane hlen]

def conflictPlane (lineVertexPlanes : List (List Nat)) (u v : Nat) : Nat :=
  foldOr (lineVertexPlanes.map fun lv => (lv.getD u 0) &&& (lv.getD v 0))

def conflictVal (lineVertexPlanes : List (List Nat)) (u v lane : Nat) : Bool :=
  lineVertexPlanes.any fun lv => laneBit (lv.getD u 0) lane && laneBit (lv.getD v 0) lane

theorem laneBit_conflictPlane (lineVertexPlanes : List (List Nat)) (u v lane : Nat) :
    laneBit (conflictPlane lineVertexPlanes u v) lane = conflictVal lineVertexPlanes u v lane := by
  simp [conflictPlane, conflictVal, laneBit_foldOr]
  exact List.any_congr rfl (fun lv => laneBit_land (lv.getD u 0) (lv.getD v 0) lane)

def illegalPlane (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat)) : Nat :=
  foldOr (pairs.map fun p => conflictPlane lineVertexPlanes p.1 p.2)

def illegalVal (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat)) (lane : Nat) : Bool :=
  pairs.any fun p => conflictVal lineVertexPlanes p.1 p.2 lane

theorem laneBit_illegalPlane (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat)) (lane : Nat) :
    laneBit (illegalPlane lineVertexPlanes pairs) lane = illegalVal lineVertexPlanes pairs lane := by
  simp [illegalPlane, illegalVal, laneBit_foldOr]
  exact List.any_congr rfl (fun p => laneBit_conflictPlane lineVertexPlanes p.1 p.2 lane)

def takePlane (full : Nat) (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat))
    (ics ams : List Nat) (mb : Vec4) : Nat :=
  (bn full (illegalPlane lineVertexPlanes pairs)) &&& scanPassPlane full ics ams mb

theorem takePlane_correct {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat))
    (ics ams : List Nat) (mb : Vec4) (hlen : ics.length ≤ 15) :
    laneBit (takePlane (fullMask width) lineVertexPlanes pairs ics ams mb) lane =
      ((!(illegalVal lineVertexPlanes pairs lane)) &&
        decide (countVal ics lane > val4 mb lane ∨
          (countVal ics lane = val4 mb lane ∧ hitMaxVal ics ams lane = false))) := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  simp [takePlane, laneBit_land, laneBit_bn, hf, laneBit_illegalPlane,
    scanPassPlane_correct hl ics ams mb hlen]

theorem laneBit_false_of_eq_zero (x lane : Nat) (h : x = 0) :
    laneBit x lane = false := by
  rw [h]
  exact laneBit_zero lane

theorem laneBit_eq_of_xor_eq_zero (x y lane : Nat) (h : (x ^^^ y) = 0) :
    laneBit x lane = laneBit y lane := by
  have hz := laneBit_false_of_eq_zero (x ^^^ y) lane h
  rw [laneBit_xor] at hz
  cases hx : laneBit x lane <;> cases hy : laneBit y lane <;> simp [hx, hy] at hz ⊢

def maxLineConsistent (base mb : Vec4) (am lane : Nat) : Prop :=
  val4 base lane ≤ val4 mb lane ∧
    (laneBit am lane = true ↔ val4 base lane = val4 mb lane)

theorem maxLineConsistent_of_validation {width lane : Nat} (hl : lane < width)
    (base mb : Vec4) (am : Nat)
    (hgt : gt4 (fullMask width) base mb = 0)
    (hxor : (am ^^^ eq4 (fullMask width) base mb) = 0) :
    maxLineConsistent base mb am lane := by
  have hgtlane := laneBit_false_of_eq_zero _ lane hgt
  rw [gt4_correct hl base mb] at hgtlane
  have hle : val4 base lane ≤ val4 mb lane := by
    by_contra hn
    have hg : val4 base lane > val4 mb lane := by omega
    simp [hg] at hgtlane
  have heqbits := laneBit_eq_of_xor_eq_zero am (eq4 (fullMask width) base mb) lane hxor
  rw [eq4_correct hl base mb] at heqbits
  constructor
  · exact hle
  · constructor
    · intro ham
      have hb : decide (val4 base lane = val4 mb lane) = true := by
        rw [← heqbits, ham]
      exact of_decide_eq_true hb
    · intro heq
      rw [heqbits]
      simp [heq]


theorem exists_laneBit_true_of_foldOr_eq_full {width lane : Nat} (hl : lane < width)
    (ams : List Nat) (h : foldOr ams = fullMask width) :
    ∃ a ∈ ams, laneBit a lane = true := by
  have hlane : laneBit (foldOr ams) lane = true := by
    rw [h]
    exact laneBit_fullMask hl
  rw [laneBit_foldOr] at hlane
  exact List.any_eq_true.mp hlane



end BitplaneScanLogic

/-! inlined from BitplaneFixedColoringCompute -/
def getN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n+1 => getN xs n

def setN : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, y => y :: xs
  | x :: xs, n+1, y => x :: setN xs n y

def bvNot (ones x : Nat) : Nat := Nat.xor ones x
def bvAnd (x y : Nat) : Nat := Nat.land x y
def bvOr (x y : Nat) : Nat := Nat.lor x y

def pairIndicesB (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range' (i+1) (n-i-1)).map fun j => (i,j)

def coverPairGo (i j : Nat) : List (List Nat) → Nat
  | [] => 0
  | slot :: rest =>
    Nat.lor (Nat.land (getN slot i) (getN slot j)) (coverPairGo i j rest)

def pairSlotPlanes (ones active i j : Nat) : List Nat :=
  (List.range 13).map fun v =>
    if v = i || v = j then active else 0

def fixedPairPlanesGo (ones : Nat) (bigSlots : List (List Nat)) : List (Nat × Nat) → List (List Nat)
  | [] => []
  | ij :: rest =>
    let active := bvNot ones (coverPairGo ij.1 ij.2 bigSlots)
    pairSlotPlanes ones active ij.1 ij.2 :: fixedPairPlanesGo ones bigSlots rest

def fixedObjectPlanes (ones : Nat) (bigSlots : List (List Nat)) : List (List Nat) :=
  bigSlots ++ fixedPairPlanesGo ones bigSlots (pairIndicesB 13)

def colorSel (ones : Nat) (cb : List Nat) (c : Nat) : Nat :=
  let p0 := getN cb 0
  let p1 := getN cb 1
  let p2 := getN cb 2
  let p3 := getN cb 3
  let q0 := if (c &&& 1) = 0 then bvNot ones p0 else p0
  let q1 := if (c &&& 2) = 0 then bvNot ones p1 else p1
  let q2 := if (c &&& 4) = 0 then bvNot ones p2 else p2
  let q3 := if (c &&& 8) = 0 then bvNot ones p3 else p3
  Nat.land q0 (Nat.land q1 (Nat.land q2 q3))

def invalidColorPlane (ones : Nat) (cb : List Nat) : Nat :=
  Nat.land (getN cb 3) (Nat.land (getN cb 2) (Nat.lor (getN cb 1) (getN cb 0)))

def invalidColorsGo (ones : Nat) : List (List Nat) → Nat
  | [] => 0
  | cb :: rest => Nat.lor (invalidColorPlane ones cb) (invalidColorsGo ones rest)


def foldOrB : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor x (foldOrB xs)

def invalidColorsPlane (ones : Nat) (colors : List (List Nat)) : Nat :=
  foldOrB (colors.map fun cb => invalidColorPlane ones cb)

def zeroOcc : List Nat := List.replicate 169 0

def updateVertices (ones : Nat) (obj cb : List Nat) (sel : Nat) :
    Nat → Nat → Nat → List Nat → Nat → List Nat × Nat
  | 0, _, _, occ, coll => (occ, coll)
  | fuel+1, v, idx, occ, coll =>
    let present := getN obj v
    let add := Nat.land sel present
    let old := getN occ idx
    let coll2 := Nat.lor coll (Nat.land old add)
    let occ2 := setN occ idx (Nat.lor old add)
    updateVertices ones obj cb sel fuel (v+1) (idx+1) occ2 coll2

def updateColors (ones : Nat) (obj cb : List Nat) :
    Nat → Nat → Nat → List Nat → Nat → List Nat × Nat
  | 0, _, _, occ, coll => (occ, coll)
  | fuel+1, c, idx, occ, coll =>
    let sel := colorSel ones cb c
    let r := updateVertices ones obj cb sel 13 0 idx occ coll
    updateColors ones obj cb fuel (c+1) (idx+13) r.1 r.2

def validateSlotsGo (ones : Nat) :
    List (List Nat) → List (List Nat) → List Nat → Nat → List Nat × Nat
  | [], [], occ, coll => (occ, coll)
  | obj :: objs, cb :: cbs, occ, coll =>
    let r := updateColors ones obj cb 13 0 0 occ coll
    validateSlotsGo ones objs cbs r.1 r.2
  | _, _, occ, coll => (occ, coll)

def bitplaneFixedColorOK (ones : Nat) (bigSlots : List (List Nat)) (colors : List (List Nat)) : Bool :=
  let objs := fixedObjectPlanes ones bigSlots
  let r := validateSlotsGo ones objs colors zeroOcc 0
  let badColors := invalidColorsPlane ones colors
  decide (r.2 = 0) && decide (badColors = 0)


def interObjectGo : Nat → List Nat → List Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel+1, a, b, acc =>
    interObjectGo fuel a b (Nat.lor acc (Nat.land (getN a fuel) (getN b fuel)))

def interObject (a b : List Nat) : Nat :=
  foldOrB ((List.range 13).map fun v => Nat.land (getN a v) (getN b v))

def colorEqPlane (ones : Nat) (a b : List Nat) : Nat :=
  let eq0 := bvNot ones (Nat.xor (getN a 0) (getN b 0))
  let eq1 := bvNot ones (Nat.xor (getN a 1) (getN b 1))
  let eq2 := bvNot ones (Nat.xor (getN a 2) (getN b 2))
  let eq3 := bvNot ones (Nat.xor (getN a 3) (getN b 3))
  Nat.land eq0 (Nat.land eq1 (Nat.land eq2 eq3))

def pairCollision (ones : Nat) (obja cbA objb cbB : List Nat) : Nat :=
  Nat.land (colorEqPlane ones cbA cbB) (interObject obja objb)

def collisionsWithGo (ones : Nat) (obja cbA : List Nat) :
    List (List Nat) → List (List Nat) → Nat → Nat
  | [], [], acc => acc
  | objb :: objs, cbB :: cbs, acc =>
    collisionsWithGo ones obja cbA objs cbs
      (Nat.lor acc (pairCollision ones obja cbA objb cbB))
  | _, _, acc => acc

def collisionsAllGo (ones : Nat) :
    List (List Nat) → List (List Nat) → Nat → Nat
  | [], [], acc => acc
  | obja :: objs, cbA :: cbs, acc =>
    let acc2 := collisionsWithGo ones obja cbA objs cbs acc
    collisionsAllGo ones objs cbs acc2
  | _, _, acc => acc

def bitplaneFixedColorPairwiseOK (ones : Nat) (bigSlots : List (List Nat)) (colors : List (List Nat)) : Bool :=
  let objs := fixedObjectPlanes ones bigSlots
  let coll := collisionsAllGo ones objs colors 0
  let badColors := invalidColorsPlane ones colors
  decide (coll = 0) && decide (badColors = 0)

def rowIndexPairsB (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range' (i+1) (n-i-1)).map fun j => (i,j)

def pairwiseCollisionPlane (ones : Nat) (objs colors : List (List Nat)) : Nat :=
  foldOrB ((rowIndexPairsB objs.length).map fun ij =>
    pairCollision ones (objs.getD ij.1 []) (colors.getD ij.1 [])
      (objs.getD ij.2 []) (colors.getD ij.2 []))

def bitplaneFixedColorPairwiseFastOK (ones : Nat) (bigSlots : List (List Nat)) (colors : List (List Nat)) : Bool :=
  let objs := fixedObjectPlanes ones bigSlots
  let coll := pairwiseCollisionPlane ones objs colors
  let badColors := invalidColorsPlane ones colors
  decide (coll = 0) && decide (badColors = 0)

/-! inlined from E19m.SplitCompute -/
/-!
Pure computational checker for Hindman split-colouring certificates.
This file deliberately imports nothing.
-/

namespace E19Split

def pos (w i : Nat) : Nat := (w >>> (5*i)) &&& 31

def permOK (n w : Nat) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

def bit (i : Nat) : Nat := 1 <<< i

def popc13 (b : Nat) : Nat :=
  (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) + ((b >>> 4) &&& 1) +
  ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1) + ((b >>> 7) &&& 1) + ((b >>> 8) &&& 1) +
  ((b >>> 9) &&& 1) + ((b >>> 10) &&& 1) + ((b >>> 11) &&& 1) + ((b >>> 12) &&& 1)

/-- Pairs in the same order as the certificate generator: `(0,1), (0,2), ..., (0,12), (1,2), ...`. -/
def pairIndicesX (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range' (i+1) (n-i-1)).map fun j => (i,j)

def pairMask (ij : Nat × Nat) : Nat := bit ij.1 ||| bit ij.2

def covers (b p : Nat) : Bool := decide ((p &&& b) = p)

def coverCount (blocks : List Nat) (p : Nat) : Nat :=
  (blocks.filter fun b => covers b p).length

def largeBasicOK (n : Nat) (blocks : List Nat) : Bool :=
  blocks.all fun b => decide (b < 2^n) && decide (3 ≤ popc13 b) && decide (popc13 b ≤ 5)

def largeLinearOK (blocks : List Nat) : Bool :=
  blocks.all fun a => blocks.all fun b =>
    decide (a = b) || decide (popc13 (a &&& b) ≤ 1)

/-- Implicit pair lines, in certificate order. -/
def implicitPairBlocks (n : Nat) (blocks : List Nat) : List Nat :=
  (pairIndicesX n).filterMap fun ij =>
    let p := pairMask ij
    if coverCount blocks p = 0 then some p else none

def pairCoverageOK (n : Nat) (blocks : List Nat) : Bool :=
  (pairIndicesX n).all fun ij => decide (coverCount blocks (pairMask ij) ≤ 1)

def completeBlocks (n : Nat) (blocks : List Nat) : List Nat :=
  blocks ++ implicitPairBlocks n blocks

def colorAt (packed i : Nat) : Nat := (packed >>> (4*i)) &&& 15

def minMaxPosGo (w : Nat) : List Nat → Nat → Nat → Nat × Nat
  | [], lo, hi => (lo, hi)
  | i :: is, lo, hi =>
    let p := pos w i + 1
    minMaxPosGo w is (min lo p) (max hi p)

def minMaxPos (n w b : Nat) : Nat × Nat :=
  minMaxPosGo w ((List.range n).filter fun i => b.testBit i) 100 0

def splitLineOK (n w b c : Nat) : Bool :=
  let mm := minMaxPos n w b
  decide (c < mm.1) || decide (mm.2 ≤ c)

def properColorsOK (blocks : List Nat) (packed : Nat) : Bool :=
  blocks.zipIdx.all fun ai =>
    blocks.zipIdx.all fun bj =>
      decide (ai.2 = bj.2) ||
        decide ((ai.1 &&& bj.1) = 0) ||
        decide (colorAt packed ai.2 != colorAt packed bj.2)

def splitColorsOK (n w : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  blocks.zipIdx.all fun bp =>
    decide (colorAt packed bp.2 < 13) && splitLineOK n w bp.1 (colorAt packed bp.2)

/-- Complete split-certificate checker.  `blocks` are only the large lines; pair lines are
reconstructed as the uncovered pairs in certificate order. -/
def splitRowOK (n w : Nat) (large : List Nat) (packedColors : Nat) : Bool :=
  permOK n w && largeBasicOK n large && largeLinearOK large && pairCoverageOK n large &&
    let bs := completeBlocks n large
    properColorsOK bs packedColors && splitColorsOK n w bs packedColors

def colorGroups (blocks : List Nat) (packed : Nat) : List (List Nat) :=
  (List.range 13).map fun c =>
    blocks.zipIdx.filterMap fun bp =>
      if colorAt packed bp.2 = c then some bp.1 else none

def disjointGroupsOK (groups : List (List Nat)) : Bool :=
  groups.all fun g =>
    g.all fun a => g.all fun b => decide (a = b) || decide ((a &&& b) = 0)

/-- Faster properness check: each colour class is explicitly disjoint.  Since every block
has exactly one stored colour, this is equivalent to pairwise properness. -/
def properColorsFastOK (blocks : List Nat) (packed : Nat) : Bool :=
  disjointGroupsOK (colorGroups blocks packed)

def splitRowFastOK (n w : Nat) (large : List Nat) (packedColors : Nat) : Bool :=
  permOK n w && largeBasicOK n large && largeLinearOK large && pairCoverageOK n large &&
    let bs := completeBlocks n large
    properColorsFastOK bs packedColors && splitColorsOK n w bs packedColors

def colorBoundOK (blocks : List Nat) (packed : Nat) : Bool :=
  blocks.zipIdx.all fun bp => decide (colorAt packed bp.2 < 13)

/-- Minimal terminal checker: stored colour classes are disjoint and every block has
one of the thirteen colours.  This is already a valid proper colouring of the decoded
block family; the split positions are only a search device and need not be kernel-checked. -/
def blocksBoundOK (n : Nat) (blocks : List Nat) : Bool :=
  blocks.all fun b => decide (b < 2^n)

def colorCertificateOK (n : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  blocksBoundOK n blocks && disjointGroupsOK (colorGroups blocks packed) && colorBoundOK blocks packed

/-- One-pass properness checker.  Bits `13*c .. 13*c+12` of the accumulator are the
union of all blocks already assigned colour `c`; bit 169 is an error flag. -/
def colorUnionStep (state b i packed : Nat) : Nat :=
  let c := colorAt packed i
  if c < 13 then
    let sh := 13*c
    let u := (state >>> sh) &&& 8191
    if (b &&& u) = 0 then state ||| (b <<< sh)
    else state ||| (1 <<< 169)
  else state ||| (1 <<< 169)

def colorUnionStateGo : List (Nat × Nat) → Nat → Nat → Nat
  | [], state, _ => state
  | bp :: rest, state, packed =>
    colorUnionStateGo rest (colorUnionStep state bp.1 bp.2 packed) packed

def colorUnionState (blocks : List Nat) (packed : Nat) : Nat :=
  colorUnionStateGo blocks.zipIdx 0 packed

def unionColorCertificateOK (n : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  blocksBoundOK n blocks && colorBoundOK blocks packed &&
    decide ((colorUnionState blocks packed).testBit 169 = false)


end E19Split

/-! trimmed fixed reflection -/

namespace BitplaneFixedColoringReflection

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic E19AtomicMask E19Split

def laneColorCB (cb : List Nat) (lane : Nat) : Nat :=
  bval (laneBit (getN cb 0) lane) + 2 * bval (laneBit (getN cb 1) lane) +
    4 * bval (laneBit (getN cb 2) lane) + 8 * bval (laneBit (getN cb 3) lane)

theorem laneBit_foldOrB (xs : List Nat) (lane : Nat) :
    laneBit (foldOrB xs) lane = xs.any (fun x => laneBit x lane) := by
  induction xs with
  | nil => simp [foldOrB, laneBit ]
  | cons x xs ih => simp [foldOrB, laneBit_lor, ih]

theorem laneBit_interObject (a b : List Nat) (lane : Nat) :
    laneBit (interObject a b) lane =
      (List.range 13).any fun v => laneBit (getN a v) lane && laneBit (getN b v) lane := by
  simp [interObject, laneBit_foldOrB]
  exact List.any_congr rfl fun v => laneBit_land (getN a v) (getN b v) lane

theorem laneBit_colorEqPlane {width lane : Nat} (hl : lane < width) (a b : List Nat) :
    laneBit (colorEqPlane (fullMask width) a b) lane =
      decide (laneColorCB a lane = laneColorCB b lane) := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  simp [colorEqPlane, bvNot, laneColorCB, laneBit_land, laneBit_xor, hf, bval]
  cases a0 : laneBit (getN a 0) lane <;>
  cases a1 : laneBit (getN a 1) lane <;>
  cases a2 : laneBit (getN a 2) lane <;>
  cases a3 : laneBit (getN a 3) lane <;>
  cases b0 : laneBit (getN b 0) lane <;>
  cases b1 : laneBit (getN b 1) lane <;>
  cases b2 : laneBit (getN b 2) lane <;>
  cases b3 : laneBit (getN b 3) lane <;> simp [a0,a1,a2,a3,b0,b1,b2,b3]

theorem laneBit_invalidColorPlane {width lane : Nat} (hl : lane < width) (cb : List Nat) :
    laneBit (invalidColorPlane (fullMask width) cb) lane = decide (13 ≤ laneColorCB cb lane) := by
  simp [invalidColorPlane, laneColorCB, laneBit_land, laneBit_lor, bval]
  cases c0 : laneBit (getN cb 0) lane <;>
  cases c1 : laneBit (getN cb 1) lane <;>
  cases c2 : laneBit (getN cb 2) lane <;>
  cases c3 : laneBit (getN cb 3) lane <;> simp [c0,c1,c2,c3]

theorem mem_rowIndexPairsB {n i j : Nat} :
    (i, j) ∈ rowIndexPairsB n ↔ i < n ∧ i < j ∧ j < n := by
  unfold rowIndexPairsB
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

theorem laneBit_pairCollision {width lane : Nat} (hl : lane < width)
    (obja cbA objb cbB : List Nat) :
    laneBit (pairCollision (fullMask width) obja cbA objb cbB) lane =
      (decide (laneColorCB cbA lane = laneColorCB cbB lane) &&
        (List.range 13).any fun v => laneBit (getN obja v) lane && laneBit (getN objb v) lane) := by
  simp [pairCollision, laneBit_land, laneBit_colorEqPlane hl, laneBit_interObject]


theorem pairCollision_false_of_zero {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat))
    (hzero : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    {i j : Nat} (hij : i < j) (hj : j < objs.length) :
    laneBit (pairCollision (fullMask width)
      (objs.getD i []) (colors.getD i []) (objs.getD j []) (colors.getD j [])) lane = false := by
  have hp : (i,j) ∈ rowIndexPairsB objs.length := mem_rowIndexPairsB.mpr ⟨by omega, hij, hj⟩
  have hz := laneBit_false_of_eq_zero _ lane hzero
  unfold pairwiseCollisionPlane at hz
  rw [laneBit_foldOrB] at hz
  by_contra hn
  cases hb : laneBit (pairCollision (fullMask width)
      (objs.getD i []) (colors.getD i []) (objs.getD j []) (colors.getD j [])) lane
  · exact hn hb
  · have hany : (((rowIndexPairsB objs.length).map fun ij =>
        pairCollision (fullMask width) (objs.getD ij.1 []) (colors.getD ij.1 [])
          (objs.getD ij.2 []) (colors.getD ij.2 [])).any fun x => laneBit x lane) = true := by
      apply List.any_eq_true.mpr
      exact ⟨_, List.mem_map.mpr ⟨(i,j), hp, rfl⟩, hb⟩
    rw [hany] at hz
    cases hz

theorem invalidColor_lt13_of_zero {width lane : Nat} (hl : lane < width)
    (colors : List (List Nat))
    (hzero : invalidColorsPlane (fullMask width) colors = 0)
    {i : Nat} (hi : i < colors.length) :
    laneColorCB (colors.getD i []) lane < 13 := by
  have hz := laneBit_false_of_eq_zero _ lane hzero
  unfold invalidColorsPlane at hz
  rw [laneBit_foldOrB] at hz
  have hb : laneBit (invalidColorPlane (fullMask width) (colors.getD i [])) lane = false := by
    by_contra hn
    cases hb : laneBit (invalidColorPlane (fullMask width) (colors.getD i [])) lane
    · exact hn hb
    · have hmem : invalidColorPlane (fullMask width) (colors.getD i []) ∈
          colors.map fun cb => invalidColorPlane (fullMask width) cb := by
        apply List.mem_map.mpr
        refine ⟨colors.getD i [], ?_, rfl⟩
        rw [List.getD_eq_getElem colors [] hi]
        exact List.getElem_mem hi
      have hany : ((colors.map fun cb => invalidColorPlane (fullMask width) cb).any
          fun x => laneBit x lane) = true :=
        List.any_eq_true.mpr ⟨_, hmem, hb⟩
      rw [hany] at hz
      cases hz
  rw [laneBit_invalidColorPlane hl] at hb
  have hnle : ¬ 13 ≤ laneColorCB (colors.getD i []) lane := of_decide_eq_false hb
  omega


def laneLineC (lv : List Nat) (lane : Nat) : Finset (Fin 13) :=
  Finset.univ.filter (fun v => laneBit (getN lv v.val) lane = true)

theorem mem_laneLineC (lv : List Nat) (lane : Nat) (v : Fin 13) :
    v ∈ laneLineC lv lane ↔ laneBit (getN lv v.val) lane = true := by
  simp [laneLineC]

theorem inter_empty_of_pairCollision_false {width lane : Nat} (hl : lane < width)
    (obja cbA objb cbB : List Nat)
    (hfalse : laneBit (pairCollision (fullMask width) obja cbA objb cbB) lane = false)
    (hcolor : laneColorCB cbA lane = laneColorCB cbB lane) :
    (laneLineC obja lane ∩ laneLineC objb lane) = ∅ := by
  have hpc := laneBit_pairCollision hl obja cbA objb cbB
  rw [hpc] at hfalse
  have hd : decide (laneColorCB cbA lane = laneColorCB cbB lane) = true := by simp [hcolor]
  have hanyfalse : ((List.range 13).any fun v =>
      laneBit (getN obja v) lane && laneBit (getN objb v) lane) = false := by
    cases hany : ((List.range 13).any fun v =>
      laneBit (getN obja v) lane && laneBit (getN objb v) lane)
    · rfl
    · simp [hd, hany] at hfalse
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxmem := Finset.mem_inter.mp hx
  have ha := (mem_laneLineC obja lane x).mp hxmem.1
  have hb := (mem_laneLineC objb lane x).mp hxmem.2
  have hrange : x.val ∈ List.range 13 := List.mem_range.mpr x.isLt
  have htrue : ((List.range 13).any fun v =>
      laneBit (getN obja v) lane && laneBit (getN objb v) lane) = true := by
    apply List.any_eq_true.mpr
    refine ⟨x.val, hrange, ?_⟩
    rw [Bool.and_eq_true]
    -- object planes are indexed by vertex value
    simpa using And.intro ha hb
  rw [htrue] at hanyfalse
  cases hanyfalse


theorem covers_encode_pairMask_fin (A : Finset (Fin 13)) (u v : Fin 13) :
    covers (encode A) (pairMask (u.val, v.val)) = true ↔ u ∈ A ∧ v ∈ A := by
  let p := pairMask (u.val, v.val)
  rw [covers]
  simp only [decide_eq_true_eq]
  constructor
  · intro heq
    constructor
    · have hp : (pairMask (u.val, v.val)).testBit u.val = true := by
        simp [pairMask, bit, Nat.testBit_or, Nat.testBit_two_pow]
      have ht := congrArg (fun x => x.testBit u.val) heq
      rw [Nat.testBit_and, hp] at ht
      simp at ht
      exact (testBit_encode A u).mp ht
    · have hp : (pairMask (u.val, v.val)).testBit v.val = true := by
        simp [pairMask, bit, Nat.testBit_or, Nat.testBit_two_pow]
      have ht := congrArg (fun x => x.testBit v.val) heq
      rw [Nat.testBit_and, hp] at ht
      simp at ht
      exact (testBit_encode A v).mp ht
  · intro hmem
    apply Nat.eq_of_testBit_eq
    intro t
    cases hp : (pairMask (u.val, v.val)).testBit t
    · simp [Nat.testBit_and, hp]
    · simp [Nat.testBit_and, hp]
      have hp' : (((1 <<< u.val) ||| (1 <<< v.val)).testBit t = true) := by
        simpa [pairMask, bit] using hp
      rw [pairMask_bit] at hp'
      rcases hp' with rfl | rfl
      · exact (testBit_encode A u).mpr hmem.1
      · exact (testBit_encode A v).mpr hmem.2



theorem getN_eq_listGetD (lv : List Nat) (n : Nat) : getN lv n = lv.getD n 0 := by
  induction lv generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih => cases n <;> simp [getN, List.getD, ih]

def laneMasksOfPlanes (rows : List (List Nat)) (lane : Nat) : List Nat :=
  rows.map fun lv => encode (laneLineC lv lane)

/-- Pure Nat/Bool extraction of one vertex contribution to a 13-bit row mask. -/
def extractBit13 (lv : List Nat) (lane v : Nat) : Nat :=
  if laneBit (getN lv v) lane then 1 <<< v else 0

/-- Pure Nat/Bool extraction of the 13-bit row mask at one lane. -/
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
      (laneBit (getN lv v) lane && decide (v = j)) := by
  unfold extractBit13
  cases h : laneBit (getN lv v) lane
  · simp [laneBit]
  · simp [laneBit, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem laneBit_extractMask13 (lv : List Nat) (lane v : Nat) (hv : v < 13) :
    laneBit (extractMask13 lv lane) v = laneBit (getN lv v) lane := by
  unfold extractMask13
  interval_cases v <;> simp [laneBit_lor, laneBit_extractBit13]

theorem extractBit13_lt_8192 (lv : List Nat) (lane v : Nat) (hv : v < 13) :
    extractBit13 lv lane v < 2 ^ 13 := by
  unfold extractBit13
  cases h : laneBit (getN lv v) lane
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

theorem encode_laneLineC_eq_extractMask13 (lv : List Nat) (lane : Nat) :
    encode (laneLineC lv lane) = extractMask13 lv lane := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 13
  · rw [Bool.eq_iff_iff]
    rw [testBit_encode (laneLineC lv lane) ⟨j, hj⟩]
    have hx := laneBit_extractMask13 lv lane j hj
    rw [laneBit] at hx
    rw [hx]
    exact mem_laneLineC lv lane ⟨j, hj⟩
  · have hjge : 13 ≤ j := Nat.le_of_not_lt hj
    have hsmall : encode (laneLineC lv lane) < 2 ^ j :=
      (encode_lt _).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hjge)
    rw [Nat.testBit_lt_two_pow hsmall, extractMask13_high_testBit_false lv lane j hjge]

theorem laneMasksOfPlanes_eq_extract (rows : List (List Nat)) (lane : Nat) :
    laneMasksOfPlanes rows lane =
      rows.map fun lv => extractMask13 lv lane := by
  rw [laneMasksOfPlanes]
  apply List.map_congr_left
  intro lv hlv
  exact encode_laneLineC_eq_extractMask13 lv lane


theorem covers_encode_laneLineC_pair_iff
    (lv : List Nat) (lane : Nat) (u v : Fin 13) :
    covers (encode (laneLineC lv lane)) (pairMask (u.val, v.val)) = true ↔
      (laneBit (lv.getD u.val 0) lane && laneBit (lv.getD v.val 0) lane) = true := by
  rw [covers_encode_pairMask_fin]
  simp [mem_laneLineC, Bool.and_eq_true, getN_eq_listGetD]

theorem conflictVal_true_iff_exists_cover
    (rows : List (List Nat)) (lane : Nat) (u v : Fin 13) :
    BitplaneScanLogic.conflictVal rows u.val v.val lane = true ↔
      ∃ lv ∈ rows, covers (encode (laneLineC lv lane)) (pairMask (u.val, v.val)) = true := by
  unfold BitplaneScanLogic.conflictVal
  rw [List.any_eq_true]
  constructor
  · rintro ⟨lv, hlv, hb⟩
    exact ⟨lv, hlv, (covers_encode_laneLineC_pair_iff lv lane u v).mpr hb⟩
  · rintro ⟨lv, hlv, hb⟩
    exact ⟨lv, hlv, (covers_encode_laneLineC_pair_iff lv lane u v).mp hb⟩

theorem coverCount_laneMasks_eq_zero_iff_not_conflict
    (rows : List (List Nat)) (lane : Nat) (u v : Fin 13) :
    coverCount (laneMasksOfPlanes rows lane) (pairMask (u.val, v.val)) = 0 ↔
      BitplaneScanLogic.conflictVal rows u.val v.val lane = false := by
  constructor
  · intro hcov
    cases hcv : BitplaneScanLogic.conflictVal rows u.val v.val lane
    · rfl
    · rw [conflictVal_true_iff_exists_cover] at hcv
      obtain ⟨lv, hlv, hb⟩ := hcv
      have hm : encode (laneLineC lv lane) ∈ laneMasksOfPlanes rows lane :=
        List.mem_map.mpr ⟨lv, hlv, rfl⟩
      have hf : encode (laneLineC lv lane) ∈
          (laneMasksOfPlanes rows lane).filter fun b => covers b (pairMask (u.val, v.val)) := by
        exact List.mem_filter.mpr ⟨hm, hb⟩
      have hpos : 0 < ((laneMasksOfPlanes rows lane).filter fun b =>
          covers b (pairMask (u.val, v.val))).length :=
        List.length_pos_iff_exists_mem.mpr ⟨_, hf⟩
      have hne : coverCount (laneMasksOfPlanes rows lane) (pairMask (u.val, v.val)) ≠ 0 := by
        rw [coverCount]
        exact Nat.ne_of_gt hpos
      cases hne hcov
  · intro hcv
    rw [coverCount]
    by_contra hlen
    have hmem := List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hlen)
    obtain ⟨m, hm⟩ := hmem
    rw [List.mem_filter] at hm
    rw [laneMasksOfPlanes, List.mem_map] at hm
    obtain ⟨lv, hlv, hmenc⟩ := hm.1
    subst m
    have hcov := hm.2
    have htrue : BitplaneScanLogic.conflictVal rows u.val v.val lane = true := by
      rw [conflictVal_true_iff_exists_cover]
      exact ⟨lv, hlv, hcov⟩
    rw [htrue] at hcv
    cases hcv




theorem getN_map_range (f : Nat → Nat) {n v : Nat} (hv : v < n) :
    getN ((List.range n).map f) v = f v := by
  rw [getN_eq_listGetD]
  have hlen : v < ((List.range n).map f).length := by simp [hv]
  rw [List.getD_eq_getElem _ 0 hlen]
  rw [List.getElem_map]
  have hlr : v < (List.range n).length := by simpa using hv
  rw [List.getElem_range hlr]

theorem mem_decode_pairMask_fin (u v x : Fin 13) :
    x ∈ decode 13 (pairMask (u.val, v.val)) ↔ x = u ∨ x = v := by
  rw [decode]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ht
    have hp : (((1 <<< u.val) ||| (1 <<< v.val)).testBit x.val = true) := by
      simpa [pairMask, bit] using ht
    rw [pairMask_bit] at hp
    rcases hp with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  · intro h
    rcases h with h | h
    · rw [h]
      have hp : (((1 <<< u.val) ||| (1 <<< v.val)).testBit u.val = true) := by
        rw [pairMask_bit]; exact Or.inl rfl
      simpa [pairMask, bit] using hp
    · rw [h]
      have hp : (((1 <<< u.val) ||| (1 <<< v.val)).testBit v.val = true) := by
        rw [pairMask_bit]; exact Or.inr rfl
      simpa [pairMask, bit] using hp


theorem laneBit_zero (lane : Nat) : laneBit 0 lane = false := by
  simp [laneBit]

theorem laneLineC_pairSlotPlanes {lane ones active : Nat} {i j : Nat}
    (hi : i < 13) (hj : j < 13) :
    laneLineC (pairSlotPlanes ones active i j) lane =
      if laneBit active lane = true then
        decode 13 (pairMask (i, j))
      else (∅ : Finset (Fin 13)) := by
  ext x
  rw [mem_laneLineC]
  have hg : getN (pairSlotPlanes ones active i j) x.val =
      (if x.val = i || x.val = j then active else 0) := by
    rw [pairSlotPlanes, getN_map_range _ x.isLt]
  rw [hg]
  have hd : x ∈ decode 13 (pairMask (i, j)) ↔ x.val = i ∨ x.val = j := by
    constructor
    · intro hm
      rcases (mem_decode_pairMask_fin ⟨i, hi⟩ ⟨j, hj⟩ x).mp hm with hx | hx
      · exact Or.inl (congrArg Fin.val hx)
      · exact Or.inr (congrArg Fin.val hx)
    · intro hp
      apply (mem_decode_pairMask_fin ⟨i, hi⟩ ⟨j, hj⟩ x).mpr
      rcases hp with hxi | hxj
      · exact Or.inl (Fin.ext hxi)
      · exact Or.inr (Fin.ext hxj)
  cases ha : laneBit active lane
  · by_cases hp : x.val = i ∨ x.val = j <;> simp [hp, ha, laneBit_zero]
  · by_cases hp : x.val = i ∨ x.val = j <;> simp [hp, ha, hd, laneBit_zero]

theorem pairMask_lt_8192 {i j : Nat} (hi : i < 13) (hj : j < 13) :
    pairMask (i, j) < 8192 := by
  rw [pairMask, bit, bit, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
  exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) hi)
    (Nat.pow_lt_pow_right (by decide) hj)

theorem encode_laneLineC_pairSlotPlanes {lane ones active : Nat} {i j : Nat}
    (hi : i < 13) (hj : j < 13) :
    encode (laneLineC (pairSlotPlanes ones active i j) lane) =
      if laneBit active lane = true then pairMask (i, j) else 0 := by
  rw [laneLineC_pairSlotPlanes hi hj]
  cases ha : laneBit active lane
  · simp
    exact (encode_eq_zero (∅ : Finset (Fin 13))).mpr rfl
  · simp [ha]
    exact encode_decode (pairMask_lt_8192 hi hj)


theorem laneBit_coverPairGo (slots : List (List Nat)) (i j lane : Nat) :
    laneBit (coverPairGo i j slots) lane =
      slots.any fun slot =>
        laneBit (getN slot i) lane && laneBit (getN slot j) lane := by
  induction slots with
  | nil => simp [coverPairGo, laneBit_zero]
  | cons slot rest ih =>
      simp [coverPairGo, laneBit_lor, laneBit_land, ih]

theorem coverPairVal_eq_conflictVal (slots : List (List Nat)) (i j lane : Nat) :
    (slots.any fun slot =>
        laneBit (getN slot i) lane && laneBit (getN slot j) lane) =
      BitplaneScanLogic.conflictVal slots i j lane := by
  simp [BitplaneScanLogic.conflictVal, getN_eq_listGetD]


theorem pairSlot_active_iff_coverCount_zero
    {width lane i j : Nat} {bigSlots : List (List Nat)}
    (hlane : lane < width) (hi : i < 13) (hj : j < 13) :
    laneBit (bvNot (fullMask width) (coverPairGo i j bigSlots)) lane = true ↔
      coverCount (laneMasksOfPlanes bigSlots lane) (pairMask (i, j)) = 0 := by
  have hp : laneBit (coverPairGo i j bigSlots) lane =
      BitplaneScanLogic.conflictVal bigSlots i j lane := by
    rw [laneBit_coverPairGo, coverPairVal_eq_conflictVal]
  have hc := coverCount_laneMasks_eq_zero_iff_not_conflict bigSlots lane ⟨i, hi⟩ ⟨j, hj⟩
  cases hcv : BitplaneScanLogic.conflictVal bigSlots i j lane
  · have hz := hc.mpr hcv
    have hcovlane : laneBit (coverPairGo i j bigSlots) lane = false := by
      rw [hp]
      exact hcv
    simp [bvNot, laneBit_xor, laneBit_fullMask hlane, hcovlane, hz]
  · have hnz : coverCount (laneMasksOfPlanes bigSlots lane) (pairMask (i, j)) ≠ 0 := by
      intro hz
      have hf := hc.mp hz
      rw [hf] at hcv
      cases hcv
    have hcovlane : laneBit (coverPairGo i j bigSlots) lane = true := by
      rw [hp]
      exact hcv
    simp [bvNot, laneBit_xor, laneBit_fullMask hlane, hcovlane, hnz]



end BitplaneFixedColoringReflection

/-! inlined from BitplaneLaneVaryingPermMin -/

namespace BitplaneLaneVaryingPerm

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic

/-- Bitwise AND over a list of bitplanes, with `full` as the identity element. -/
def foldAnd (full : Nat) : List Nat → Nat
  | [] => full
  | x :: xs => x &&& foldAnd full xs

theorem laneBit_foldAnd (full : Nat) {lane : Nat}
    (hf : laneBit full lane = true) : ∀ xs : List Nat,
    laneBit (foldAnd full xs) lane = xs.all (fun x => laneBit x lane)
  | [] => by simp [foldAnd, hf]
  | x :: xs => by
      simp [foldAnd, laneBit_land, laneBit_foldAnd full hf xs]

/-- Bitwise equality plane inside a fixed width. -/
def eqPlane (full x y : Nat) : Nat := bn full (x ^^^ y)

theorem laneBit_eqPlane {full x y lane : Nat}
    (hf : laneBit full lane = true) :
    laneBit (eqPlane full x y) lane = (laneBit x lane == laneBit y lane) := by
  rw [eqPlane, laneBit_bn hf, laneBit_xor]
  cases hx : laneBit x lane <;> cases hy : laneBit y lane <;> rfl

/-- The line represented by one row of vertex planes at one bit lane. -/
def laneLine (lv : List Nat) (lane : Nat) : Finset (Fin 13) :=
  Finset.univ.filter (fun v => laneBit (lv.getD v.val 0) lane = true)

theorem mem_laneLine (lv : List Nat) (lane : Nat) (v : Fin 13) :
    v ∈ laneLine lv lane ↔ laneBit (lv.getD v.val 0) lane = true := by
  simp [laneLine]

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

/-- Equality between a lane-varying four-bit digit and a constant value. -/
def digitEqPlane (full : Nat) (bits : List Nat) (x : Nat) : Nat :=
  foldAnd full ((List.range 4).map fun b =>
    let p := bits.getD b 0
    if x.testBit b then p else bn full p)

/-- The numeric four-bit digit encoded by four bitplanes at one lane. -/
def digitVal4 (bits : List Nat) (lane : Nat) : Nat :=
  (laneBit (bits.getD 0 0) lane).toNat +
  2 * (laneBit (bits.getD 1 0) lane).toNat +
  4 * (laneBit (bits.getD 2 0) lane).toNat +
  8 * (laneBit (bits.getD 3 0) lane).toNat

/-- Vertex-plane mux for one output vertex. -/
def muxVertexPlane (full : Nat) (lv : List Nat) (pdigs : List (List Nat)) (z : Nat) : Nat :=
  foldOr ((List.range 13).map fun v =>
    digitEqPlane full (pdigs.getD z []) v &&& (lv.getD v 0))

/-- Apply a lane-varying permutation mux to one row. -/
def muxRowPlanes (full : Nat) (lv : List Nat) (pdigs : List (List Nat)) : List Nat :=
  (List.range 13).map fun z => muxVertexPlane full lv pdigs z

/-- Apply a lane-varying permutation mux to every row. -/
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



/-- A four-bit digit is invalid exactly for values 13, 14, and 15; vertex 12 is valid. -/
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

/-- Lane-wise equality of two four-bit digit bitplane vectors. -/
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



/-- Lane-wise difference of two encoded digit values. -/
def digitNePlane (full : Nat) (a b : List Nat) : Nat :=
  bn full (digitValueEqPlane full a b)

/-- Lane-varying permutation validity: every digit is in `0..12` and distinct digits
are pairwise different. -/
def permValidPlane (full : Nat) (pdigs : List (List Nat)) : Nat :=
  foldAnd full (
    (pdigs.map fun bits => bn full (digitInvalidPlane bits)) ++
    ((rowIndexPairs pdigs.length).map fun ij =>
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
      ((rowIndexPairs pdigs.length).map fun ij =>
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
  have hpair : (i,j) ∈ rowIndexPairs pdigs.length := by
    exact mem_rowIndexPairs.mpr ⟨hi, hij, hj⟩
  have hmem : digitNePlane (fullMask width) (pdigs.getD i []) (pdigs.getD j []) ∈
      (pdigs.map fun bits => bn (fullMask width) (digitInvalidPlane bits)) ++
      ((rowIndexPairs pdigs.length).map fun ij =>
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

theorem laneLine_muxRowPlanes_eq_perm_symm {width lane : Nat} (hl : lane < width)
    (lv : List Nat) {pdigs : List (List Nat)} (hlen : pdigs.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pdigs) lane = true) :
    ∃ e : Fin 13 ≃ Fin 13,
      laneLine (muxRowPlanes (fullMask width) lv pdigs) lane =
        (laneLine lv lane).map e.symm.toEmbedding := by
  rcases exists_equiv_of_permValidPlane hl hlen hvalid with ⟨e, he⟩
  refine ⟨e, ?_⟩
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

/-! inlined from BitplaneCyclicColoringCompute -/

namespace BitplaneCyclicColoringCompute

/-- Plane whose bits are active exactly where a four-bit color plane equals constant `c`. -/
def colorEqConstPlane (ones : Nat) (bits : List Nat) (c : Nat) : Nat :=
  (if c.testBit 0 then getN bits 0 else bvNot ones (getN bits 0)) &&&
  (if c.testBit 1 then getN bits 1 else bvNot ones (getN bits 1)) &&&
  (if c.testBit 2 then getN bits 2 else bvNot ones (getN bits 2)) &&&
  (if c.testBit 3 then getN bits 3 else bvNot ones (getN bits 3))

def coverPairPlanes (slots : List (List Nat)) : List Nat :=
  (pairIndicesB 13).map fun ij => coverPairGo ij.1 ij.2 slots

/-- Bad intersections between two large slots carrying the same color.
This is exactly the pairwise fixed-slot collision checker restricted to large slots. -/
def largeLargeBadPlane (ones : Nat) (slots colors : List (List Nat)) : Nat :=
  pairwiseCollisionPlane ones slots colors

/-- Bad intersections between a large slot and an active round-robin implicit pair. -/
def largePairBadPlane (ones : Nat) (slots colors : List (List Nat)) (covers : List Nat) : Nat :=
  foldOrB ((List.range slots.length).flatMap fun si =>
    (pairIndicesB 13).zipIdx.map fun pxi =>
      let ij := pxi.1
      let qi := pxi.2
      let slot := slots.getD si []
      let hit := (getN slot ij.1) ||| (getN slot ij.2)
      let active := bvNot ones (covers.getD qi 0)
      hit &&& active &&&
        colorEqConstPlane ones (colors.getD si []) ((ij.1 + ij.2) % 13))

def cyclicBigBadPlane (ones : Nat) (slots colors : List (List Nat)) : Nat :=
  invalidColorsPlane ones colors |||
  largeLargeBadPlane ones slots colors |||
  largePairBadPlane ones slots colors (coverPairPlanes slots)

def digitLt13BadPlane (bits : List Nat) : Nat :=
  invalidColorPlane 0 bits

def permDigitsBadPlane (ones : Nat) (pd : List (List Nat)) : Nat :=
  invalidColorsPlane ones pd |||
  foldOrB ((pairIndicesB pd.length).map fun ab =>
    colorEqPlane ones (pd.getD ab.1 []) (pd.getD ab.2 []))

def permSelectPlanes (ones : Nat) (pd : List (List Nat)) : List (List Nat) :=
  (List.range 13).map fun x =>
    (List.range 13).map fun q =>
      colorEqConstPlane ones (pd.getD x []) q

def applyPermMaskPlanes (slots : List (List Nat)) (sel : List (List Nat)) : List (List Nat) :=
  slots.map fun slot =>
    (List.range 13).map fun q =>
      foldOrB ((List.range 13).map fun x =>
        (getN slot x) &&& (getN (sel.getD x []) q))

def cyclicBigPlaneOK (ones : Nat) (slots colors : List (List Nat)) : Bool :=
  cyclicBigBadPlane ones slots colors == 0

def cyclicBigPlaneOKOfRaw (ones : Nat) (rawSlots : List (List Nat)) (pd : List (List Nat)) (colors : List (List Nat)) : Bool :=
  permDigitsBadPlane ones pd == 0 &&
    cyclicBigPlaneOK ones (applyPermMaskPlanes rawSlots (permSelectPlanes ones pd)) colors


/-- Bits in the half-open interval `[lo,hi)`. -/
def runPlane (lo hi : Nat) : Nat := (1 <<< hi) - (1 <<< lo)

/-- Reconstruct a bitplane from half-open one-runs. -/
def planesOfRuns : List (Nat × Nat) → Nat
  | [] => 0
  | (lo,hi) :: rs => runPlane lo hi ||| planesOfRuns rs

/-- Lane-wise conjunction of bitplanes, with `ones` as the empty conjunction. -/
def foldAndB (ones : Nat) : List Nat → Nat
  | [] => ones
  | x :: xs => x &&& foldAndB ones xs

/-- Coverage matrix indexed directly by vertex pairs. -/
def coverMatrixPlanes (slots : List (List Nat)) : List (List Nat) :=
  (List.range 13).map fun x =>
    (List.range 13).map fun z => coverPairGo x z slots

/-- Plane-wise colors available to one large slot under cyclic partner coverage. -/
def availableColorPlanes (ones : Nat) (covers : List (List Nat)) (slot : List Nat) : List Nat :=
  (List.range 13).map fun c =>
    foldAndB ones ((List.range 13).map fun x =>
      let z := (c + 13 - x) % 13
      let covered := if z = x then ones else (covers.getD x []).getD z 0
      bvNot ones (getN slot x) ||| covered)

/-- Choose the least available color in each lane, avoiding the per-color conflict planes. -/
def choosePriorityPlanes (ones : Nat) : List Nat → List Nat → Nat → List Nat
  | [], _, _ => []
  | _, [], _ => []
  | a :: avs, bad :: bads, chosen =>
      let take := a &&& bvNot ones bad &&& bvNot ones chosen
      take :: choosePriorityPlanes ones avs bads (chosen ||| take)

/-- Nonempty-intersection matrix between large slots. -/
def slotInterMatrixPlanes (slots : List (List Nat)) : List (List Nat) :=
  slots.map fun a => slots.map fun b => interObject a b

/-- Sequential plane-wise reconstruction of the deterministic cyclic greedy color assignment.
The result is a one-hot color selector list for each slot. -/
def greedyAssignGo (ones : Nat) (avs inters : List (List Nat)) :
    Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | fuel+1, acc =>
      let si := acc.length
      let conflict := (List.range 13).map fun c =>
        foldOrB ((List.range si).map fun j =>
          ((inters.getD si []).getD j 0) &&& ((acc.getD j []).getD c 0))
      let chosen := choosePriorityPlanes ones (avs.getD si []) conflict 0
      greedyAssignGo ones avs inters fuel (acc ++ [chosen])

/-- Encode a one-hot color selector as four color bitplanes. -/
def oneHotColorPlanes (chosen : List Nat) : List Nat :=
  (List.range 4).map fun b =>
    foldOrB ((List.range 13).map fun c =>
      if c.testBit b then getN chosen c else 0)

/-- Reconstruct the certificate's deterministic greedy colors instead of storing them. -/
def greedyColorPlanes (ones : Nat) (slots : List (List Nat)) : List (List Nat) :=
  let covers := coverMatrixPlanes slots
  let avs := slots.map fun slot => availableColorPlanes ones covers slot
  let inters := slotInterMatrixPlanes slots
  (greedyAssignGo ones avs inters slots.length []).map oneHotColorPlanes

theorem length_greedyAssignGo (ones : Nat) (avs inters : List (List Nat)) :
    ∀ fuel acc, (greedyAssignGo ones avs inters fuel acc).length = acc.length + fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro acc
      rfl
  | succ fuel ih =>
      intro acc
      simp [greedyAssignGo, ih, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem length_greedyColorPlanes (ones : Nat) (slots : List (List Nat)) :
    (greedyColorPlanes ones slots).length = slots.length := by
  simp [greedyColorPlanes, length_greedyAssignGo]



end BitplaneCyclicColoringCompute

/-! inlined from CyclicPairColoringBackbone -/

/-!
# Cyclic pair-coloring backbones

This file isolates the arithmetic backbone behind the cyclic round-robin and split-coloring
constructions.  It does not color large blocks; it only proves the reusable properties of the
natural colorings of pair edges.

For twelve labelled points, the color of `{x,y}` is `x+y+1` modulo twelve.  This coloring is
proper at every vertex and automatically satisfies the split alternative: after an unordered
pair is ordered as `x<y`, its color is either below both endpoint labels or at least both
endpoint labels.

For thirteen points, the color of `{x,y}` is `x+y` modulo thirteen.  At vertex `x`, the only
color absent from incident pair edges is the color `x+x` of the nonexistent loop.  Because two
is invertible modulo thirteen, these missing colors are distinct at distinct vertices.
-/

namespace CyclicPairColoringBackbone

/-- The cyclic color of a pair of twelve points, using zero-based vertex and color indices. -/
def cycColor12 (x y : Fin 12) : Fin 12 := x + y + 1

/-- The cyclic color of a pair of thirteen points, using zero-based vertex and color indices. -/
def cycColor13 (x y : Fin 13) : Fin 13 := x + y

/-- At vertex `x`, the color missing from all pair edges is the color of the nonexistent loop
`{x,x}`. -/
def missingColor13 (x : Fin 13) : Fin 13 := x + x

theorem cycColor12_val (x y : Fin 12) :
    (cycColor12 x y).val = (x.val + y.val + 1) % 12 := by
  rw [cycColor12, Fin.val_add, Fin.val_add]
  simp

theorem cycColor13_val (x y : Fin 13) :
    (cycColor13 x y).val = (x.val + y.val) % 13 := by
  rw [cycColor13, Fin.val_add]

theorem missingColor13_val (x : Fin 13) :
    (missingColor13 x).val = (x.val + x.val) % 13 := by
  rw [missingColor13, Fin.val_add]

/-- The twelve-point cyclic pair coloring is proper at each vertex. -/
theorem cycColor12_left_proper (x y z : Fin 12) (hyz : y ≠ z) :
    cycColor12 x y ≠ cycColor12 x z := by
  intro h
  have hv := congrArg Fin.val h
  rw [cycColor12_val, cycColor12_val] at hv
  have hyb : y.val < 12 := y.isLt
  have hzb : z.val < 12 := z.isLt
  have : y.val = z.val := by omega
  exact hyz (Fin.ext this)

/-- The twelve-point cyclic pair coloring satisfies the split-coloring alternative on every
ordered pair `x<y`: either both endpoint labels are strictly above the color, or both endpoint
labels are at most the color.  Vertex labels are one-based, as in the split-coloring literature. -/
theorem cycColor12_split (x y : Fin 12) (hxy : x < y) :
    min (x.val + 1) (y.val + 1) > (cycColor12 x y).val ∨
      max (x.val + 1) (y.val + 1) ≤ (cycColor12 x y).val := by
  rw [cycColor12_val]
  have hxlt : x.val < y.val := hxy
  have hyb : y.val < 12 := y.isLt
  have hxb : x.val < 12 := x.isLt
  have hmin : min (x.val + 1) (y.val + 1) = x.val + 1 := by omega
  have hmax : max (x.val + 1) (y.val + 1) = y.val + 1 := by omega
  rw [hmin, hmax]
  by_cases hsum : x.val + y.val + 1 < 12
  · right
    rw [Nat.mod_eq_of_lt hsum]
    omega
  · left
    have hmod : (x.val + y.val + 1) % 12 = x.val + y.val + 1 - 12 := by omega
    rw [hmod]
    omega

/-- The thirteen-point cyclic pair coloring is proper at each vertex. -/
theorem cycColor13_left_proper (x y z : Fin 13) (hyz : y ≠ z) :
    cycColor13 x y ≠ cycColor13 x z := by
  intro h
  have hv := congrArg Fin.val h
  rw [cycColor13_val, cycColor13_val] at hv
  have hyb : y.val < 13 := y.isLt
  have hzb : z.val < 13 := z.isLt
  have : y.val = z.val := by omega
  exact hyz (Fin.ext this)

/-- The loop colors missing at the thirteen vertices are all distinct. -/
theorem missingColor13_injective (x y : Fin 13)
    (h : missingColor13 x = missingColor13 y) : x = y := by
  have hv := congrArg Fin.val h
  rw [missingColor13_val, missingColor13_val] at hv
  have hxb : x.val < 13 := x.isLt
  have hyb : y.val < 13 := y.isLt
  have : x.val = y.val := by omega
  exact Fin.ext this

/-- The color missing at `x` does not occur on any pair edge incident with `x`. -/
theorem cycColor13_ne_missingColor13 (x y : Fin 13) (hxy : y ≠ x) :
    cycColor13 x y ≠ missingColor13 x := by
  rw [missingColor13]
  exact cycColor13_left_proper x y x hxy


end CyclicPairColoringBackbone

/-! inlined from CyclicCoveredRoundRobinGlue -/

/-!
# Cyclic round-robin glue for large blocks

A color class of the thirteen-point cyclic pair coloring consists of pairs `{x, c-x}`.  Thus a
large block can safely receive cyclic color `c` exactly when, for every vertex `x` of the block,
the partner `c-x` either is `x` itself or is covered together with `x` by some large block.
Otherwise the pair edge from `x` to its outside partner would still be present and would
conflict with the large block.

This file formalizes that glue.  It reduces the cyclic round-robin construction of a full proper
coloring to the remaining problem of assigning a safe cyclic color to every large block, with
distinct colors on intersecting large blocks.
-/

namespace LowcliqueCyclicRoundRobinGlue

open Finset
open scoped Classical
open CyclicPairColoringBackbone

/-- The cyclic partner of `x` in color class `c`. -/
def cyclicPartner13 (c x : Fin 13) : Fin 13 := c - x

/-- A large block is safe for cyclic color `c` when no vertex has its color-`c` partner outside
the block. -/
def cyclicCoveredSafeColor (L : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) (c : Fin 13) : Prop :=
  ∀ x ∈ B, cyclicPartner13 c x = x ∨ ∃ D ∈ L, x ∈ D ∧ cyclicPartner13 c x ∈ D

theorem cycColor13_partner (c x : Fin 13) :
    cycColor13 x (cyclicPartner13 c x) = c := by
  rw [cycColor13, cyclicPartner13]
  omega

theorem cyclicPartner13_involutive (c x : Fin 13) :
    cyclicPartner13 c (cyclicPartner13 c x) = x := by
  rw [cyclicPartner13, cyclicPartner13]
  omega

theorem eq_pair_of_card_two_of_mem_of_mem {e : Finset (Fin 13)} (he : e.card = 2)
    {x y : Fin 13} (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) :
    e = {x, y} := by
  classical
  have hsub : ({x, y} : Finset (Fin 13)) ⊆ e := by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hcardxy : ({x, y} : Finset (Fin 13)).card = 2 := by simp [hxy]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- If pair edges are colored by the thirteen-point cyclic rule, pair edges intersecting at a
vertex receive distinct colors. -/
theorem cyclic_pair_color_proper
    (P : Finset (Finset (Fin 13))) (cp : Finset (Fin 13) → Fin 13)
    (hpair : ∀ e ∈ P, e.card = 2)
    (hcp : ∀ e ∈ P, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → cp e = cycColor13 x y)
    {e f : Finset (Fin 13)} (heP : e ∈ P) (hfP : f ∈ P)
    (hef : e ≠ f) (hmeet : (e ∩ f).Nonempty) :
    cp e ≠ cp f := by
  classical
  obtain ⟨x, hx⟩ := hmeet
  have hxe : x ∈ e := (Finset.mem_inter.mp hx).1
  have hxf : x ∈ f := (Finset.mem_inter.mp hx).2
  obtain ⟨y, hye, hyx⟩ := Finset.exists_mem_ne (by rw [hpair e heP]; norm_num) x
  have hye' : y ∈ e := hye
  obtain ⟨z, hzf, hzx⟩ := Finset.exists_mem_ne (by rw [hpair f hfP]; norm_num) x
  have hxe' : x ∈ e := hxe
  have hxf' : x ∈ f := hxf
  have hepair := eq_pair_of_card_two_of_mem_of_mem (hpair e heP) hyx.symm hxe' hye'
  have hfpair := eq_pair_of_card_two_of_mem_of_mem (hpair f hfP) hzx.symm hxf' hzf
  have hyz : y ≠ z := by
    intro h
    subst z
    have : e = f := by rw [hepair, hfpair]
    exact hef this
  rw [hcp e heP x hxe' y hye' hyx.symm, hcp f hfP x hxf' z hzf hzx.symm]
  exact cycColor13_left_proper x y z hyz

/-- Cyclic round-robin glue.  Given large blocks carrying pairwise proper safe cyclic colors,
and pair blocks carrying the cyclic pair coloring, the combined large/pair family is properly
colored.  The hypothesis `hnotinside` says exactly that no residual pair edge is already covered
inside a large block. -/
theorem exists_coloring_of_cyclicCoveredSafe_largeColors
    (L P : Finset (Finset (Fin 13)))
    (cl cp : Finset (Fin 13) → Fin 13)
    (hpair : ∀ e ∈ P, e.card = 2)
    (hcp : ∀ e ∈ P, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → cp e = cycColor13 x y)
    (hsafe : ∀ B ∈ L, cyclicCoveredSafeColor L B (cl B))
    (hlargeproper : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty → cl A ≠ cl B)
    (hnotinside : ∀ B ∈ L, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → {x, y} ∉ P) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L ∪ P, ∀ b ∈ L ∪ P, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  use fun a => if a ∈ L then cl a else cp a
  intro a ha b hb hne hmeet
  change (if a ∈ L then cl a else cp a) ≠ (if b ∈ L then cl b else cp b)
  have ha' : a ∈ L ∨ a ∈ P := by simpa [Finset.mem_union] using ha
  have hb' : b ∈ L ∨ b ∈ P := by simpa [Finset.mem_union] using hb
  by_cases haL : a ∈ L
  · by_cases hbL : b ∈ L
    · rw [if_pos haL, if_pos hbL]
      exact hlargeproper a haL b hbL hne hmeet
    · rw [if_pos haL, if_neg hbL]
      have hbP : b ∈ P := by
        rcases hb' with hbL' | hbP'
        · exact False.elim (hbL hbL')
        · exact hbP'
      obtain ⟨x, hx⟩ := hmeet
      have hxa : x ∈ a := (Finset.mem_inter.mp hx).1
      have hxb : x ∈ b := (Finset.mem_inter.mp hx).2
      obtain ⟨y, hyb, hyx⟩ := Finset.exists_mem_ne (by rw [hpair b hbP]; norm_num) x
      have hxb' : x ∈ b := hxb
      have hbpair := eq_pair_of_card_two_of_mem_of_mem (hpair b hbP) hyx.symm hxb' hyb
      intro hcolors
      have hcpb : cp b = cycColor13 x y := hcp b hbP x hxb' y hyb hyx.symm
      have hycolor : cycColor13 x y = cl a := by
        rw [← hcpb]
        exact hcolors.symm
      have hpartner : y = cyclicPartner13 (cl a) x := by
        have hp : cycColor13 x y = cycColor13 x (cyclicPartner13 (cl a) x) := by
          rw [hycolor, cycColor13_partner]
        by_cases hp2 : y = cyclicPartner13 (cl a) x
        · exact hp2
        · have hneproper := cycColor13_left_proper x y (cyclicPartner13 (cl a) x) hp2
          exact False.elim (hneproper hp)
      have hpinside := hsafe a haL x hxa
      rcases hpinside with hloop | ⟨D, hDL, hxD, hpartnerD⟩
      · rw [hpartner, hloop] at hyx
        exact hyx rfl
      · have hyD : y ∈ D := by
          rw [← hpartner] at hpartnerD
          exact hpartnerD
        have hnotinP : ({x, y} : Finset (Fin 13)) ∉ P :=
          hnotinside D hDL x hxD y hyD hyx.symm
        rw [← hbpair] at hnotinP
        exact hnotinP hbP
  · by_cases hbL : b ∈ L
    · rw [if_neg haL, if_pos hbL]
      have haP : a ∈ P := by
        rcases ha' with haL' | haP'
        · exact False.elim (haL haL')
        · exact haP'
      obtain ⟨x, hx⟩ := hmeet
      have hxa : x ∈ a := (Finset.mem_inter.mp hx).1
      have hxb : x ∈ b := (Finset.mem_inter.mp hx).2
      obtain ⟨y, hya, hyx⟩ := Finset.exists_mem_ne (by rw [hpair a haP]; norm_num) x
      have hxa' : x ∈ a := hxa
      have hapair := eq_pair_of_card_two_of_mem_of_mem (hpair a haP) hyx.symm hxa' hya
      intro hcolors
      have hcpa : cp a = cycColor13 x y := hcp a haP x hxa' y hya hyx.symm
      have hycolor : cycColor13 x y = cl b := by
        rw [← hcpa]
        exact hcolors
      have hpartner : y = cyclicPartner13 (cl b) x := by
        have hp : cycColor13 x y = cycColor13 x (cyclicPartner13 (cl b) x) := by
          rw [hycolor, cycColor13_partner]
        by_cases hp2 : y = cyclicPartner13 (cl b) x
        · exact hp2
        · have hneproper := cycColor13_left_proper x y (cyclicPartner13 (cl b) x) hp2
          exact False.elim (hneproper hp)
      have hpinside := hsafe b hbL x hxb
      rcases hpinside with hloop | ⟨D, hDL, hxD, hpartnerD⟩
      · rw [hpartner, hloop] at hyx
        exact hyx rfl
      · have hyD : y ∈ D := by
          rw [← hpartner] at hpartnerD
          exact hpartnerD
        have hnotinP : ({x, y} : Finset (Fin 13)) ∉ P :=
          hnotinside D hDL x hxD y hyD hyx.symm
        rw [← hapair] at hnotinP
        exact hnotinP haP
    · rw [if_neg haL, if_neg hbL]
      have haP : a ∈ P := by
        rcases ha' with haL' | haP'
        · exact False.elim (haL haL')
        · exact haP'
      have hbP : b ∈ P := by
        rcases hb' with hbL' | hbP'
        · exact False.elim (hbL hbL')
        · exact hbP'
      exact cyclic_pair_color_proper P cp hpair hcp haP hbP hne hmeet


end LowcliqueCyclicRoundRobinGlue

/-! inlined from CyclicLargePairReflection -/

/-!
Lane-bit reflection for the optimized cyclic large/pair collision plane.
-/

namespace CyclicLargePairReflection

open BitplaneFixedColoringReflection BitplaneLaneVaryingPerm
open BitplaneCyclicColoringCompute
open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic E19Split
open CyclicPairColoringBackbone LowcliqueCyclicRoundRobinGlue

theorem lor_eq_zero_iff {a b : Nat} : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
    · have hi := congrArg (fun x : Nat => x.testBit i) h
      rw [Nat.testBit_or] at hi
      simp at hi
      exact by simpa using hi.1
    · have hi := congrArg (fun x : Nat => x.testBit i) h
      rw [Nat.testBit_or] at hi
      simp at hi
      exact by simpa using hi.2
  · intro h
    simp [h.1, h.2]

theorem laneBit_foldOrB_false_all (xs : List Nat) (lane : Nat)
    (h : laneBit (foldOrB xs) lane = false) :
    ∀ x ∈ xs, laneBit x lane = false := by
  rw [laneBit_foldOrB] at h
  rw [List.any_eq_false] at h
  intro x hx
  have hn := h x hx
  cases hb : laneBit x lane
  · rfl
  · contradiction

theorem laneBit_colorEqConstPlane_eq_digitEqPlane {width lane : Nat} (hl : lane < width)
    (bits : List Nat) (x : Nat) :
    laneBit (colorEqConstPlane (fullMask width) bits x) lane =
      laneBit (digitEqPlane (fullMask width) bits x) lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold colorEqConstPlane digitEqPlane bvNot bn
  rw [show List.range 4 = [0,1,2,3] by rfl]
  simp [foldAnd, laneBit_land, hf, getN_eq_listGetD]
  ac_rfl

theorem laneBit_colorEqConstPlane_true_iff {width lane : Nat} (hl : lane < width)
    (bits : List Nat) (x : Nat) (hx : x < 16) :
    laneBit (colorEqConstPlane (fullMask width) bits x) lane = true ↔
      digitVal4 bits lane = x := by
  rw [laneBit_colorEqConstPlane_eq_digitEqPlane hl bits x]
  exact laneBit_digitEqPlane_iff hl bits x hx

theorem coverPairPlanes_getD_of_zip {slots : List (List Nat)} {ij : Nat × Nat} {qi : Nat}
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx) :
    (coverPairPlanes slots).getD qi 0 = coverPairGo ij.1 ij.2 slots := by
  have hs : (pairIndicesB 13)[qi]? = some ij := by
    have hz := (List.mem_zipIdx_iff_getElem?.mp hzip)
    simpa using hz
  obtain ⟨hq, hget⟩ := List.getElem?_eq_some_iff.mp hs
  unfold coverPairPlanes
  have hqmap : qi < ((pairIndicesB 13).map fun ij => coverPairGo ij.1 ij.2 slots).length := by
    simpa using hq
  rw [List.getD_eq_getElem _ 0 hqmap]
  rw [List.getElem_map]
  exact congrArg (fun x => coverPairGo x.1 x.2 slots) hget

theorem largePairBad_item_false {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat)) (covers : List Nat)
    (hzero : laneBit (largePairBadPlane (fullMask width) slots colors covers) lane = false)
    {si qi : Nat} {ij : Nat × Nat}
    (hsi : si < slots.length)
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx) :
    laneBit
      ((((getN (slots.getD si []) ij.1) ||| (getN (slots.getD si []) ij.2)) &&&
        bvNot (fullMask width) (covers.getD qi 0)) &&&
        colorEqConstPlane (fullMask width) (colors.getD si []) ((ij.1 + ij.2) % 13))
      lane = false := by
  unfold largePairBadPlane at hzero
  apply laneBit_foldOrB_false_all _ lane hzero
  rw [List.mem_flatMap]
  refine ⟨si, List.mem_range.mpr hsi, ?_⟩
  rw [List.mem_map]
  refine ⟨(ij, qi), hzip, ?_⟩
  rfl

theorem digit_ne_of_largePairBad_hit_active {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat)) (covers : List Nat)
    (hzero : laneBit (largePairBadPlane (fullMask width) slots colors covers) lane = false)
    {si qi : Nat} {ij : Nat × Nat}
    (hsi : si < slots.length)
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx)
    (hhit : laneBit ((getN (slots.getD si []) ij.1) ||| (getN (slots.getD si []) ij.2)) lane = true)
    (hactive : laneBit (bvNot (fullMask width) (covers.getD qi 0)) lane = true) :
    digitVal4 (colors.getD si []) lane ≠ (ij.1 + ij.2) % 13 := by
  have hitem := largePairBad_item_false hl slots colors covers hzero hsi hzip
  intro heq
  have hcol : laneBit (colorEqConstPlane (fullMask width) (colors.getD si [])
      ((ij.1 + ij.2) % 13)) lane = true := by
    apply (laneBit_colorEqConstPlane_true_iff hl (colors.getD si [])
      ((ij.1 + ij.2) % 13) (by omega : (ij.1 + ij.2) % 13 < 16)).mpr
    exact heq
  rw [laneBit_land, laneBit_land] at hitem
  simp at hitem
  have hcf := hitem hhit hactive
  have hcf0 : laneBit (colorEqConstPlane (fullMask width) (colors.getD si []) ((ij.1 + ij.2) % 13)) lane = false := hcf
  rw [hcf0] at hcol
  contradiction


theorem pair_mem_of_zip {ij : Nat × Nat} {qi : Nat}
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx) :
    ij.1 < 13 ∧ ij.1 < ij.2 ∧ ij.2 < 13 := by
  have hs : (pairIndicesB 13)[qi]? = some ij := by
    have hz := (List.mem_zipIdx_iff_getElem?.mp hzip)
    simpa using hz
  obtain ⟨hq, hget⟩ := List.getElem?_eq_some_iff.mp hs
  have hmem : ij ∈ pairIndicesB 13 := by
    rw [← hget]
    exact List.getElem_mem hq
  have hmemr : ij ∈ rowIndexPairsB 13 := by
    change ij ∈ pairIndicesB 13
    exact hmem
  exact mem_rowIndexPairsB.mp hmemr

theorem active_of_coverCount_zero {width lane qi : Nat} {ij : Nat × Nat}
    (hl : lane < width) (slots : List (List Nat)) (covers : List Nat)
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx)
    (hcovers : covers = coverPairPlanes slots)
    (hcover : coverCount (laneMasksOfPlanes slots lane) (pairMask (ij.1, ij.2)) = 0) :
    laneBit (bvNot (fullMask width) (covers.getD qi 0)) lane = true := by
  have hb := pair_mem_of_zip hzip
  have hactive0 : laneBit (bvNot (fullMask width) (coverPairGo ij.1 ij.2 slots)) lane = true :=
    (pairSlot_active_iff_coverCount_zero (bigSlots := slots) hl
      (by omega : ij.1 < 13) (by omega : ij.2 < 13)).mpr hcover
  have hceq := coverPairPlanes_getD_of_zip (slots:=slots) hzip
  rw [hcovers, hceq]
  exact hactive0

theorem endpoint_mem_of_largePair_hit {width lane si : Nat} {ij : Nat × Nat}
    (slots : List (List Nat))
    (hhit : laneBit ((getN (slots.getD si []) ij.1) |||
      (getN (slots.getD si []) ij.2)) lane = true)
    (hpair : ij.1 < ij.2 ∧ ij.2 < 13) :
    (⟨ij.1, by omega⟩ : Fin 13) ∈ laneLineC (slots.getD si []) lane ∨
      (⟨ij.2, by omega⟩ : Fin 13) ∈ laneLineC (slots.getD si []) lane := by
  rw [laneBit_lor, Bool.or_eq_true] at hhit
  rcases hhit with h | h
  · left
    exact (mem_laneLineC (slots.getD si []) lane ⟨ij.1, by omega⟩).mpr h
  · right
    exact (mem_laneLineC (slots.getD si []) lane ⟨ij.2, by omega⟩).mpr h

theorem digit_ne_of_largePairBad_uncovered_hit {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat)) (covers : List Nat)
    (hzero : laneBit (largePairBadPlane (fullMask width) slots colors covers) lane = false)
    {si qi : Nat} {ij : Nat × Nat}
    (hsi : si < slots.length)
    (hzip : (ij, qi) ∈ (pairIndicesB 13).zipIdx)
    (hcovers : covers = coverPairPlanes slots)
    (hcover : coverCount (laneMasksOfPlanes slots lane) (pairMask (ij.1, ij.2)) = 0)
    (hhit : laneBit ((getN (slots.getD si []) ij.1) |||
      (getN (slots.getD si []) ij.2)) lane = true) :
    digitVal4 (colors.getD si []) lane ≠ (ij.1 + ij.2) % 13 := by
  have hactive := active_of_coverCount_zero hl slots covers hzip hcovers hcover
  exact digit_ne_of_largePairBad_hit_active hl slots colors covers hzero hsi hzip hhit hactive




theorem zip_mem_of_mem_pairIndices {ij : Nat × Nat}
    (hmem : ij ∈ pairIndicesB 13) :
    ∃ qi, (ij, qi) ∈ (pairIndicesB 13).zipIdx := by
  rw [List.mem_iff_getElem?] at hmem
  obtain ⟨qi, hq⟩ := hmem
  refine ⟨qi, ?_⟩
  rw [List.mem_zipIdx_iff_getElem?]
  exact hq

theorem conflictVal_false_of_no_covering_slot (rows : List (List Nat)) (lane u v : Nat)
    (hno : ∀ lv ∈ rows, ¬
      ((laneBit (lv.getD u 0) lane = true) ∧ (laneBit (lv.getD v 0) lane = true))) :
    BitplaneScanLogic.conflictVal rows u v lane = false := by
  rw [BitplaneScanLogic.conflictVal, List.any_eq_false]
  intro lv hlv hctr
  rw [Bool.and_eq_true] at hctr
  exact hno lv hlv hctr




theorem pairMask_comm (i j : Nat) : pairMask (i, j) = pairMask (j, i) := by
  unfold pairMask bit
  rw [Nat.or_comm]

theorem cyclic_collision_impossible_ordered {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hzero : laneBit (largePairBadPlane (fullMask width) slots colors
      (coverPairPlanes slots)) lane = false)
    {si : Nat} (hsi : si < slots.length)
    {x y c : Fin 13} (hxy : x.val < y.val)
    (hcover : coverCount (laneMasksOfPlanes slots lane) (pairMask (x.val, y.val)) = 0)
    (hhitpair : laneBit ((getN (slots.getD si []) x.val) |||
      (getN (slots.getD si []) y.val)) lane = true)
    (hcol : digitVal4 (colors.getD si []) lane = c.val)
    (hsum : (x.val + y.val) % 13 = c.val) : False := by
  let ij : Nat × Nat := (x.val, y.val)
  have hmem : ij ∈ pairIndicesB 13 := by
    change ij ∈ rowIndexPairsB 13
    exact mem_rowIndexPairsB.mpr ⟨x.isLt, hxy, y.isLt⟩
  obtain ⟨qi, hzip⟩ := zip_mem_of_mem_pairIndices hmem
  have hhit : laneBit ((getN (slots.getD si []) ij.1) |||
      (getN (slots.getD si []) ij.2)) lane = true := by
    simpa [ij] using hhitpair
  have hne := digit_ne_of_largePairBad_uncovered_hit hl slots colors
    (coverPairPlanes slots) hzero hsi hzip rfl hcover hhit
  apply hne
  rw [hcol, hsum]

theorem cyclicPartner_covered_or_loop_of_largePairBad {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hzero : laneBit (largePairBadPlane (fullMask width) slots colors
      (coverPairPlanes slots)) lane = false)
    {si : Nat} (hsi : si < slots.length)
    {x c : Fin 13}
    (hx : x ∈ laneLineC (slots.getD si []) lane)
    (hcol : digitVal4 (colors.getD si []) lane = c.val) :
    cyclicPartner13 c x = x ∨
      ∃ lv ∈ slots, x ∈ laneLineC lv lane ∧ cyclicPartner13 c x ∈ laneLineC lv lane := by
  classical
  let y : Fin 13 := cyclicPartner13 c x
  by_cases hloop : y = x
  · exact Or.inl hloop
  · right
    by_contra hnone
    have hnoslots : ∀ lv ∈ slots, ¬
        ((laneBit (lv.getD x.val 0) lane = true) ∧
          (laneBit (lv.getD y.val 0) lane = true)) := by
      intro lv hlv hboth
      apply hnone
      refine ⟨lv, hlv, ?_, ?_⟩
      · rw [mem_laneLineC, getN_eq_listGetD]
        exact hboth.1
      · rw [mem_laneLineC, getN_eq_listGetD]
        exact hboth.2
    have hconf := conflictVal_false_of_no_covering_slot slots lane x.val y.val hnoslots
    have hcovxy : coverCount (laneMasksOfPlanes slots lane) (pairMask (x.val, y.val)) = 0 :=
      (coverCount_laneMasks_eq_zero_iff_not_conflict slots lane x y).mpr hconf
    have hsumxy : (x.val + y.val) % 13 = c.val := by
      have hp := congrArg Fin.val (cycColor13_partner c x)
      rw [cycColor13_val] at hp
      simpa [y] using hp
    have hne : x ≠ y := fun h => hloop h.symm
    by_cases hxy : x.val < y.val
    · exact cyclic_collision_impossible_ordered hl slots colors hzero hsi hxy hcovxy
        (by
          have hxbit : laneBit (getN (slots.getD si []) x.val) lane = true :=
            (mem_laneLineC (slots.getD si []) lane x).mp hx
          rw [laneBit_lor, Bool.or_eq_true]
          left
          exact hxbit)
        hcol hsumxy
    · have hyx : y.val < x.val := by
        have hvalne : x.val ≠ y.val := by
          intro hv
          exact hne (Fin.ext hv)
        omega
      have hcovyx : coverCount (laneMasksOfPlanes slots lane) (pairMask (y.val, x.val)) = 0 := by
        rw [← pairMask_comm x.val y.val]
        exact hcovxy
      have hsumyx : (y.val + x.val) % 13 = c.val := by
        rw [Nat.add_comm]
        exact hsumxy
      exact cyclic_collision_impossible_ordered hl slots colors hzero hsi hyx hcovyx
        (by
          have hxbit : laneBit (getN (slots.getD si []) x.val) lane = true :=
            (mem_laneLineC (slots.getD si []) lane x).mp hx
          rw [laneBit_lor, Bool.or_eq_true]
          right
          exact hxbit)
        hcol hsumyx




theorem bval_eq_toNat (b : Bool) : BitplaneCount4.bval b = b.toNat := by
  cases b <;> rfl

theorem laneColorCB_eq_digitVal4 (cb : List Nat) (lane : Nat) :
    laneColorCB cb lane = digitVal4 cb lane := by
  simp [laneColorCB, digitVal4, getN_eq_listGetD, bval_eq_toNat]

theorem laneLines_disjoint_of_largeLargeBad_zero {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hzero : largeLargeBadPlane (fullMask width) slots colors = 0)
    {si sj : Nat} (hsj : si < sj) (hj : sj < slots.length)
    (hcolor : digitVal4 (colors.getD si []) lane = digitVal4 (colors.getD sj []) lane) :
    laneLineC (slots.getD si []) lane ∩ laneLineC (slots.getD sj []) lane = ∅ := by
  have hp : pairwiseCollisionPlane (fullMask width) slots colors = 0 := hzero
  have hfalse := pairCollision_false_of_zero hl slots colors hp hsj hj
  have hclane : laneColorCB (colors.getD si []) lane = laneColorCB (colors.getD sj []) lane := by
    rw [laneColorCB_eq_digitVal4, laneColorCB_eq_digitVal4]
    exact hcolor
  exact inter_empty_of_pairCollision_false hl
    (slots.getD si []) (colors.getD si []) (slots.getD sj []) (colors.getD sj [])
    hfalse hclane

theorem digitVal_lt13_of_invalidColors_zero {width lane : Nat} (hl : lane < width)
    (colors : List (List Nat))
    (hzero : invalidColorsPlane (fullMask width) colors = 0)
    {si : Nat} (hi : si < colors.length) :
    digitVal4 (colors.getD si []) lane < 13 := by
  have hb := invalidColor_lt13_of_zero hl colors hzero hi
  rwa [← laneColorCB_eq_digitVal4]




end CyclicLargePairReflection

/-! inlined from PairColorChoice -/

namespace PairColorChoice
open CyclicPairColoringBackbone LowcliqueCyclicRoundRobinGlue
open scoped Classical

noncomputable def pairX (e : Finset (Fin 13)) : Fin 13 :=
  if h : e.card = 2 then Classical.choose (Finset.card_eq_two.mp h) else 0

noncomputable def pairY (e : Finset (Fin 13)) : Fin 13 :=
  if h : e.card = 2 then
    Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h))
  else 0

theorem pair_eq_endpoints (e : Finset (Fin 13)) (h : e.card = 2) :
    pairX e ≠ pairY e ∧ e = {pairX e, pairY e} := by
  unfold pairX pairY
  simp [h]
  exact Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp h))

noncomputable def pairColor (e : Finset (Fin 13)) : Fin 13 :=
  cycColor13 (pairX e) (pairY e)

theorem cycColor13_comm (x y : Fin 13) : cycColor13 x y = cycColor13 y x := by
  rw [cycColor13]
  exact add_comm x y

theorem pairColor_eq_of_mem (e : Finset (Fin 13)) (hcard : e.card = 2)
    {x y : Fin 13} (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    pairColor e = cycColor13 x y := by
  have hend := pair_eq_endpoints e hcard
  have hxyset : e = {x,y} := eq_pair_of_card_two_of_mem_of_mem hcard hxy hx hy
  have hp := hend.2
  rw [hp] at hxyset
  have hmemx : x ∈ ({pairX e, pairY e} : Finset (Fin 13)) := by
    rw [← hp]; exact hx
  have hmemy : y ∈ ({pairX e, pairY e} : Finset (Fin 13)) := by
    rw [← hp]; exact hy
  simp at hmemx hmemy
  rcases hmemx with rfl | rfl
  · rcases hmemy with rfl | rfl
    · contradiction
    · rfl
  · rcases hmemy with rfl | rfl
    · rw [pairColor, cycColor13_comm]
    · contradiction

end PairColorChoice

/-! inlined from CyclicPermReflectionMin -/

namespace CyclicPermReflectionMin

open BitplaneLaneVaryingPerm BitplaneCyclicColoringCompute BitplaneCompare4 BitplaneCount4 BitplaneScanLogic BitplaneFixedColoringReflection

theorem laneBit_colorEqConstPlane_eq_digitEqPlane {width lane : Nat} (hl : lane < width)
    (bits : List Nat) (x : Nat) :
    laneBit (colorEqConstPlane (fullMask width) bits x) lane =
      laneBit (digitEqPlane (fullMask width) bits x) lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold colorEqConstPlane digitEqPlane bvNot bn
  rw [show List.range 4 = [0,1,2,3] by rfl]
  simp [foldAnd, laneBit_land, hf, getN_eq_listGetD]
  ac_rfl


theorem digitLt13BadPlane_eq_digitInvalidPlane (bits : List Nat) :
    digitLt13BadPlane bits = digitInvalidPlane bits := by
  unfold digitLt13BadPlane invalidColorPlane digitInvalidPlane
  simp [getN_eq_listGetD]
  ac_rfl


theorem invalidColorPlane_eq_digitInvalidPlane (bits : List Nat) :
    invalidColorPlane 0 bits = digitInvalidPlane bits :=
  digitLt13BadPlane_eq_digitInvalidPlane bits

theorem invalidColorPlane_full_eq_digitInvalidPlane (full : Nat) (bits : List Nat) :
    invalidColorPlane full bits = digitInvalidPlane bits := by
  unfold invalidColorPlane digitInvalidPlane
  simp [getN_eq_listGetD]
  ac_rfl


theorem laneBit_bvNot {full x lane : Nat} (hf : laneBit full lane = true) :
    laneBit (bvNot full x) lane = !laneBit x lane := by
  have hf' : full.testBit lane = true := hf
  simp [bvNot, laneBit, hf']

theorem laneBit_colorEqPlane_eq_digitValueEqPlane {width lane : Nat} (hl : lane < width)
    (a b : List Nat) :
    laneBit (colorEqPlane (fullMask width) a b) lane =
      laneBit (digitValueEqPlane (fullMask width) a b) lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold colorEqPlane digitValueEqPlane eqPlane
  rw [show List.range 4 = [0,1,2,3] by rfl]
  simp [foldAnd, laneBit_land, laneBit_bn, laneBit_bvNot, hf, getN_eq_listGetD]


theorem bool_or_eq_false {a b : Bool} : (a || b) = false ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide

theorem laneBit_cyclicFoldOr (xs : List Nat) (lane : Nat) :
    laneBit (foldOrB xs) lane =
      xs.any (fun x => laneBit x lane) := by
  induction xs with
  | nil => simp [foldOrB, laneBit]
  | cons x xs ih => simp [foldOrB, laneBit_lor, ih]

theorem pairIndicesB_eq_rowIndexPairs (n : Nat) :
    pairIndicesB n = rowIndexPairs n := rfl

theorem permValidPlane_true_iff_permDigitsBadPlane_false {width lane : Nat} (hl : lane < width)
    (pd : List (List Nat)) :
    laneBit (permValidPlane (fullMask width) pd) lane = true ↔
      laneBit (permDigitsBadPlane (fullMask width) pd) lane = false := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold permValidPlane permDigitsBadPlane digitNePlane invalidColorsPlane
  rw [laneBit_foldAnd _ hf, List.all_append, Bool.and_eq_true, List.all_eq_true]
  rw [laneBit_lor, laneBit_cyclicFoldOr, laneBit_cyclicFoldOr, bool_or_eq_false]
  simp [List.all_eq_true, List.any_eq_false, invalidColorPlane_full_eq_digitInvalidPlane, pairIndicesB_eq_rowIndexPairs,
    laneBit_bn, hf, laneBit_colorEqPlane_eq_digitValueEqPlane hl]


theorem laneBit_permSelectPlanes_iff {width lane : Nat} (hl : lane < width)
    (pd : List (List Nat)) {x q : Nat} (hx : x < 13) (hq : q < 13) :
    laneBit ((((permSelectPlanes (fullMask width) pd).getD x []).getD q 0)) lane = true ↔
      digitVal4 (pd.getD x []) lane = q := by
  unfold permSelectPlanes
  have hxlen : x < ((List.range 13).map fun x =>
      (List.range 13).map fun q => colorEqConstPlane (fullMask width) (pd.getD x []) q).length := by
    simpa using hx
  rw [List.getD_eq_getElem _ [] hxlen]
  rw [List.getElem_map]
  have hxr : x < (List.range 13).length := by simpa using hx
  rw [List.getElem_range hxr]
  have hqlen : q < ((List.range 13).map fun q =>
      colorEqConstPlane (fullMask width) (pd.getD x []) q).length := by
    simpa using hq
  rw [List.getD_eq_getElem _ 0 hqlen]
  rw [List.getElem_map]
  have hqr : q < (List.range 13).length := by simpa using hq
  rw [List.getElem_range hqr]
  rw [laneBit_colorEqConstPlane_eq_digitEqPlane hl]
  exact laneBit_digitEqPlane_iff hl (pd.getD x []) q (by omega : q < 16)


theorem laneBit_applyPermMaskRow_eq_source {width lane : Nat} (hl : lane < width)
    (lv : List Nat) (pd : List (List Nat)) {x q : Nat} (hx : x < 13) (hq : q < 13)
    (hdigit : digitVal4 (pd.getD x []) lane = q)
    (hunique : ∀ x' < 13, digitVal4 (pd.getD x' []) lane = q → x' = x) :
    laneBit (foldOrB ((List.range 13).map fun x' =>
      (lv.getD x' 0) &&&
        (((permSelectPlanes (fullMask width) pd).getD x' []).getD q 0))) lane =
      laneBit (lv.getD x 0) lane := by
  rw [Bool.eq_iff_iff]
  rw [laneBit_cyclicFoldOr, List.any_map]
  constructor
  · intro hany
    rcases List.any_eq_true.mp hany with ⟨x', hxmem, hbit⟩
    have hx13 : x' < 13 := List.mem_range.mp hxmem
    simp only [Function.comp_apply] at hbit
    rw [laneBit_land, Bool.and_eq_true] at hbit
    have heq : digitVal4 (pd.getD x' []) lane = q :=
      (laneBit_permSelectPlanes_iff hl pd hx13 hq).mp hbit.2
    have hxeq : x' = x := hunique x' hx13 heq
    subst x'
    exact hbit.1
  · intro hsrc
    apply List.any_eq_true.mpr
    refine ⟨x, List.mem_range.mpr hx, ?_⟩
    change laneBit ((lv.getD x 0) &&&
      (((permSelectPlanes (fullMask width) pd).getD x []).getD q 0)) lane = true
    rw [laneBit_land, Bool.and_eq_true]
    constructor
    · exact hsrc
    · exact (laneBit_permSelectPlanes_iff hl pd hx hq).mpr hdigit


def applyPermMaskRowPlanes (lv : List Nat) (sel : List (List Nat)) : List Nat :=
  (List.range 13).map fun q =>
    foldOrB ((List.range 13).map fun x =>
      (lv.getD x 0) &&& ((sel.getD x []).getD q 0))

theorem laneLine_applyPermMaskRowPlanes_eq_image_of_digitEquiv {width lane : Nat} (hl : lane < width)
    (lv : List Nat) {pd : List (List Nat)} (hlen : pd.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pd) lane = true)
    (e : Fin 13 ≃ Fin 13)
    (he : ∀ z : Fin 13, (e z).val = digitVal4 (pd.getD z.val []) lane) :
    laneLine (applyPermMaskRowPlanes lv (permSelectPlanes (fullMask width) pd)) lane =
      (laneLine lv lane).map e.toEmbedding := by
  apply Finset.ext
  intro q
  let x : Fin 13 := e.symm q
  have hq13 : q.val < 13 := q.isLt
  have hx13 : x.val < 13 := x.isLt
  have hdigitx : digitVal4 (pd.getD x.val []) lane = q.val := by
    rw [← he x]
    change (e (e.symm q)).val = q.val
    rw [Equiv.apply_symm_apply]
  have hunique : ∀ x' < 13, digitVal4 (pd.getD x' []) lane = q.val → x' = x.val := by
    intro x' hx' hdig
    let xf : Fin 13 := ⟨x', hx'⟩
    have hexf : (e xf).val = q.val := by
      rw [he xf]
      exact hdig
    have heqfin : e xf = q := Fin.ext hexf
    have hxeq : xf = x := by
      apply e.injective
      rw [heqfin]
      exact (Equiv.apply_symm_apply e q).symm
    exact congrArg Fin.val hxeq
  unfold applyPermMaskRowPlanes
  have hqlen : q.val < ((List.range 13).map fun q =>
      foldOrB ((List.range 13).map fun x =>
        (lv.getD x 0) &&&
          (((permSelectPlanes (fullMask width) pd).getD x []).getD q 0))).length := by
    simpa using hq13
  rw [mem_laneLine]
  rw [List.getD_eq_getElem _ 0 hqlen]
  rw [List.getElem_map]
  have hqr : q.val < (List.range 13).length := by simpa using hq13
  rw [List.getElem_range hqr]
  rw [laneBit_applyPermMaskRow_eq_source hl lv pd hx13 hq13 hdigitx hunique]
  rw [← mem_laneLine lv lane x]
  constructor
  · intro hxmem
    exact Finset.mem_map.mpr ⟨x, hxmem, by change e (e.symm q) = q; rw [Equiv.apply_symm_apply]⟩
  · intro hmem
    rcases Finset.mem_map.mp hmem with ⟨y, hy, hyq⟩
    have hyfin : y = x := by
      apply e.injective
      rw [show e y = q from hyq]
      exact (Equiv.apply_symm_apply e q).symm
    rw [hyfin] at hy
    exact hy


theorem laneLine_applyPermMaskRowPlanes_eq_image {width lane : Nat} (hl : lane < width)
    (lv : List Nat) {pd : List (List Nat)} (hlen : pd.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pd) lane = true) :
    ∃ e : Fin 13 ≃ Fin 13,
      laneLine (applyPermMaskRowPlanes lv (permSelectPlanes (fullMask width) pd)) lane =
        (laneLine lv lane).map e.toEmbedding := by
  rcases exists_equiv_of_permValidPlane hl hlen hvalid with ⟨e, he⟩
  exact ⟨e, laneLine_applyPermMaskRowPlanes_eq_image_of_digitEquiv hl lv hlen hvalid e he⟩

theorem applyPermMaskPlanes_eq_map_row (slots : List (List Nat)) (sel : List (List Nat)) :
    applyPermMaskPlanes slots sel =
      slots.map fun lv => applyPermMaskRowPlanes lv sel := by
  simp [applyPermMaskPlanes, applyPermMaskRowPlanes, getN_eq_listGetD]

theorem laneLine_applyPermMaskPlanes_getD_eq_image_of_digitEquiv {width lane : Nat} (hl : lane < width)
    (slots : List (List Nat)) {pd : List (List Nat)} (hlen : pd.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pd) lane = true)
    (e : Fin 13 ≃ Fin 13)
    (he : ∀ z : Fin 13, (e z).val = digitVal4 (pd.getD z.val []) lane)
    {i : Nat} (hi : i < slots.length) :
    laneLine ((applyPermMaskPlanes slots (permSelectPlanes (fullMask width) pd)).getD i []) lane =
      (laneLine (slots.getD i []) lane).map e.toEmbedding := by
  rw [applyPermMaskPlanes_eq_map_row]
  have him : i < (slots.map fun lv => applyPermMaskRowPlanes lv (permSelectPlanes (fullMask width) pd)).length := by
    simpa using hi
  rw [List.getD_eq_getElem _ [] him]
  rw [List.getElem_map]
  have hslemi : slots.getD i [] = slots[i] := List.getD_eq_getElem slots [] hi
  rw [hslemi]
  exact laneLine_applyPermMaskRowPlanes_eq_image_of_digitEquiv hl slots[i] hlen hvalid e he




theorem laneLine_eq_laneLineC (lv : List Nat) (lane : Nat) :
    laneLine lv lane = laneLineC lv lane := by
  ext v
  simp [laneLine, laneLineC, getN_eq_listGetD]


end CyclicPermReflectionMin

/-! semantic completion mini -/
namespace CompletionMaskReconstructionMin

open Finset
open scoped Classical

def uncoveredPairLines (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  ((Finset.univ : Finset (Fin 13)).powersetCard 2).filter fun e =>
    ∀ A ∈ B, ¬ e ⊆ A

def semanticPairCompletion (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  B ∪ uncoveredPairLines B

theorem map_map_symm_eq (e : Fin 13 ≃ Fin 13) (x : Finset (Fin 13)) :
    (x.map e.symm.toEmbedding).map e.toEmbedding = x := by
  ext v
  simp

/-- Uncovered pair-lines are equivariant under vertex relabelling. -/

theorem uncoveredPairLines_image_equiv (e : Fin 13 ≃ Fin 13)
    (B : Finset (Finset (Fin 13))) :
    uncoveredPairLines (B.image (Finset.map e.toEmbedding)) =
      (uncoveredPairLines B).image (Finset.map e.toEmbedding) := by
  classical
  ext x
  constructor
  · intro hx
    rw [uncoveredPairLines, Finset.mem_filter] at hx
    let y := x.map e.symm.toEmbedding
    have hy2raw : y ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := by
      have hx2 : x ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hx.1
      have hxcard : x.card = 2 := by
        have : x ⊆ (Finset.univ : Finset (Fin 13)) ∧ x.card = 2 := by simpa using hx2
        exact this.2
      have hycard : y.card = 2 := by
        dsimp [y]
        rw [Finset.card_map]
        exact hxcard
      simp [hycard]
    have hyunc : ∀ A ∈ B, ¬ y ⊆ A := by
      intro A hA hysub
      have hmapsub : y.map e.toEmbedding ⊆ A.map e.toEmbedding :=
        (Finset.map_subset_map).mpr hysub
      have hxeq : y.map e.toEmbedding = x := by
        dsimp [y]
        exact map_map_symm_eq e x
      rw [hxeq] at hmapsub
      exact hx.2 (A.map e.toEmbedding) (Finset.mem_image.mpr ⟨A,hA,rfl⟩) hmapsub
    apply Finset.mem_image.mpr
    refine ⟨y, ?_, ?_⟩
    · rw [uncoveredPairLines, Finset.mem_filter]
      exact ⟨hy2raw, hyunc⟩
    · dsimp [y]
      exact map_map_symm_eq e x
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [uncoveredPairLines, Finset.mem_filter] at hy
    rw [uncoveredPairLines, Finset.mem_filter]
    constructor
    · have hy2 : y ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hy.1
      have hycard : y.card = 2 := by
        have : y ⊆ (Finset.univ : Finset (Fin 13)) ∧ y.card = 2 := by simpa using hy2
        exact this.2
      simp [Finset.card_map, hycard]
    · intro A' hA' hsub
      rw [Finset.mem_image] at hA'
      rcases hA' with ⟨A,hA,rfl⟩
      have hysub : y ⊆ A :=
        (Finset.map_subset_map (f := e.toEmbedding) (s₁ := y) (s₂ := A)).mp hsub
      exact hy.2 A hA hysub


theorem semanticPairCompletion_image_equiv (e : Fin 13 ≃ Fin 13)
    (B : Finset (Finset (Fin 13))) :
    semanticPairCompletion (B.image (Finset.map e.toEmbedding)) =
      (semanticPairCompletion B).image (Finset.map e.toEmbedding) := by
  unfold semanticPairCompletion
  rw [uncoveredPairLines_image_equiv, Finset.image_union]


end CompletionMaskReconstructionMin


/-! inlined PlaneSlotColoringGlue -/

namespace PlaneSlotColoringGlue

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic E19Split E19AtomicMask
open CyclicPairColoringBackbone LowcliqueCyclicRoundRobinGlue PairColorChoice BitplaneCyclicColoringCompute BitplaneFixedColoringReflection BitplaneLaneVaryingPerm CompletionMaskReconstructionMin

theorem cyclicBigBad_parts_zero {ones : Nat} (slots colors : List (List Nat))
    (hzero : cyclicBigBadPlane ones slots colors = 0) :
    invalidColorsPlane ones colors = 0 ∧
    largeLargeBadPlane ones slots colors = 0 ∧
    largePairBadPlane ones slots colors (coverPairPlanes slots) = 0 := by
  unfold cyclicBigBadPlane at hzero
  have hsplit := (CyclicLargePairReflection.lor_eq_zero_iff.mp hzero)
  rcases hsplit with ⟨hab, hpair⟩
  exact ⟨(CyclicLargePairReflection.lor_eq_zero_iff.mp hab).1,
    (CyclicLargePairReflection.lor_eq_zero_iff.mp hab).2, hpair⟩

def slotLineFamily (slots : List (List Nat)) (lane : Nat) : Finset (Finset (Fin 13)) :=
  (Finset.univ : Finset (Fin slots.length)).image fun si =>
    laneLineC (slots.getD si.val []) lane

theorem mem_slotLineFamily (slots : List (List Nat)) (lane : Nat) (A : Finset (Fin 13)) :
    A ∈ slotLineFamily slots lane ↔
      ∃ si : Fin slots.length, laneLineC (slots.getD si.val []) lane = A := by
  simp [slotLineFamily]

noncomputable def slotColor (slots colors : List (List Nat)) (lane : Nat)
    (A : Finset (Fin 13)) : Fin 13 :=
  if h : A ∈ slotLineFamily slots lane then
    let si := Classical.choose ((mem_slotLineFamily slots lane A).mp h)
    ⟨(digitVal4 (colors.getD si.val []) lane) % 13, Nat.mod_lt _ (by omega)⟩
  else 0

theorem slotColor_val_of_mem {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hinv : invalidColorsPlane (fullMask width) colors = 0)
    (hlen : colors.length = slots.length)
    {A : Finset (Fin 13)} (hA : A ∈ slotLineFamily slots lane) :
    (slotColor slots colors lane A).val =
      digitVal4 (colors.getD (Classical.choose ((mem_slotLineFamily slots lane A).mp hA)).val []) lane := by
  unfold slotColor
  rw [dif_pos hA]
  have hi : (Classical.choose ((mem_slotLineFamily slots lane A).mp hA)).val < colors.length := by
    rw [hlen]
    exact (Classical.choose ((mem_slotLineFamily slots lane A).mp hA)).isLt
  have hlt := CyclicLargePairReflection.digitVal_lt13_of_invalidColors_zero hl colors hinv hi
  have hlt0 : digitVal4 (colors[(Classical.choose ((mem_slotLineFamily slots lane A).mp hA)).val]?.getD []) lane < 13 := hlt
  exact Nat.mod_eq_of_lt hlt0


theorem slotLine_mem_of_list_mem (slots : List (List Nat)) (lane : Nat) {lv : List Nat}
    (hlv : lv ∈ slots) :
    laneLineC lv lane ∈ slotLineFamily slots lane := by
  rw [List.mem_iff_getElem] at hlv
  obtain ⟨i, hi, rfl⟩ := hlv
  rw [mem_slotLineFamily]
  use ⟨i, hi⟩
  congr 1
  simp [List.getD, List.getElem?_eq_getElem hi]

theorem slotLine_rep_spec (slots : List (List Nat)) (lane : Nat)
    {A : Finset (Fin 13)} (hA : A ∈ slotLineFamily slots lane) :
    laneLineC (slots.getD (Classical.choose ((mem_slotLineFamily slots lane A).mp hA)).val []) lane = A :=
  Classical.choose_spec ((mem_slotLineFamily slots lane A).mp hA)



theorem slotColor_cyclicCoveredSafe {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hpairzero : largePairBadPlane (fullMask width) slots colors (coverPairPlanes slots) = 0)
    (hinv : invalidColorsPlane (fullMask width) colors = 0)
    (hlen : colors.length = slots.length)
    {B : Finset (Fin 13)} (hB : B ∈ slotLineFamily slots lane) :
    cyclicCoveredSafeColor (slotLineFamily slots lane) B (slotColor slots colors lane B) := by
  intro x hxB
  let wit := (mem_slotLineFamily slots lane B).mp hB
  let si : Fin slots.length := Classical.choose wit
  have hrep : laneLineC (slots.getD si.val []) lane = B := by
    simpa [wit, si] using slotLine_rep_spec slots lane hB
  have hxline : x ∈ laneLineC (slots.getD si.val []) lane := by
    rw [hrep]
    exact hxB
  have hcolval := slotColor_val_of_mem hl slots colors hinv hlen hB
  have hcol : digitVal4 (colors.getD si.val []) lane = (slotColor slots colors lane B).val := by
    simpa [wit, si] using hcolval.symm
  have hpairfalse : laneBit (largePairBadPlane (fullMask width) slots colors
      (coverPairPlanes slots)) lane = false :=
    laneBit_false_of_eq_zero _ lane hpairzero
  have hs := CyclicLargePairReflection.cyclicPartner_covered_or_loop_of_largePairBad
    hl slots colors hpairfalse si.isLt hxline hcol
  rcases hs with hloop | hcov
  · exact Or.inl hloop
  · right
    obtain ⟨lv, hlv, hxlv, hylv⟩ := hcov
    exact ⟨laneLineC lv lane, slotLine_mem_of_list_mem slots lane hlv, hxlv, hylv⟩



theorem slotColor_largeProper {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hlargezero : largeLargeBadPlane (fullMask width) slots colors = 0)
    (hinv : invalidColorsPlane (fullMask width) colors = 0)
    (hlen : colors.length = slots.length)
    {A B : Finset (Fin 13)}
    (hA : A ∈ slotLineFamily slots lane) (hB : B ∈ slotLineFamily slots lane)
    (hne : A ≠ B) (hinter : (A ∩ B).Nonempty) :
    slotColor slots colors lane A ≠ slotColor slots colors lane B := by
  intro hceq
  let witA := (mem_slotLineFamily slots lane A).mp hA
  let witB := (mem_slotLineFamily slots lane B).mp hB
  let ia : Fin slots.length := Classical.choose witA
  let ib : Fin slots.length := Classical.choose witB
  have hrepA : laneLineC (slots.getD ia.val []) lane = A := by
    simpa [witA, ia] using slotLine_rep_spec slots lane hA
  have hrepB : laneLineC (slots.getD ib.val []) lane = B := by
    simpa [witB, ib] using slotLine_rep_spec slots lane hB
  have hvalA := slotColor_val_of_mem hl slots colors hinv hlen hA
  have hvalB := slotColor_val_of_mem hl slots colors hinv hlen hB
  have hcv : (slotColor slots colors lane A).val = (slotColor slots colors lane B).val :=
    congrArg Fin.val hceq
  have hdigit : digitVal4 (colors.getD ia.val []) lane = digitVal4 (colors.getD ib.val []) lane := by
    have hA' : (slotColor slots colors lane A).val = digitVal4 (colors.getD ia.val []) lane := by
      simpa [witA, ia] using hvalA
    have hB' : (slotColor slots colors lane B).val = digitVal4 (colors.getD ib.val []) lane := by
      simpa [witB, ib] using hvalB
    omega
  by_cases hsame : ia.val = ib.val
  · have hsamefin : ia = ib := Fin.ext hsame
    have hAB : A = B := by
      rw [← hrepA, ← hrepB, hsamefin]
    exact hne hAB
  · by_cases hlt : ia.val < ib.val
    · have hempty := CyclicLargePairReflection.laneLines_disjoint_of_largeLargeBad_zero
        hl slots colors hlargezero hlt ib.isLt hdigit
      rw [hrepA, hrepB] at hempty
      rw [hempty] at hinter
      simpa using hinter
    · have hgt : ib.val < ia.val := by omega
      have hdigit' : digitVal4 (colors.getD ib.val []) lane = digitVal4 (colors.getD ia.val []) lane :=
        hdigit.symm
      have hempty := CyclicLargePairReflection.laneLines_disjoint_of_largeLargeBad_zero
        hl slots colors hlargezero hgt ia.isLt hdigit'
      rw [hrepB, hrepA] at hempty
      have hempty' : A ∩ B = ∅ := by
        rw [Finset.inter_comm]
        exact hempty
      rw [hempty'] at hinter
      simpa using hinter



theorem card_eq_two_of_mem_uncoveredPairLines {L : Finset (Finset (Fin 13))}
    {e : Finset (Fin 13)} (he : e ∈ uncoveredPairLines L) : e.card = 2 := by
  rw [uncoveredPairLines, Finset.mem_filter] at he
  have hp := he.1
  have hs : e ⊆ (Finset.univ : Finset (Fin 13)) ∧ e.card = 2 := by
    simpa using hp
  exact hs.2

theorem pair_not_mem_uncoveredPairLines_of_inside {L : Finset (Finset (Fin 13))}
    {B : Finset (Fin 13)} (hB : B ∈ L) {x y : Fin 13}
    (hx : x ∈ B) (hy : y ∈ B) :
    ({x, y} : Finset (Fin 13)) ∉ uncoveredPairLines L := by
  intro hp
  rw [uncoveredPairLines, Finset.mem_filter] at hp
  exact hp.2 B hB (by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy)

theorem exists_coloring_slotLineFamily_of_cyclicBigBadPlane_zero
    {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hlen : colors.length = slots.length)
    (hzero : cyclicBigBadPlane (fullMask width) slots colors = 0) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ slotLineFamily slots lane ∪ uncoveredPairLines (slotLineFamily slots lane),
        ∀ b ∈ slotLineFamily slots lane ∪ uncoveredPairLines (slotLineFamily slots lane),
          a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  let L := slotLineFamily slots lane
  let P := uncoveredPairLines L
  rcases cyclicBigBad_parts_zero slots colors hzero with ⟨hinv, hlarge, hpair⟩
  refine exists_coloring_of_cyclicCoveredSafe_largeColors L P
    (slotColor slots colors lane) pairColor ?_ ?_ ?_ ?_ ?_
  · intro e he
    exact card_eq_two_of_mem_uncoveredPairLines he
  · intro e he x hx y hy hxy
    exact pairColor_eq_of_mem e (card_eq_two_of_mem_uncoveredPairLines he) hx hy hxy
  · intro B hB
    exact slotColor_cyclicCoveredSafe hl slots colors hpair hinv hlen hB
  · intro A hA B hB hne hinter
    exact slotColor_largeProper hl slots colors hlarge hinv hlen hA hB hne hinter
  · intro B hB x hx y hy hxy
    exact pair_not_mem_uncoveredPairLines_of_inside hB hx hy




theorem length_applyPermMaskPlanes (slots : List (List Nat)) (sel : List (List Nat)) :
    (applyPermMaskPlanes slots sel).length = slots.length := by
  simp [applyPermMaskPlanes]

theorem laneLineC_applyPerm_getD_eq_image_of_digitEquiv {width lane : Nat} (hl : lane < width)
    (slots : List (List Nat)) {pd : List (List Nat)} (hlen : pd.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pd) lane = true)
    (e : Fin 13 ≃ Fin 13)
    (he : ∀ z : Fin 13, (e z).val = digitVal4 (pd.getD z.val []) lane)
    {i : Nat} (hi : i < slots.length) :
    laneLineC ((applyPermMaskPlanes slots (permSelectPlanes (fullMask width) pd)).getD i []) lane =
      (laneLineC (slots.getD i []) lane).map e.toEmbedding := by
  have h := CyclicPermReflectionMin.laneLine_applyPermMaskPlanes_getD_eq_image_of_digitEquiv
    hl slots hlen hvalid e he hi
  simpa [CyclicPermReflectionMin.laneLine_eq_laneLineC] using h

theorem slotLineFamily_applyPerm_eq_image_of_digitEquiv {width lane : Nat} (hl : lane < width)
    (slots : List (List Nat)) {pd : List (List Nat)} (hlen : pd.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pd) lane = true)
    (e : Fin 13 ≃ Fin 13)
    (he : ∀ z : Fin 13, (e z).val = digitVal4 (pd.getD z.val []) lane) :
    slotLineFamily (applyPermMaskPlanes slots (permSelectPlanes (fullMask width) pd)) lane =
      (slotLineFamily slots lane).image (Finset.map e.toEmbedding) := by
  classical
  ext A
  constructor
  · intro hA
    rw [mem_slotLineFamily] at hA
    obtain ⟨si, hrep⟩ := hA
    rw [Finset.mem_image]
    refine ⟨laneLineC (slots.getD si.val []) lane, ?_, ?_⟩
    · rw [mem_slotLineFamily]
      have hiraw : si.val < slots.length := by
        rw [← length_applyPermMaskPlanes slots (permSelectPlanes (fullMask width) pd)]
        exact si.isLt
      exact ⟨⟨si.val, hiraw⟩, rfl⟩
    · rw [← hrep]
      have hiraw : si.val < slots.length := by
        rw [← length_applyPermMaskPlanes slots (permSelectPlanes (fullMask width) pd)]
        exact si.isLt
      exact (laneLineC_applyPerm_getD_eq_image_of_digitEquiv hl slots hlen hvalid e he hiraw).symm
  · intro hA
    rw [Finset.mem_image] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    rw [mem_slotLineFamily] at hB
    obtain ⟨si, hrep⟩ := hB
    rw [mem_slotLineFamily]
    have hitrans : si.val < (applyPermMaskPlanes slots (permSelectPlanes (fullMask width) pd)).length := by
      rw [length_applyPermMaskPlanes]
      exact si.isLt
    refine ⟨⟨si.val, hitrans⟩, ?_⟩
    rw [← hrep]
    exact laneLineC_applyPerm_getD_eq_image_of_digitEquiv hl slots hlen hvalid e he si.isLt



theorem properCompletion_of_image_family (e : Fin 13 ≃ Fin 13)
    (Lraw Ltrans : Finset (Finset (Fin 13)))
    (hmap : Ltrans = Lraw.image (Finset.map e.toEmbedding))
    (hct : ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ semanticPairCompletion Ltrans,
        ∀ b ∈ semanticPairCompletion Ltrans,
          a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ semanticPairCompletion Lraw,
        ∀ b ∈ semanticPairCompletion Lraw,
          a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  obtain ⟨ct, hct⟩ := hct
  refine ⟨fun A => ct (A.map e.toEmbedding), ?_⟩
  intro A hA B hB hne hinter
  have hcomp : semanticPairCompletion Ltrans =
      (semanticPairCompletion Lraw).image (Finset.map e.toEmbedding) := by
    rw [hmap]
    exact semanticPairCompletion_image_equiv e Lraw
  have hA' : A.map e.toEmbedding ∈ semanticPairCompletion Ltrans := by
    rw [hcomp]
    exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
  have hB' : B.map e.toEmbedding ∈ semanticPairCompletion Ltrans := by
    rw [hcomp]
    exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
  have hne' : A.map e.toEmbedding ≠ B.map e.toEmbedding := by
    intro h
    exact hne ((Finset.map_injective e.toEmbedding) h)
  have hinter' : ((A.map e.toEmbedding) ∩ (B.map e.toEmbedding)).Nonempty := by
    rw [← Finset.map_inter]
    exact hinter.map
  exact hct _ hA' _ hB' hne' hinter'

theorem exists_coloring_rawSlotLineFamily_of_planes {width lane : Nat} (hl : lane < width)
    (rawSlots : List (List Nat)) (pd colors : List (List Nat))
    (hpdlen : pd.length = 13)
    (hlen : colors.length = rawSlots.length)
    (hpermbad : permDigitsBadPlane (fullMask width) pd = 0)
    (hbig : cyclicBigBadPlane (fullMask width)
      (applyPermMaskPlanes rawSlots (permSelectPlanes (fullMask width) pd)) colors = 0) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ semanticPairCompletion (slotLineFamily rawSlots lane),
        ∀ b ∈ semanticPairCompletion (slotLineFamily rawSlots lane),
          a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  let transSlots := applyPermMaskPlanes rawSlots (permSelectPlanes (fullMask width) pd)
  have hpermfalse : laneBit (permDigitsBadPlane (fullMask width) pd) lane = false :=
    laneBit_false_of_eq_zero _ lane hpermbad
  have hvalid : laneBit (permValidPlane (fullMask width) pd) lane = true :=
    (CyclicPermReflectionMin.permValidPlane_true_iff_permDigitsBadPlane_false hl pd).mpr hpermfalse
  obtain ⟨e, he⟩ := exists_equiv_of_permValidPlane hl hpdlen hvalid
  have hlent : colors.length = transSlots.length := by
    rw [hlen]
    exact (length_applyPermMaskPlanes rawSlots (permSelectPlanes (fullMask width) pd)).symm
  have hct := exists_coloring_slotLineFamily_of_cyclicBigBadPlane_zero hl transSlots colors hlent hbig
  have hmap : slotLineFamily transSlots lane =
      (slotLineFamily rawSlots lane).image (Finset.map e.toEmbedding) := by
    exact slotLineFamily_applyPerm_eq_image_of_digitEquiv hl rawSlots hpdlen hvalid e he
  exact properCompletion_of_image_family e (slotLineFamily rawSlots lane)
    (slotLineFamily transSlots lane) hmap hct



def slotLineActiveFamily (slots : List (List Nat)) (lane : Nat) : Finset (Finset (Fin 13)) :=
  (slotLineFamily slots lane).filter fun A => A.Nonempty

theorem mem_slotLineActiveFamily (slots : List (List Nat)) (lane : Nat) (A : Finset (Fin 13)) :
    A ∈ slotLineActiveFamily slots lane ↔
      A ∈ slotLineFamily slots lane ∧ A.Nonempty := by
  simp [slotLineActiveFamily]

theorem slotColor_cyclicCoveredSafe_active {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hpairzero : largePairBadPlane (fullMask width) slots colors (coverPairPlanes slots) = 0)
    (hinv : invalidColorsPlane (fullMask width) colors = 0)
    (hlen : colors.length = slots.length)
    {B : Finset (Fin 13)} (hB : B ∈ slotLineActiveFamily slots lane) :
    cyclicCoveredSafeColor (slotLineActiveFamily slots lane) B (slotColor slots colors lane B) := by
  have hBf : B ∈ slotLineFamily slots lane := (mem_slotLineActiveFamily slots lane B).mp hB |>.1
  have hs := slotColor_cyclicCoveredSafe hl slots colors hpairzero hinv hlen hBf
  intro x hx
  rcases hs x hx with hloop | hcov
  · exact Or.inl hloop
  · right
    obtain ⟨D, hD, hxD, hyD⟩ := hcov
    refine ⟨D, ?_, hxD, hyD⟩
    rw [mem_slotLineActiveFamily]
    exact ⟨hD, ⟨x, hxD⟩⟩

theorem exists_coloring_slotLineActiveFamily_of_cyclicBigBadPlane_zero
    {width lane : Nat} (hl : lane < width)
    (slots colors : List (List Nat))
    (hlen : colors.length = slots.length)
    (hzero : cyclicBigBadPlane (fullMask width) slots colors = 0) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ slotLineActiveFamily slots lane ∪ uncoveredPairLines (slotLineActiveFamily slots lane),
        ∀ b ∈ slotLineActiveFamily slots lane ∪ uncoveredPairLines (slotLineActiveFamily slots lane),
          a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  let L := slotLineActiveFamily slots lane
  let P := uncoveredPairLines L
  rcases cyclicBigBad_parts_zero slots colors hzero with ⟨hinv, hlarge, hpair⟩
  refine exists_coloring_of_cyclicCoveredSafe_largeColors L P
    (slotColor slots colors lane) pairColor ?_ ?_ ?_ ?_ ?_
  · intro e he
    exact card_eq_two_of_mem_uncoveredPairLines he
  · intro e he x hx y hy hxy
    exact pairColor_eq_of_mem e (card_eq_two_of_mem_uncoveredPairLines he) hx hy hxy
  · intro B hB
    exact slotColor_cyclicCoveredSafe_active hl slots colors hpair hinv hlen hB
  · intro A hA B hB hne hinter
    exact slotColor_largeProper hl slots colors hlarge hinv hlen
      ((mem_slotLineActiveFamily slots lane A).mp hA).1
      ((mem_slotLineActiveFamily slots lane B).mp hB).1 hne hinter
  · intro B hB x hx y hy hxy
    exact pair_not_mem_uncoveredPairLines_of_inside hB hx hy



theorem map_nonempty_iff (e : Fin 13 ≃ Fin 13) (B : Finset (Fin 13)) :
    (B.map e.toEmbedding).Nonempty ↔ B.Nonempty := by
  constructor
  · intro h
    rw [Finset.map_eq_image] at h
    exact Finset.Nonempty.of_image h
  · intro h
    exact Finset.Nonempty.map h

theorem slotLineActiveFamily_applyPerm_eq_image_of_digitEquiv {width lane : Nat} (hl : lane < width)
    (slots : List (List Nat)) {pd : List (List Nat)} (hlen : pd.length = 13)
    (hvalid : laneBit (permValidPlane (fullMask width) pd) lane = true)
    (e : Fin 13 ≃ Fin 13)
    (he : ∀ z : Fin 13, (e z).val = digitVal4 (pd.getD z.val []) lane) :
    slotLineActiveFamily (applyPermMaskPlanes slots (permSelectPlanes (fullMask width) pd)) lane =
      (slotLineActiveFamily slots lane).image (Finset.map e.toEmbedding) := by
  classical
  unfold slotLineActiveFamily
  rw [slotLineFamily_applyPerm_eq_image_of_digitEquiv hl slots hlen hvalid e he]
  rw [Finset.filter_image]
  congr 1
  ext B
  simp [map_nonempty_iff]

theorem exists_coloring_rawSlotLineActiveFamily_of_planes {width lane : Nat} (hl : lane < width)
    (rawSlots : List (List Nat)) (pd colors : List (List Nat))
    (hpdlen : pd.length = 13)
    (hlen : colors.length = rawSlots.length)
    (hpermbad : permDigitsBadPlane (fullMask width) pd = 0)
    (hbig : cyclicBigBadPlane (fullMask width)
      (applyPermMaskPlanes rawSlots (permSelectPlanes (fullMask width) pd)) colors = 0) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ semanticPairCompletion (slotLineActiveFamily rawSlots lane),
        ∀ b ∈ semanticPairCompletion (slotLineActiveFamily rawSlots lane),
          a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  let transSlots := applyPermMaskPlanes rawSlots (permSelectPlanes (fullMask width) pd)
  have hpermfalse : laneBit (permDigitsBadPlane (fullMask width) pd) lane = false :=
    laneBit_false_of_eq_zero _ lane hpermbad
  have hvalid : laneBit (permValidPlane (fullMask width) pd) lane = true :=
    (CyclicPermReflectionMin.permValidPlane_true_iff_permDigitsBadPlane_false hl pd).mpr hpermfalse
  obtain ⟨e, he⟩ := exists_equiv_of_permValidPlane hl hpdlen hvalid
  have hlent : colors.length = transSlots.length := by
    rw [hlen]
    exact (length_applyPermMaskPlanes rawSlots (permSelectPlanes (fullMask width) pd)).symm
  have hct := exists_coloring_slotLineActiveFamily_of_cyclicBigBadPlane_zero hl transSlots colors hlent hbig
  have hmap : slotLineActiveFamily transSlots lane =
      (slotLineActiveFamily rawSlots lane).image (Finset.map e.toEmbedding) := by
    exact slotLineActiveFamily_applyPerm_eq_image_of_digitEquiv hl rawSlots hpdlen hvalid e he
  exact properCompletion_of_image_family e (slotLineActiveFamily rawSlots lane)
    (slotLineActiveFamily transSlots lane) hmap hct



theorem slotLineFamily_eq_rows_image (slots : List (List Nat)) (lane : Nat) :
    slotLineFamily slots lane =
      slots.toFinset.image fun lv => laneLineC lv lane := by
  ext A
  constructor
  · intro hA
    rw [mem_slotLineFamily] at hA
    obtain ⟨si, hrep⟩ := hA
    rw [Finset.mem_image]
    refine ⟨slots.getD si.val [], ?_, hrep⟩
    rw [List.mem_toFinset]
    rw [List.mem_iff_getElem]
    refine ⟨si.val, si.isLt, ?_⟩
    exact (List.getD_eq_getElem slots [] si.isLt).symm
  · intro hA
    rw [Finset.mem_image] at hA
    obtain ⟨lv, hlv, hrep⟩ := hA
    rw [mem_slotLineFamily]
    rw [List.mem_toFinset, List.mem_iff_getElem] at hlv
    obtain ⟨i, hi, hget⟩ := hlv
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [List.getD_eq_getElem slots [] hi, hget]
    exact hrep

theorem slotLineFamily_eq_laneMasks_image_decode (slots : List (List Nat)) (lane : Nat) :
    slotLineFamily slots lane =
      (laneMasksOfPlanes slots lane).toFinset.image (decode 13) := by
  rw [slotLineFamily_eq_rows_image]
  ext A
  simp [laneMasksOfPlanes, decode_encode]



theorem decode_zero_empty : decode 13 0 = (∅ : Finset (Fin 13)) := by
  ext v
  simp [decode]

theorem slotLineActiveFamily_eq_nonzeroLaneMasks_image_decode (slots : List (List Nat)) (lane : Nat) :
    slotLineActiveFamily slots lane =
      (((laneMasksOfPlanes slots lane).filter fun m => m ≠ 0).toFinset.image (decode 13)) := by
  ext A
  constructor
  · intro h
    rw [mem_slotLineActiveFamily] at h
    rcases h with ⟨hfull, hneA⟩
    rw [slotLineFamily_eq_laneMasks_image_decode] at hfull
    rw [Finset.mem_image] at hfull
    rcases hfull with ⟨m, hm, hmA⟩
    have hmList : m ∈ laneMasksOfPlanes slots lane := List.mem_toFinset.mp hm
    have hnz : m ≠ 0 := by
      intro hz
      rw [hz, decode_zero_empty] at hmA
      rw [← hmA] at hneA
      simp at hneA
    rw [Finset.mem_image]
    refine ⟨m, ?_, hmA⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨hmList, decide_eq_true hnz⟩
  · intro h
    rw [Finset.mem_image] at h
    rcases h with ⟨m, hm, hmA⟩
    rw [List.mem_toFinset, List.mem_filter] at hm
    have hmList : m ∈ laneMasksOfPlanes slots lane := hm.1
    have hnz : m ≠ 0 := of_decide_eq_true hm.2
    rw [mem_slotLineActiveFamily]
    constructor
    · rw [slotLineFamily_eq_laneMasks_image_decode, Finset.mem_image]
      exact ⟨m, List.mem_toFinset.mpr hmList, hmA⟩
    · rw [laneMasksOfPlanes, List.mem_map] at hmList
      rcases hmList with ⟨lv, hlv, rfl⟩
      have hmline : decode 13 (encode (laneLineC lv lane)) = laneLineC lv lane := decode_encode _
      rw [hmline] at hmA
      rw [← hmA]
      exact (encode_nonzero_iff (laneLineC lv lane)).mp hnz


end PlaneSlotColoringGlue

/-! generated plane data -/
namespace CycRawPlaneW
open BitplaneCyclicColoringCompute

def width : Nat := 6144
def full : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def rawBigPlanes : List (List Nat) := [
[0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0xda8a9345408351b0a04387882a5e2840008004022e0ffe21ca2668203f4013f1c220102d81243f0f17c00a600dff0792e6b01d1c810001007801f060e04a000011c680ffee160e8720e60027c0670c6f1b8180787400000c78c0001c0c983c01fff8600fc0e79820407c0300fc01fc01ff81e0380000ff3c0780d0610001c70007ffc7ff838003030000f01ee03fe801c000003e01e07fff800001fff007ff03fe0f80000000183f800ff07e3f9f00000271e1ff7e01fff11f800000000e00f80ff801003c02638070f03e0c83ff807821fe000000e1ff8fff000ffe03fffe7ffe00720000000003c000007ff80001ffe0001f003c000fffffc6df0000008780001fc0e05ffffcffff00000000000080007c300e00007fc07ff0000000000000180003ff80ff001807f003f81e07e0fe0000000001c003fe00000fffffff000000ff03fc01ffffff77fffe00000000000400ffff0007fffe0001ffc01f01fc00727fffc00000000000000000700007f0000007ff80000fff800007c3c00007ff8060700000000000000000eff8003fffe0000001f001ff8000000007ffffc0f3dffffffe000000000000000000000000007000000001c000001fffe000030000ffe000000007fff8be3fff800000000000000000000000000000000000000000001ffff0003f000000001ffffe000000fff80000001ffffc00000000ffff03c27800000000000007ff80000fe1f0003ff81ff83fff8001ffc00ff7ffffffffe00000000000000000000000000003fe000000003ffff8000fe0000001ffffe0007f00000003fff00001fff00001fffff000000000000000001fffc000001ffe00001ff8001ffe007fc000fffe01f81fffc001fffffffc0000000000000000000007ffffff0000003ffe0000000001fffff8000001ffffffffff000001ffffffffffe000000ffe0001c0000fff3fffffffff800000000000000000000000000001fe000007fffffc0000000007ffff0000000007fff000ffe00000007ffff800e00efffe0000000000007f000007f000000800000000003fc03fffff0000000fff,0x2520240a1360ae010f00183041808188f7024835c1100000000093c0c080ac0001c322101e03c010c8002591f000000d010000a00200000381ee01810ca000c022091f0010207038031800480108f00000067981800001f00103ffe07100c006000003f01f0860003f800003000600fe000001c000000003f87f07920006080ff80008000c003c00003f01e007c0000200007fc00601800003fffe000038003c01100000000083c001f00080c000000000800200001e000e2000000007f00f0070000607c0040c008001c0f11c000000de0000007f0200700000700000000000000f8000000001fc00000f8003fffe0007ffe003c07ff000001800000007000fffe03f0080000100000000000001ff03ff83c0000fff803c8000000000000001e007fc003f0007e038003c01e038070000000001fe07fc00003ff000000001ffff001c0006000000880000000000001ff803000003f800003ffe0000201e00000080000000000000000000ff800008001ffff800003ff0000000783c001ff80000838000000000000fffff0000ffc00003fffffe000e003ffffffff800000100000000000000000000000000000000001f800000007e0001ffe00007fffc007f0000fffffff800000040000000000000000000000000000000000000000000003fe0000000401fffffffe000000fffff00000000ffe00000003fffff00001c1c800000000003fff8000003f00e007fc00020004000000000000000000000000000000000000000000000000ffffc0000000fffc00001fff000003ffe00000001800007fffc0000000e0000000a000000000000000000ffffe00000001fe0000007e00007e0000180001f00000200200003fe00000000000000000000000001fff80000000000ffc000007ffffffe00000003fffe000000000000001e00000000000007fff000000e0000300040000000000000000000000000000000007ffffe00001ff80000000001fffff800000000fffff80000070000003fff800000000000000000000000001f800000000003fff007ffffffffc000400000001ffff000,0x5548b0ac1c004e50bc604794215637087db3c810e001de35d9041f003f400e3c1ccdc260c000e0203fd00e0200f860184fe2437cfffefc06100e1e1305ff3fcc30600001c98140dc01ff803e900390e47806000bfffe03863c0003822703f800079c002010001f8003fcfc03f80300007e0e07ffff00c00000280cfff830f000001000707fc0fcffc00e01180007fc3fff8001f81e00007c0000000fc000c000e07fffffff64007e000f010020fffffd0e1c0081e00000c07ffffff801f0078007f8f80019907f0f0e0102600003870001ffff801c000000ff8001fc00018000300dfffffffe003ffff00004000000180000fc03800000000120fffff878700000001f2000000000fffffffffe007c00000ff1f0000003000ffffffffffffe07f800004000f807c00fc00001c01801fffffffe00380001ffc000000000fe000000e003f8000000000001ffffffffe003fc0000fc000001c000003fc0e0000f8d00003fffffffffffffff000ffff00fe00000007fc000007fff8000002000007f1c0ffffffffffff0000010070000001c0000000ff00040000000000000000c20000001ffffffffffffffffffffffffe00fffffff803ffe000000180000ff80001f0000000000004180007fffffffffffffffffffffffffffffffffffffffffc000000fff80e0000000000001f000000007ffff00000003ffc000000000002107fffffffffc0000007ffc00100f800007c00780000002003ff008000000001ffffffffffffffffffffffff0000001fffff00000000600001fffc00000001ffe00fff8000000000000000ffff400000fffffffffffff000000003fffe00001fff80007f80001fe003fe000000407c0003c0000000003fffffffffffffffffe0000000000ffff000001ff80000000000007fc00000000000000ffffe000000000001ff800000003f03fffc00080000000007fffffffffffffffffffffff80000001ffe000000003fffe0000000000ffff000000000ff8001fffc000000000001ff10001ffffffffffe000fffff80ffc0007f800000000003f800000ffe0000000,0x5112850512212fa00c020070060e29cdf7002011160f80a30101e3f7f1070e0001c3061030e3f8030f80061001f9000e018000807800000ff81fc0001c2000000fc07fffe001007fc1e001e3001f03f0007f80000c00000007c000000381c00000001fffc00078003ff8000003fffc00000063c000000003ff800fe200003f00001fc0007c000000fffff0001fffe0ff00000000001fffff80000000000000fffef80000000007ff80000001ff8c0000000fe00001fffff0e00000000000fff8000000fffc001c00000ffe007fff80001f0000000000007fff000000000001fffe000400000000000000000007ffffffe000000003ffffffffc020000000007fffffc0003ffffc00000000000000007ffffc0001ffffffc00000000000000000000000007fff0000000ffff800001ffe0000000000000001ffffffffffff000000000003fffffffe0f0000000000000000000000fffffffe0000000000fffc0001c0000000000000000000000000000fffffffff800000000000003fc0000000001f8000000000000000000007ffffffe00000000000007fffffffffffffc000300000000000000000000000000000000000000000003fffffffffe000000000001ffffffffffff801fe00000000000000000000000000000000000000000000000000000000fffffffffffffe0000000000000000000003ffffffffffff0001e000000000000000000000001ff00000000007ffff80000000000ffe0000000000000000000000000000000000000000000000000007ffffe00000000000000000fffffffffff0000000000007f00000000000000000000000000000000001fffffff800000000003ffffffe000000003ffffe00000000000000000000000000000000000000000001fffffffffffffff8000000000000000000000000000000001ffffffffe000000000000ffe000000000000000000000000000000000000000000000000003ffffffffffffff0000000000000000001ffffffffffff8000001c000000000000000000000000ffffff800000000000000000000ffffffffff,0x2084a78095c0043a2c40688183080300001d9e028100e4cc6de0408060070033e0008684004000430001861020200701e400303800000f00000001fe0c4003ff0018000000e01800e01fe0c00e00000078007f810000003f8000003fc0600000007e000001f801fc00000fffc000000007f8400000000fc0000300c001fc00000000001800000ff00000001e000070000000001ffe00000000000000fffff00000000000000780000000ffe0030000001f00000fe00000000000000000100000007ff000001e0000ff0000380000007e0000000001fff8000000001fffffe0000000800000000003ffffffff8000000000000fffc0000000001c00000007f800000001fc0000080000000000000018000000ffe00000003800000000000000007ffffff80000007fff0000001ffe00000000000003ffffe00000000000000000000fffc00000000f00000000000000003ffffff000000000000003fff0000000e00000000000000000000000ffffff000000000000000007fffffc0000000007fe00000000000000000001ff8000000000000000fffff80000000000000000fc0000000000000000000000000000000000fffffffffc000000000000000ffffffe00000000000007e00000000000000000000000000000000000000000000000000000fffff000000000000000000000007fffffffffffc000000000000003e0000000000000000007fffffe000000007fff800000000003ffff00000000000000000000000000000000000000001fffffffffffff800000000000000001fffff0000000000000000000ffff8000000000000000000000000003ffffffffe00000000000001ffffc00000000007ffffc000000000000000000000000000000000000000fffffffffe00000000000000000000000000000000ffffffffffffffffe00000000000003fffffff000000000000000000000000000000000000000001fffffffffffc000000000000000000000000000fffffe0000000000000001ffe000000000000000000fffffff00000000000000000003fffffff0000000000,0xace53082e400d00c51387807e1c15602087e020ec1e011103800180008b8810cc01cf1838f0000f8c03fe18efc04ff81e00ffc7c06ffff0007e02fe00309ffc0003e000011f0fe00101e00003f00fc00f8007801e3fffffc003ffffc003803fffff800003fe000200003ff00000003ffff800807ffffff00007fc010ffe000ffffe01ffe007fff0000000ffe000008003ffffffe000000007ffffffff000000001007fffffff80007ffff0000000fffffe001fff0000000f007ffffffffe0007fff80000001e007ff00001fc000003f80001ffffffe0000000fffffe00000000003ff1ffffffffffc0000000000000001fffff0000000000001e00ffffff800000003fe00000010000fffffffffffe000003f0000000003c000ffffffffffffff80000000000fff800000001fe000001ffffffffffc00000000000000000ffffffff000000000001000001fffffffffffc00000000000001ffffffc00000000ff000003ffffffffffffffffff0000000000000007fffffff80000000003fffff80000fffffffffffffffffe0000000001ffffffff000000000000000000001f000000001fffffffffffffffffffffffffff00000000000000000001fffff000000000000000000008000007ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000001fffffffff80000000000000000000000001fc007ffffffffffffffff800000000ffffff8000000000003ffc00000000000001ffffffffffffffffffffffffffffffe0000000000000000001fffffffffffe00000000000000000000ffff0000000000fffffffffffffffffffffc00000000000000007fffffe00000000000007f80000000000000003ffffffffffffffffffffffffffff00000000000000000000000007ffffffffffffffff0000000000000000000000000003ffc000000000000000007ffffffffffffffffffffffffffffffe00000000000000000000000000fffffffffffff000000000000000000000e0000001ffffffffffffff00000000000007ffffffffffffc00000000000000000,0x78295b39499e00532283bd0801fe60380f83e40f0e07f84083201fe00f40fef0ffe0fe040ff80700ffc001e0fff80001ffb0007ff900000007ffd00003f20000003fffffee00ffff201ffff0c000ffef00007ffe00000000003fffffffc03c00000000003fffffc000040000000003fffffff03800000000007fffe1000000ffffffe0000380000000000ffffffff000c0000000000000007ffffffffffffffffe078000000000007fffffffffc3000000001ffffffffff01f80000000000007ffffffffffe00380000001fffffffc0000fe00000000000000ffffffffffffffffc002000000000000000000000000001fffffffffffffffffe01f000000000000003ffffffffe7fff000000000000000003ffffffffffc07ff0000000000000000000000000fffffffffffe000000000000000000000000000000000000fffffffffffffffffffe00fffe00000000000000000000000001fffffffffffffff0003fffc0000000000000000000000000000000007fffffffffffffffffc00000000070000000000000000000000000001ffffffffffffffffffffffffffffe000ffffffe00000000000000000000000000000000000000000000001fffffffffffffffffffffffff0001ff80000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffe000180000000000000000000000000ffffffffffffffffffc0000000001ffffffe00000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffff0000000000ffff000000000000000000000000000000000000007fffffffffffffffffff8000000000001fffffc000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffc0000000000001fffffff8000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffff00003ffe0000000000000000000000000007ffffffffffffffffffffffffffffff,0x87d6a4c2b4e3ff9c5c3dc1f7fe0187c3f0fc07f0f0f8619f3c3fe00ff07f00ff003f01f7f01807ff007ffe0f0000fffe003fff8001fffffff8001ffffc13ffffffc000000fff00003fe00010ffff000fffff800603ffffffffc0000000403fffffffffffc00007c00007fffffffffc000000103fffffffffff800001ffffff000000200003fffffffffff00000001000ffffffffffffffff80000000000000000007ffffffffffff800000000043ffffffffe000000000001ffffffffffffff80000000003e003fffffffe0000007c0000ffffffffffffffff0000000000000001c003ffffffffffffffffffffffffffe00000000000000000201fffffffffffffffc0000000027ffffffffffffffffffffc0000000000007fffffffffffffffffffffffffff00000000000600000001ffffffffffffffffffffffffffff0000000000000000000000fffffffffffffffffffffffffffffe00000000000003f0003fffffffffffffffffffffffffffffffffffff80000000000000003fc0000000007fffffffffffffffffffffffffffe0000000000000000000000000003e000fffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000070001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000e0001ffffffffffffffffffffffffff0000000000000007ffc0000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000ffff0000000000ffffffffffffffffffffffffffffffffffffffffff8000000000000000001f8000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000001fc0000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000007ff00003ffffffffffffffffffffffffffffff8000000000000000000000000000000,0x4020000208140020000001804000018000100062040c000100080010000000008001ff8000000001000070000004000000600000000002000001c00000000000010000000c000001f0000001000000007fc00000000000000007fc00000000000000007fffff800000000000000001fc0000000000000001e0000000000003ffffc0000000000000000001fff0000000000000000000000000000000001f800000000000000000000007c0000000000000000000fe0000000000000000000000003fffc000000000000007fffff00000000000000000000000000000001fffc000000000000000000000000000000000000000000003fe0000000000000000000000003800000000000000000000000000000003f8000000000000000000000000000000000000007fffffffe000000000000000000000000000000000000000000000001ff00000000000000000000000000000000000000000003ffffc000000000000000000000000000000000000000000000000000003fffffffffff800000000000000000000000000000000000000000000000000000003ffff0000000000000000000000000000000000000000000000000000000000000000000000000000007fffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffe000000000000000000000000000000000000000007ffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000000000001fffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffc0000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0],
[0x8144400066350044483a99239400a60a18bc40da4068119000081e94c7284004265c10c20000036ed897e28b3040f9446103e46498bfff71c00e4ba841a5ff7fd9050000c04800105e1b00480e94181061141180097ffe50b70c302494010dfa02799d7025f8c0000101bc0c00890192f8960619ffff0085004c904007e490038a000000117bd1081d0081431404031c780390018500900047e41e40b4240000002783ffffff48207d04c0c84020218ffc061cf380028000c4806ffff8e37201310181060400043f161e7c138c100001020012fff1f81c06009d83824c2bc071f800041bfffffe0c0f107001c4000a0006060344000030080000243ffff93c57f8102206020800104f1fffffffff7e3fe001a70100f9420003903ffffffffffe2ff80c11010828203444000800080b0000600ffe400d0120437413c000005e3c07431020068000008004123fffffffeff9f00040fe002000028208cbe988000000041c40e1ffffffffffff0380fc08802007800001cc0005fe000010400000000184f01fc0007ffff000410103021c00000e00caf01083000001f1d800e000040100008e5fffffffffffffffffffffffe7b1bff803ac0ffff8006003e008e0204044000c01db000001802081ff1ffffffffffffffffffffffffffffffffffffffe20007861d862ff800023c000d8000000148002008c0602001f8000000000018007f80ffffc4fff03988444120f86540400e600010000000000000000e0000003fcfff001fffffffffffff07f3c001bbfc007c10703e00105fc170001f07fe00030707e7c903000000000007a00001000fcc03fffff0208e0005fee6622301838200074c00471208200060400000000041e003c423c01c603fffffffffffe7c783fe0030433120641ffa3fff30e6e0000e03e0803f78001c3e601003f8f803c00470f80140400000000d0004000c8001f806301ffffffffffffffffff83fffe16174079e180000fec5ff80b1e0029c327f828d8f08023d1e1cf0001e03000001100fe0473ffffffeb8900401a605cf00040c782000200000800004040c05000,0xe1903fb81c28030028422080806080500400224b280484e5430200b1040102240200420620018800048182400180020800018080040000c0820140600000000041080032e92004000600600104204080288423a028000a44080c048210010040c06000c0004084080204330f8703861002120200000014801010820180800400060c000e00400f402c0621400039000800c0fd0188e603c380860a34300010000c00c000000b4108000000603884e1000408100190040100900900000100092863e1e0008e02040a9e0008c012f0002000060000e006201c4021400901411000180002400000000002f810e23c000106000008204008007f020034000000220000101a08000f247800000000000804000000810300001000c200000000000000000806e40e04000409800000040300c238010003eb000461c8804040077200008802c141900000e10fa000000000000000c8e800000460041042030060200100d12001e06000000000000000103f107c00000ce0010001200018004004000000e18006003ff800000000e16183022002c00001508050000000e0400001f860806031f0000000000000000000000000000024007fc004000000190700005011008010000060000235e00c400002000000000000000000000000000000000000000c00c019e008400000000000c20001f00090005fe101814004000030007000003f800100000300004277900204009881813080000000c000ff00004cf0000001c01000002000000000000000080002440302002381800084002480200008001920009800000000070000000841000201f000040000001f7000080118004020000021000010006010402190010000003c0001243a40002083c00000000000001800001fc0bcc010186004000000001c0e0044006000800083c180e604030004007a0100020080c0000000001004f1407e001841e0000000000000000002c00000868a0000200fc6012000000200000040000010000021c200200018200080500e047003b8c00000004120387e5802000083808000005c04981013f81a001083e,0x70a2bc0018087e033401049463f941f0e703a4010c07a0218b06816028112ed199836a141df804012700044046a0008b1eb401132100008037d18041ac52000022ca7ffc0124ff2f2180f9b1c029e3e70c23ac440400000008500f814ac0600001802083da033180009e00000706c40c0748d04200000e02feb2678200126fb0719f200002800e01000f14a8ebf8600307f0000e62610fc38013801c08dbfefffe083000000001cf02f33f31bc47106000b0620c26fc3fe03000000000000d6c00c060f9d10043800000826030c0cc0005fe0d00000601b03b60207d20402e8e064002000000000010c000b0183ff40f99f9e439dbff4ff00fc008000000018807eedc416df70c2030000000000000801ffe50eecf06bcc0104000000000000040007000be1717df8b23fff20000c0121c1fe0000042fc982003e03bff888003f03cc1cbe07ffff00101ec00000000000401713f01f999fe807817040075ff800069e381180000000000000000000070003879318203f1e801fe79ebbf800000002000003c0000000003b000e04dc1ffc001ff2007ea7cfffff00a27ff00400000fce070200000000000000000000000000400000012100007e00f881ff01ecf37aafff3f820ffdc00411b0000c000000000000000000000000000000000000001003386000709007fffcc3ff207ffe07fe27ff80163e1e9ffa07ffcfff86000180007e000000000f80000b3cdb01003e3ec11fffe81f00000000003101fffe00002000ffc000000000000000040020000001804c0e41ff6a20180fc060f001e0dcf8601806fc01f8000000000077fc000033f8000000000007f000001c1cc07c7c1e80b20fb889e59fd00fb6800000400000c8019c00031c00000000000000200401e0010000cc038001c000cf0103f191801f01c007ff60001f09e00407f83f808e07fc3f390000000000000a023f8000018e0000000000000000000100000618000001c7f001000a007f0c1ff16381807d2270f7d400e1c30fe3c1fc7e2000098000000000000000404380010000ff380307dfff83f9646fec03e1f3ea7c1,0x840269c3001c80007a80100320010000080042243080100804102880c01000020000140046000089900c0824102000a020001c441040000086200406000000008804000001a88010000a0000004210200f00463000c00030108000040000010001fb00800322c0400000433cf870786278ed000000000f0400010000021880d00020000000040f100c00462e0003800007ff8fce788800002c187e207304000000001c0000008910710430080200007e00401c30100000300000100000120047810614000020001090004092000e0000000001000e240001c063908390180000000000040000000000e00000200000001800000400004007e0201000000002000000212040078000000c000000008000000000003002000000003e000000000040000007000008200000000000000000001ffe003e5300600f0000040000c00407012030042000000000001800000000000001c000001e000186043087000000000000001f00000000000000000000802000000001c000038001100000000000000000003fffff0000001f0000060000000200061004000000006380001c0000080000000000000000000000000000000700400000004c00000010000004008240410000001000010000000000ffff000000000000000000000000000000000001e003f7801800200000000000c0001f000b8000000400100040000000060000000007ff00001ff0ff8070000003000c000000000000040000000000000000000000000fffe000000000000000700000780000001f01000000c04c000030080001001000f0000000000000000000000000003fff00000007e07fc0180000300000000028a083808000010080080000000000010000000001ffe0000000000003e0001fff01e00101c000001c000001c0006c1c06000f80003f1800c6007f800003c00800100000000000000000100000000000ff0000000000000000001f00000e00800001800007003c00000100078f0000003817026001c000000000080300000000000e0000000607003ff0e0300001b80c000001c0c704008001c080003e,0x21848600462058610002802440506045c0c00002c00020329200025d00616014c0004204388001024080004820008140c506002021800101000041e129c2004000418000c00000004300000040140810002808c0000000c00010c06010000c0402000003c0c00600009b8000038a84058000804a00000000fa8280031c002120024000003288006010c81080a4206007000010000200000381e3804080181cc2000ba000000010008201c08000041f80008481c306004000040020000060010802080000420001a0080c826d0810b00002820e0000c00200031c0304000030003e0002000000000000000000002006086001e701888010080fc00c00000000580030c6440e080c383f10000000000000008c6000000080c06390000000000000080040080f18104832384004000001021fe000000000008030cc3038000f0018184200c00040000401040e200000000e04007e000c01e0fec00818c320000000004c03c1e00000000000000000000000c00008018210100c000060000000000000048000c0000000000020108108020000000038e0020000000f803800e0780000fc007e20000000000000000000000000338000001c100103e001e98018e16c078800080020f05800c06380ff000000000000000000000000000000000000000e000000004001c00007efc00200002000340000018001e000000000000080008801f80000002007000780c002309dd00010123f00fe000000000003e01fffe00003fff000000000000000000080000780001e00e00400f72301907e07c7f0000ec0e1c104701fe000000000000880000003c000000001f8000000000181c007d8000803000400001c60010680000000000e0e03c1fc003e000000000000007c007fe00002000e0000009fe000fe1e00199060180ff00007c0e0000800000003fc0804000002600000000000002038000f801f00000000000000000000200000100f00301e00001802400008fe0018301f001bc1e000000e0380003fe000180001e00603f00000000008000001004003f2003001fffe390040ff00800000b441,0x5a391038b941260204042f981bae89b03703a0510e0fc8c5492e81223f001e211fe3283001781a042750160146d8000f1a80011b880000bc79d19808c414003f779a7fff26167f6f04e0fff918a9e7c00093b10e0f0000046f4c0f89ef8150000c04ad7c3c1d39808120000004050088071276300000004b053c7fe000064e03f99fe000c17010850307a1104bdc1318780000118567fffc5204009f0ce3e33dfee40000000064ef0cf20f77fde860000030620ca9febfc0eb80c00000807eb004f06bf99dc0644021f23c00b1e10c0305007000701a7db63c8024782c67cfffc0400438000000001f0ff1bfdfdff81787fe00fa577faff010002070000105a007cf1881a1f07203c0000000000100c01f7218fecf057f0004200000000000000600bc70f0e76797cdc3bffa0048fa1c2000000040a4fd1e4033c7c3fff03e23e0bcdd0ffb9ffffa903810000000000001cd803ff1f80100027023044877fc600d001c1e00000000000000000103f177003871fe0003e1f041fe89efc04000000fb8707f000000000003c0077a71fdffec0dffc10ff9fffffff00c47ff03860c01001f8040000000000000000000000000040007ffa200000401ee121fe11e113822fff3ffcb0fa65f008401000000000000000000000000000000000000000030003c081f87ae007ff8003ffc37ffc07fc07ffffe7bfe0dffa07ffffff9600103fe00000000400000380d37fdcc0203fbefedc0ff01f8000ff000040fe000001ffc000000000000000000007f0002380030200700f81f08c40200800008001f900f0e00088fe01ff0000000fe1000301ffc00000000020000001fe1e6660e1807e3f04401780f3fc19e1e7870000007c410103c060003c00000000000000000000000001c0f10c63e0160000f00603fe00001e010007ff80001ff307f807ffc0020f07fe7fc1c000000d00140c0c007f001e00000000000000000000000000061f02049e07ffc601c8007f300ff20402007e006087d1ff01c70ff801ff00000f007f83c00000000081007c00e100c0c0840c07e000006188b007f3e3f3f4b80,0x4000340000018c817944408406160a003c1d8803700f4020c15440008e81c8241c83cb8007e4700823e192891f7e100379e2804e3ffe42000e22101229ff8000200000304100c0b8150606a7000007f0440009f03fff0b80233012803ea2fbf000520000000e3f7e443cc30000031000022985fffff0b00040083ce1e1100c0400dfff0c03e00ae030084110006ce000006020001000000000010000000300011043ffffff02000008000641938001ff0b0000c001000f107f0fffff0d800078018806621f9a0f460101004601b3fcf87d80ff81018048000048004f800e0007bff9c3ffffffffe0100e40000001e000001800640030001fdfc08ffffef807f800001a10007d8000e3fffffffe7f3fe001870100f981ff984fc1ffffffffffb1ff03800000800048040005ffb704e1c00001ff8108020180000800000001c00000020c0a0000036e01e1c7fffffff1fa320000020600013c01c0085088047ff281e02000fffffffffffffffefc0e081fc786007c2c0e003e008e50003ffffff0430f80000000fffffc00e80480000013f0000000100080000010780003f9f3f000e0019ffffffffffffffffffffffff8c83ff80041a3fef81e00046002000180340004000c0038a03f087e000000ffffffffffffffffffffffffffffffffffc01fc0006020501f8000100001080000800000010060000e001f800000019ffe74000000ffff800800400208000060200420080000fe03fff00ffff81000001fe0000000001fffffffffffff800ffdc007cfc1f80002e000183c2301f80007e06030083e0f000fe00fffffff01e17fcfe0000000fffffc001f802006181801e0201c07905e0076406200e00287fffff83be1e0001803fc00001fffffffffff801f800000e010e03801fe0003f001800006038201e0000000000600218000000000370380080263ffffff2ffebf0003f8007e0000ffffffffffffffffffc0ffff80005f8600000380e103f8040000c000c0f8040000818020204f004000001cff0e1801c001fffffff1e0f800000f83f00407038000000020b0007f4020407001,0x5a78d10d198e27df877e68789fa837bb373fb9db0d779787a1cfd5a31a8eff09385fbdfbaf67e0707fa3f5b2ffe77e1f7cc9e3fd763ffe7e39ffe2101729ff8066fbffffd8477f8f9dfdf9e627a1f7e8f0dfb991f03fff0b8b6f3fff7ffe82fbf000fe7ffff1b03f7e403cc3040a071e079cc985fffff0f3f9ff73dde1e35f3c7dff1fff0c03e00fe3f73a7f7bdf8ce08000602000778fff9c07ff1ff0fbfcc1ff1043ffffff22cf8efbf7b9be108001ff3b620f4eff3fff027f0fffff0dff38f8f9f3ffbc1f980f47030172e6fe43fcf80180ff810381f83f1ff87e7387f08ff83ff9c3ffffffffe01ffec0181fffe7e9ffff3fbb8fcfffe01fc38ffffef9b7ffefdffbb1ff81cc00e3fffffffe7fbffffdd7fff0fe3e3fe00fc1ffffffffffb1ff3f80bf079fffb1f7cff9ffb704e1c00001ff8108fe1f80c3f803ffff3fc3ff3fee13f41ffffd6ec201c7fffffff1fa3f003f3ffe01ff3c7fc3cfb0effb8ff2b2002000fffffffffffffffefffe781fc7fe3ffceffe7fbfff769fffbffffff0430f80000000fffffc00e87f81c1fff7f1fffe17e27f4000001f87fffc01f3f60300019ffffffffffffffffffffffff8c83fffffc3a3fefffe0ffc7fff1f9ebfd70007fff40fc0a03e107e000000ffffffffffffffffffffffffffffffffffc01fc0007fa7701ffffff03fff3fffffbff87ffeff83fff3ffdffffffffe1ffe64000000ffff800800400e3beff0e3e3ffcff180ff0003fff00ffff82000001fe0000000001fffffffffffff800ffdc007ffc1f800fafff0f83fe3fff80fe7ffff3ff03ff30ff0000fffffff01ee800fe0000000fffffc001f802007f8780fe03ffdff987e7e79dfa3e7e07d07fffff83be1e0c02003fc00001fffffffffff801f800000e01fe0f83fff8003ffff803ffe1f83ffe0007fffff07ffdf80007fffffd7fbfffbfd83ffffff2ffebf0f0400007e0000ffffffffffffffffffc0ffff80007f8e007fff80ff03fffc00ffc07fc0fffc07f0fe9fc03f8fffc01fffe0ff0e2001c001fffffff1e0f800081f8ffff47f03ffffffc7e073ff807fc07f83fe,0xa5872ec6e673d9b8f9c1d3c76051d844c8405f24f19866387ef16a1ce5b781fec380c10dd087ff9f807c0b5d890787f0807e1e82c7c00183c6003dffface00ff9924000017b980b0e206000ff95e081f9f604661ffc001ff74b3c012003fff05ffff4380000e403fffffc3fffbf5fae1f8610ffe0000ff3c0600841ffe1da0cf86001ffffdfc3ff2fc38cd8084200fffffffffffff98700063f801e00f04003e01fffc000000df30710c0840003ffffe03cd9df07101c00fe3fff00007fe80c74f060400201ffff0f8fdff8d5b0003ffff7fff007efdfe4fc0e04f8183f80170003ffffc000001f3ffe00f7fe7e001f8160018c020700000001ff3f00007c6480010201c5e00018ffffc000000018140000228000f00403f807ffe0000000001de07c3ff40f8e00006083001fffffffffffffe01fff703e1ff3c0ffc0000c1fc00c013e001e00001ff03fff80000001e07c2ffc0c007fe01ff81fc301f10000fffc3ffffff000000000000fc7f00078ffff807c07f300f8040000720003fffffffff9fffffffff000fffffff84fe3e001bfe0001e80d803fffffe000000001fff803ffffe000000000000000000000001f7fc000007dfc01001ff0078002e060c018fff80007f000fffe1fffffffff00000000000000000000000000000000003fffffff80789fe000001fc001c00000c0078000001c00000020000000001fffffffffff0003fff7fffff3cc100f7c3c0010067f000003fffffffffe3fffffffffffffffffe000000000000ffff3fffff80ffe3fff05000f1fc03c01fff0180060c007c003f000000ffffffffff0ffffffffffff0000fffffffffff81f9ff1ffc01e07e79f8180603c18ff8007ffffffffffff003fffffffffe00000000001ffe7ffffffffe0ff3fc0007ffc0001ffc007e3fc01ffff800000f80001ffff8000001804000c0003fffffffffffff007ffffffffff0000000000000000007f0001ffff9ff7ff8003ff01fc0007ff00ff80ff0007f80f00e01fc030007fe00000fffffffffffe0000001e7ffffff7eff3000f87fc000000383f3c0000801f800c00,0x8000000000000000000000008000000000000000000000004000000020000000180000000000000000000000000000000000000000000000100000000000000800000000000010000000000000000600000000000000000040000000000000000007c000000000000000000000100000000000000000000000000000002000020000000000000000001000000000000000000000000000000000000000000000000000000000000040000000000000000000001c000000000000000000000003e000000000000000007c000080000000000000000000000000000001c00000000000000000000000000000000000000000000000201c00000000000000000000000270000000000000000000000000000000007f800000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000fc000000000000000000000000000000000000000003f0003c00000000000000000000000000000000000000000000000000003fc000000000600000000000000000000000000000000000000000000000000000003e000ffc00000000000000000000000000000000000000000000000000000000000000000000000000070001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000007ffc0000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000f000000000000000000000000000000000000000000000000000000000001f8000000000001ffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc0000000000001ff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0],
[0xc729000180826070005003433a203b02717a2218040000b0100a10200483c003c012816042004003008f4824020480d3a0000312805fe4019f20001010218006648ff01016471081021fd8042c0338f600220080081fe808b0007819b00200a00003c00ce402000000070100002010800800000007400c27812238000a0183030000000208300040047004003c000000010000028000000000b7000004835c00000040370fb10d586320301820000202c028004807c40300000010cf810600080017139c0000200060200302000000000780480020201903b0730008000068200000000063c460000420000001ff40001f80038038f808000c00001ff9820901fe05cc1e0030000000000fc007e0687670003f3700e81000000000007c40f860010000237001fd399a3cc30000000000000200600000c000001d00002080e002204e000780001f800000c000031e7e0f830060001f800c00070000c20660000000000800a0007fc01f01f03000cf800000078000003f0080bfe201c00000000000000000003801ef000101020044032000033400620384000000800020100000000003000000000007ffffd803ff003e00021e8068011f01ce000a03fec0f90308b0003f80010f000004b0000c00000000000001fffffe3ffe000e0ffffffffc1400080620100049ff9e003f417ffec0fd87ffc1821608aff807fff00020000000000f0a70c000808017c008c908201e1e410801c00000000000000d401e6200000000000000001fa0018f000cc0000004000000838cff0c0320004000161be9807800d000000000000000000000100000000c0007b0000000180070020040003c008010088090009e400000000000000000003a0840000c4000011c0380e018800020402d800008032000107f20041480801e6000000580c1e34500010028f3283f07fe00000000000000000003010820000060000000c780001feff803ffc00004000000010000c00bdf8000002680023d80041f804000c01ff8003000000000000000000f00000000008600000641000007c00190002040a009f803f8101,0x1308441c450400100030c44084401400000004000c01c240a04a0020101043d8000c41c088182001400000403f00b20200086004053a0102000c00002060e7000023000000090000850000240000000090008890a00e001010003012006882100001800f010013a10048004c00080404011ad83a1f80320082c04820604141000023300e1100010800000007400000e000000000003600dd8410810740004000000dc37c070008000041508000d1100cc00120030680008001830001000d900811008002110a989241010000064045840082011d004000400420000c640420000257aac0000380000090b00000200a0000000004000000300008580200601800e0010002000008305d607800400019008001c00400f00004802306018801f00020ec008008070020000000020e030020c000c638000a7002800020001c128000510800540021c600000422c10fc01800000001001006a83e040004c34008fb81804c5300000038003e0000000871000800418000000c0000300010003fa0f87da004758000000161005c0000c408000040300480004001000000000000008000380c0c0000006000038000001fc0000000400e10080004062002000800000004885000000020030ca03e045e03000000001800ffe00000000007ff00000000000021c100002010c8000210c0000000000004000007c00825001800000000804c0400080318010010004000214260000208010800601f82018000387a28c01851e00000100020181e047fe0000003fd0003900a08400400020808010002000600040030000000002000038000000000402000c103378010000f820000c0481020000420101a1006421000009dee38600838002100184acc00000040200e400000000000008004801842010002000000003010040060000002c100028800000030c8200200004180f0000720000010cccb15060b2001ff3ff007fffe000000c0000000030200830f01000100000002011000c0040122000840400800400003f8600000e6c00003000cd0207800102c81100000028200000e044004014000400080,0x8000012100000180c04a21000004200b1020118803320d0000a156c8ca008020007006080007c32008c7011400de04100120008042000030000070300400000000100000e60206910810024201010040001400205000010300630024000614601000423020304c5e7e040c810000081000042184000bc131002110550000020c0800c0010c00c00260302200140fe0000004602000410f0038000e18b0838a000f1000808004020200080018450000021100000040020040001c00f00700000200000800202100010800000288bfb278f8048062812180080000c8801b804005fda8100019c039b7e0210040000001e00002f8006800704fff3300800006000000000318101cf403020087003f80003800000000000106c30080c00010380079800301000000000040440004603404c00000000180010209040208000181104000010208860038046e181000300e000000000003000000003800c0009000007e6280244000000000000fe0f4f20006101f0006007c400c0200018e40405f008210430200000000800fa000680080800d8340080401800400000ff7f801fe71100001e286000000fffc00000200000ffc188ad0001140000801000210400000000704000c07d8000300001000002001000000ff000000001c0000001f00000000009e0010048000030004000003280003800000030000825000478000000502306000000040f2800000000210000040200200200003e004004000c3800226000000000000000000200000070f801000c00003c1d0010020000004440308008000601809c2fc01efc00e00701f00e07e300000000000048c00000000002800000028080000640210004203200200019ff003e040044330300000001fce0187f0800780001820006040180c0000f804800206620200800000a0100001208000010001000d8010366b0200180e02b000002060800001000040038000000100400003000b0084000000806100420400010087c01800001005800083c6000000fc058000071800000c00032040800180030200600f000000e0c020300006006080723e,0x12085038098600010000240000000000008000000c038040004200021804400004000100080040404000040036840204000100000800003000000000140100000001000008060201840000340401004010008888002000000b4000001808020000002034255010010040004200080604000ec805c00000000000103021014000080010020200000000102a00400000e0c000000000670fdd1800a01f0083eb000e0200000000000004620010009000000000000106000040140f0c000004100880001100320a80084102000280e008980000000000000080040080001c044200020390038000000840019c00000000000002200440000070000a478c000040970000008080100044208000000000608000004000000004047710c1f80000000081030000000000100080000062000000000001800000040a0002100001900000010000044800000000e2000600000001000000010202001c040000418080f8008032000000f800000000000004810010000600000000000000000000000038039000008000000000001c002000008001c030074001e00400000000000100991037f210481fff800000000000000000000808000001802200c00002100000001010400000000000002003a09e000000ffffe000000000000000000000000000000000000000a140100000b0000224000001d8000006006264000000000000004c200000000001000000000600080080006e21200002200200400018090000000820000000001fe00000000000800001c004004000000a00800000020000016000082000200001c00000007000002f000000000000c000040000000000a000000000000000060842400000000000000000380020f800003c00001f00000000000010800000000060400b81000000420000200801000000003045000380000000bc70a400000031400000030000000f000408000000fe00000000000000000000000000108000000000800200080000005100000800400004400000000000c38020000000c000000000110018000000008004000002000002000008010000000080,0x8c4080000000000841410040312202011018080800200f0980281000c29a20182000840704000610002fe084804144022078021100007e401802020002181880401000001041040011250000a080000b2050002710907f189000070080100cc2f0000c084020000000044c0c0000080000800000200f3000c02008498000030004010ff00080e00880000007100c1400000440200010000020185e001000000000000000f80700030000000006028023060800048081009f0a7002fe1f0860026900800400c401010000010040000000d8058070820000000020000080002007c000630061fc3fc40010220000000000000000000000008000449000078e8000090102400007438b926307ffbffe0e3d6000030100080238086d0206203e007e10080280080080200004003595a304010000224101010800040000000e081f805204200880003ff120004000000fe3f002020002000000210001008000000000100028a00a0603ffc00fffc8001c0000000000000060020a040008404000070040030b0000008102702010c00400000e108008840600000000000000020106e3c801e3058000000000000003e0000ffff0c000180a418008001c00244002010008040000000400900000032000e00100000100000000001ffff8001fffffffffc123c0800000000b9c000001f410000d0e000004180088020000000000026e92040000f060fe00100800301842f06201800008801d4079fe300f243013281e02c000000000000040078007fb000dfc00001d81e801002000900c6402f0008028001838120300201ff1fc0fe00100ff8fe0000000000760001781a004103011c028100f80208205006200c00011ce0000000181000401c0000400800ff007fe808600020cc0440038104e00000b85004348638401000000c81818045000000100811101800804140dffe00dfe0f100130807a002300000003f8000001ff80007380000c0000000f000c009a000001c2860000000003050800e3c100000334029f0e3e010001f07ff020200000200c0020000801000000c0020000060060000300,0x112050544002184800240248244340000041320835020020081a2e800409380004c42888027a00110800152013ab8100300a024470d8102000060312142610020628001e12800902000024043401004c000001060038083000300360026a019000192038000487e3e083011000201000110218200f043910281400440a010303022c00d3c030100206000400403e800001000002800000084030100e00814000018440301f81a14820150884100100c2803a0024002402000000100e01180000001080200311a940e0100100a1f812420780581006181403b07008c200004003c1008c00600c010a0e2000000300e200000c0002800700fff810001f8102800360041185008bc00000008000000010280000406001101c3800204004fc03f80001001020307180059600000081400e0c000c43e800270018000280010038040000902501621c00c4e018dc0cff00400f83007001004a8c20000c40a60000000004180000001cc0007f000030000080800c18000000000000a01b01000000004200410000003003d80000010e00c00300040300000003900000fe7f800fe40000004003000001f0001fffffc0ffff0000002efe0100015f21902008820080004a798000807f81369001c48000300000000060001ffffffe000003fe00000000000c00110660010c4000740c2000000028004000301e100990040000000051120180008039f000008000140218000000200041000608004018000c3c2c411e1e5000000100020078ff801f80000d2000000c20a104834c802483200000a0001d0b40001ccfc0000000e03801f00c000000000c1c31ff808000802000348480420020c2011081030021843209f0c31eff801e04003a0cc0000c0002010007801010900001002988000c03000030000800010100000e000000280060029801002030a020c00104200f2001c200000003e4006040b04000087fc007ffffe00003f8c000b4302008310810100240000020128c02010013080000000000040000800400000020000038000c0806009d02081507000000000f80c04540600c000c0703f,0x60a52ac2b279de7a3f8c1b9b4899c9feef63e8d7708c10b45f14091525a30c27db93b87173c019beaf701a29c80101e9dcc69f4ab0d0008de7f19dceca9c80ff9f8c7ffe1690f96e4adefd89383eefb00fef77438f40006c649cc8c9679151a5effe01c01a8fa08081b383a0fff5f0fbfe6106403f000c4e3d1ea78a9e1eacc3c7dc0870c07c3ef5df8fd5b8abf01f1f3feb9fdfd788f02243e400e00f7400fff0e038fc0000e5e87994af67b82fefd0d3fc5ff8397dbf0fe060f20000e20ff54efe66f9cdd46566b0fcffed7100000307017a027d9e7e37c0d83773007b99f80004053c380000601f0c43bfffcff01ffffd07fb97ff8f000004a07200018768c0febc252fe00388001ff000000190401ffe3cf8ff06f83800cc3800700000007ec4fe7df4f8e7cfa61bffcb91c8fb1f3fff18007ffc81f47bfdc7ffe06461bfacf2dda321de000291006138f000001e07cff8fcedf95701c3ff3b340f7704011d00447ff501f0000000000c8b62f1e7e0b879ff83b3f3f5c1fe41af8020c0084fb88c7ffffc7ec00043ef871b737fc03c8fc03bf81fc2fffff01807fc0026efc0080083e0001ffffe0000000000000007351007e43fc80126fdfd479ff7feeb4023fff7f807ec0c5fe01061fc1ffe000007fffe0000000000000000000000003e003e6f995eaf2063f80f3c08cbfff07023fff8e01e1500ffa7fffffff81d8383fff70c0000ffe7f7fe89ce350f3ddc11dac77f800078fe3fff0404000e00961fffffefffc007f0000000007f20023ff82c3427b6c1177d37c1b8fcf5fe184703c7c60103fe1f87f1fc0fe0ff10803fdfff3e3c080073fff07c7ff81797ebdfd5f3d7eed165a8bda5bcdf6032060007c41f9e04431103ff3be03fe00180017e607ffde37d231fa72400fffcf4397fbc8185faff1fffff0522e1f8077feffc400458f07fef88140dffe0d1fd4fe0018060f9f4d80000f80000000000003fc000fff4ac79ff7ce07e72fd41f3fffcfc003f1fe7fe8c7a73bf1c36ffbffc00021fffe1193ffe3c00030edf87f60fd07c0f8bf0fc7dff0731d98bf1f83f9f3f8c40,0x60a52bc3b279de623eb69e9b4c9fe9f4ef4be457728c78b67f144d5525210c47dba33e3073d0188ea7901a29403801e9dc965dceb0e2008de7fdcfcec8a4067f9f8c7ffee090f96e62caff9b983eefb00fab774c0f5c006464bcf8ed678149040ffe41c01aafab00c1b38320fff5f2ebfe61267800008c4e3d5fa7821e5eaccfc3dcc780c17c1ef71f8fddb8abf3e31f3febbfdfd788f022c7e40ee0bf7405fff1e5bb000e00e5e8799daf6fbbac6fd100f45ff8397cbf10eb80f00300e20ff536fe6efdce006460b0fcfeed351f9e4307827a0c7c9e7e3fc0d87f7743fb99f83fe8443c400300031f0c41ffffcff1dffffd1ffb97ff8f0ffff028700061576800febd272fe8b430cd9c0003c00180401fffb8f8ffe6f9c0080038078003c0014e20fc7df6f867cfe63bffc80048fb1e3fff18407ef481f47bfdc7ffe065603facf3dda321de0007911d92390000180e05cdf8fcedf95702fbfe3b341f7f047e6f8d9b1ff5060003f80000307502f7e7ff387fffffdffdf7f5ffcfef805f07f00ff8e07ffffc7e000f83ef0f1bf37fc02f0fc03bf81fc2fffff00807fcffc80c00000d0060006000000000007000000007350007e43e480506e1fd4b9ff5feef4023fff3f823ec02dfc00401fc1ffe000018000000000000001fc000000000003e1c3e6f995eaf2063f84f3c09c3fff37023fff9e0fe1518fff87fffffff0001dbfff70c00007fe7f7be89c6350f1dfc11dac77f808e01000ff0000429d001081fffffefffc0180001fe00047f20023ffb203407b6c1177d27c1d9fd05fe1e0747c7c61100fe102000000000fe1000c01fff3e3c200083ffe07c5ff80787ea1fd5e3d06e816588bd85bc1f6601c01007c61e1e001c2203ff3be0c0003e00007e607ffde31d231f872440fffc04387fbc878478fe1fffff0522e1f82e7feffc400c48fa7fe78a0b000000d201f0e0c20b1101f4d801ff000007800000007f00007ff4a07dff7ce07e12fc01f7fffc3c083fc7e3febc7af3bf3c38ffbffc080d00f1d8e43fffc00ffc0e1f07f60fd07e0f8ffffffdff1ff1f9abf7ff3f9f3f8c7e,0xffdffefaeff7f8617e803baffb79c84dd8cc46fefc8f90fdde1eaebfff3d7267c7ce50a27fe819cfdf5dce6d36c0b9e6e7977d7b99c3fffdfe079feffde5077ff9d780ff0fbe8e774fea00699cffdc702fbddff00fe7fef4ffdccf48fcc1513e0fffadfff5dfd40081bbcf3efffffcf7ffffd643c0030f2dc7ecdc621f7ee7f3fbff2000f37c1ff91fc8f7beec3c031fffff9fdfffefffff7bfff0ff4fbffa3ffeeebc000ffffd3fffe6fcf67c6c7ffe1cf4ffffbf82ffe0f400fc03f8f37fff87fe17c01c0064f9bffefedf9de0600307027f0ffffc7fa7ffff87fbfc7fff7fc000043f8003fe0c1ffffdbffff00e1ffe07e7c7dc707ff00000277c00791fff3f1fe2e4cff74844e11c0003ffffe6c4f8fe790f8f797e0077103ff80003fffe4f38fc7fc9ff783c3fd833f80048fb1e3ffffffe7ef7fffe7ffe37fffffefe3fdffe3dffdffffffa91e2003e00001fef0dddfffffe01fffcc38e3ff3ef91ff800d720c5ffff80003ffffff00818701f7e03f81ff839001fdc60071b3ff8000000fbc807fffffff01f003ff17fb7fbfffec0fffffffffffbffffff7ffff00000c07f211ca7fff8000000000007fffffffe737dffffbbe7e07cb01fff3a019f17b7fe8fff807dbfff05fc1a081ffffffffffe0000000000000001fffffffffffffffe03fffffdfeff7fc07affffefc001c7fff8006ff1fffe500278000fff8e00183ffffff1ffc7fffffbff5f7fbff9fdffe3fffffff1180000ff00007010001e01fffffffffffe00001fffff07ffc023ffcf03fc7fffff88fe7c79ffa07fff8799bf87ffefcfff05800000000fe1f00f01fffffffcfff03ffe07fdffbe7e7fe1ffe23f87fe1ffc7bfde5b1ff8c0000007c41e1ef8184003ffffff00003ffffe7ff07fffff1fff1fc7ff9ffffcfbce7ffff9fc7f181ffffffffff9cfd67ffffffff7ef040017fca0000000d00140ef000c6981fffffe00000007ffffffffbf000e7fffb079fffffc7ffefe7e0bffff3ff73f1c3bffcf077ffff3f7003ffff07000f1d97e3ffe000fffef1f07fffff37c9bfbf0fd83ffe63fdfcff9f8e07fc07fc1,0x40082019c8179c0400400160200b019000170670020e1500000c681982030814d800fe670002221928907461000698280463c000200082010121bf8800020000018400080b01500166700000fd0400007e038000900233012007eaec1f0005200000006ff7e4430c300000300000019bdfffcf0b00000001de181100c04003fff0e83e002e030084110001ce0c0002020001000000000010000000000011343fff00002000008000000538001e20b00004001000f1fff0ffc030c80007801800623ff9b0e4001010042007ffc38fd80f000018048000048000380000001fffbc3fffc007be0000e40000001e00000180020000000003fcf8fff86e007c000001a100003ff3ee3fffc0000793b000186000080003fffffc1fffffc0001b1c703800000800000040003ff9704e1c00001808108020180000800000001c000000200000000016effffc7ffffe011f2220000020600013c01c008108803fff2bff3a000fffffc0000003f76f80e081fc606007c2c0e00380006003ffffffff0437f80000000fe0ffc00e80480000013f00000000000000000000000000ff3f7fffe7d9fffffffffffffff8000000008c820000041a3f8f01e0004400200008014000400040007a03fffbe000000ffffffffffffffffffffe0000000000000001fc0000020501800001000010000008000000000000002001800000000fdee7c000000e0008000000002080000202004000000001ffffff00ffff9fefffe0fe0000000001ffffffe0000078003fcc0070fc0380002000018382201f8000780602000200300007fffffffff01efff0fe0000000f000fc001f802004181801e0001c07801e0070402000e000fffffff83be1e0ffe7bffc00001fffffc0000180198000006000e03801e000030001800006018001e00000000006000180000000001403800800bfffffff23febf0ffff79e7e0000fffffffff80000000040fff080005f8600000080810380040000c000c0e00400008080000008004000007f7f0e2681c001fff00001e00000000383e004070200000000203000000000000000,0x100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000010000102000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000100000000000000000000000400000000000000000000000000000000000000c000000000000000000000000000000000000000000001800000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004002000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000080000000000000000000000000000001000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210000000000003000000400000000040000000000000600000000000000000001000000000000000000000000800000100000000000000000000000000000000000000000000000f8000000000000000000000000000000000000000000000000000000000000000000000000100000000000001000000000000000000000000000600000080000000000000000000000000020000000000000000000000000000000000000001400000000c000010000000000000000000000000000000000001000000000000030000000000000000000000000000000000000000000007808000000000000000001000f800000c000000000000000000000000000000000000,0x0,0x0],
[0x200000000002000004000080000010010000010000080280000040000008420804268200100140080100004000380108002000200200400040000000000200060800000800100001000e000000208000000000000004000040000101001012000000080200010000000c020000000800002000000000000003002000400800000000000000400400010001018000000000000000000000000002000000080002020000890000000010000000000000000000000000000010000000280010000000a808c0000000000000000000000000040033810200000000000000000080000000000000080000008000000070000000000001000040100000000028000000600500000000440000000080002a008700010040040400112080080002100a01000000040001c0400000000000000000000000000000008000400000000000200180000000000000000000000000200000000000000002001000000002000000000000000000000801a000080030040000880000002000001b800000000000000000000000000060000000000000000000000000000000000000000004000001100000000000000000000010c00004000010000100000e00c0020003a0028008000000102000000001004000000000006000000000000400000301000000f000000000000040080000400000080fe3000001790020000002c0003000000000000000000000000000400000042000000000000000000000000000000000189000000000000000000502003800040100040000c000000000000c00000000000000120000000000000000000000010000000000000b890000000000020000000000c000100000000000a40005000000000000007808000000000100000000f2000000000000000000000000000030000000000026000000000000102000000000080060006001000000030000000100000000000006000000000000070000000600000001000004400000281000000008000040000008000004000180000a000000000000000000100000700000000000000000140000000000000009800f8000,0x40000880029a01e2be40208140194aa408805154129c058029a054042420800582008011410ec41c07200a880000005090130b8000c19e01c61385104018094088040ffc00800103408110130d20001018011545166008094036481044d14220918c40401001000642018080010440003c000201c017c0d638040180232080cc801c6bb00f2d00620436500002300008dbe8c0269008000042440060001401c3f130108312f904c06888a301b800a00026405c205014010044123c34070004010846001101200428422006600010502bd80090000409a448800048100388000801a8410a0000818fef08404c600001e390011c09b28007000030279c080038072000802028c09380229503cf03824040789c0ef80018f802661401f0000001801e3800048200200c802811c480284700002209c10114016021140144000041c800421120008200010de20106500e7d510022080823fc14010000910013a503f272920006e0c0004f82205e70338e06617f0626207e03cc204e244683ba5f018202230b4f7cfc1e04178082c909c342c02354c022f01e40c000600807e000380566e230497ff00100000000e4400230801030200000000a01c020080020100048c0010061000024074740a098381838fffc000000000008e000e8c4e000063f00561c1008210ca31060c0042401c00000a0238280001e05000c0001c03ff02a31c002770c0132000110160c84010f78240418403f8041142620010181012a836ea32fe0601c1f80e01a0448470002025600c1801400c2d310204122fd381600606021803f000e0f4e80f40800030e0203411c063480008030507c000402100840642044800161f09ca3004000e00019d507a00e800002033b193e004250180006158e6c03483324242180800c000992040702d8119010df000001c00081c1fc00000400800b809a0403200e1fb12e00248a141008f80080003bfefe386e410389a960a004050c002280e680c4431c1000c023802a08f0c0022012763c0c0427a70280011850000000010403960d80b68180370101ff0001a838f0d80200100000,0x20c002460060d8000180044800028000c01828022000123046100111000604004082010012003802000040208821028044c4544a8400008c2080024e9a810003000060000000a000804a0084201e480042ea4200800082200088804a222a810926720180008e860138d00364faf0b261426119c000003c288518800a080d040246c0144080102a9001088c10a040b8a6000102d80490c022058000800b200400000008000402a1201004080602d00680000800902829001f2061c00240ce0b50403006000ad658409045c08d600222c42709000408801a0140d807030053a8000217a0058005064000000eb103c18010283c0302040700002048d0007001c3280000180004200000000000303c1c8004000200000702011c0008000000000004000017b9000800002210040005038812208100007ce002851a4800a00060201004800c80200000000000000800d0000e060400c404030320858f0030040000098c200001053800000010000c4400018000f801df818003958000013405a0fe704950900000000003005f2d06143020001c20000908010200001000001c6186e218000102000f8000000000182000c0182f0d0000202fa010021c1044044330200002001068040008b8a20007840006000380000020000700001108000000c00fa801ae6280701c20003800000800101040000000e04010000100060c000a558e040900000005b7e6e7a000482000048810028000000e83c0100c3e68000060000000008003c0600000980000ff2004a0f80c242a1001040412009800004018010240000003800030310807109000008420000000403031cfa28020601000238080121002520400610008882013c80000f85fb10000094c4000c0000080830138607191e0b000119904107ff004000d980084204007ec0000206008075c2e004004500003800004f9fc4001e04e9000000040000000000000000100001184000056801c080000e004121800201000440001000500040233a0002008000001d8002d00028000000060126b0c00004348020dc00c00000600518100204400400000,0x8001040843421388011449195022621c00002206214005000002048008c30b30940000022602002321880004408848c8008803c6080412c01084023f4c300001000084140007214e1005000431e0c013500045f6000c000708044022d8040005000180000005c003001000041000a0001b83fe80000004022010004140880c04000009a8009608000481000a40000202c4004800022044000000040050001279b7c400420001008000000400781d8020000004000001b81e3c8900180003001400608000206042003000412230200f0004000000400000038104001900000000005fdf06021401c0dc0000e004051c400a0800880002015084387d60100d88000070420107f4d42e0004040353b0005800131e000221981000ffff5ae0128c71480300086020007c001148340012080003e00880000218100c0000400080880110000000000201d9e01af218200f8180004000010000060000c10480000002d9333053ff38025cc00838070c80080014010002c00003180002000c1000043006401220000f881200000000002000281000200000000001000001c200008801dceb4800ffefffffffe038e3c0f0387c50fffc46741803e1000005804d8434024001600000000061d57264400060003ffffffdffff01bff06201cfff80000020210205800400483000004000300000000780000540002e01870020008202018081000fe8820080020020000001900019000000000601800022230fed100010004182803c07f1fe00196000009f8443b22400c0000006002208100c00a07870104000001800099000007700001fc00800000007444803044400000000002000000110001008800000800200406000000008447e7b48e080021ffbd2f640c860801e0210001d319006a00030000021c00014880001001000086600001c08c00040313700000880000800001a001fe431528000007ff7fffc40001808001fc7000801000000003a0010111040000800000c000000000800008098000000024080026e48001ffff02208400b0040c8070000402c0000100000a11180000200000,0x40052280a082024000047e0a8808485001ce201441c4008210050814052505414b001028a1c000008f10c903012639a10803210052c000042041a6801084023c9ba860fe001088ee00c808880630aca0900200026b20926604118049228500040cc00300000b00f8812200000581008380002605c0000020011e043459c2a801451c040d426416001b0041b008700129ffcb90031208a00001a401600420003df2c060000800870861900004382c484000f51f481120bf00040c1c0360e21cf406c806e02409a409229c384d33000c5022006a8468044236404000600030017800403cf202031a181000000edc00f00b8609001210f30f001002273c00010467007e24181bc00000a01c18000001c0049f703008c8063d01e61279f000021078c000e940c2f0400404202aca6a5433ecdf7d1180fe408235403c8e1be040202780734e23215e0002d2e200fe0000000301c1f018ca0043007a006b000f9104040112080c10c00c00480180044100006100061008021030600018008b8100040db4c800be05fc62000800402003031dc0001ec0300000c03ffe000007e044011127e2114a7ff0000000000100000000004830000001102261c023e743807100000012fe000003cc000000a8808007c0fffc00000000000000000000030001000f90000e002042221000384b180840e5c010000078c020140001a0001cfff0000da1f7e70c0045d8230008850231030054140ac77f80040981cff0c005000000001cda00c7fc1f800000a00000ff00020100081401a2c2100905d012f805b0000002a04620027610404e83f80f6cfe00801fff3e0c80884fc6a80c5f8a0d8fe03f152d806ccc20403c8410374089f9e62a004360b8000030f71ade000000801040100e04020820088221908000040860208100103a68033e050200900020003000000c2008c7880102011cf018044e00040801f4d8f80000000000000701b200041f7463fafa74e01880422023bcfc2c083e0422d68008133d140000dffc099040d140023fa600001ddb5001420a5320840300f839ff023008010080749f4f0c40,0x20a000420231580a1e810140000200acc80005c930000d208e00000000800830800c20865001418e00410020400000401030088021038e43860018560800000004040100160010010902040080000001232c42401000050020c4000001405052111a00c80280200100940de4fa74b078146100400000000480000002841800c002000002010040f4841f1001a38002560000018041101000400002000314080200000000a110404008042460029320100100401000040010c0000004080000010006a019c00201808040c48000004009d806103b91920800800001000008208003800208000800020000c00021c0018420001c4101000040006050800028020800008020000080001020040080200a000088010000004004006000000008408201080024040821c1021811040028040000020800002401400000410400004000200080000080000001006100000660ec040408e0243904220018103000020390008064c000000030100221000400378a700088008000000000424600060000000003800098000400600020010400000000000000000e000001e018000001800410000000000000000000000011c13064000010000008080e00c01000038026a8080001e0900020082140000008001800000000000000000400205300000007f0401040050028010b0000140000880a300003858000000000120789e1000282500200000000300004000600c0042c048800400000007000000000100800041c84c001070000000000074629f0000404aac400a1c014012114080c00000044180000520000000800000000008090000178000000000b0300010100007002000000c0c242120040008000a4080400000004ce1c1a0018400000210000024010e238025000002502040400045ffcf0301d80000022041428800000600002022700000840c0042000620000000002003001b8608200000000000019800048060c0002200080000508040672acc85043001000001840280c12400200160720000441b02099184008000080040080040180550b803000040000018100e0400900108000,0x9f5ff53dcd05200140425aa633642041105612208d538049300eabeadb11730004485638ace18481d09c844537da8126230054355800113a188068a12544093c71f38003e13e2f5c0420126900c19460e01088b9698019963f010734980000480825ac37e5707c22a22a4218040b0c86a19ed406001633c37aa1585454a2633139238000704135001a4022a64c0f431104160105ab673fddb83bfd1ff08bf2c00cc864033662589f8763d7f9452c587e04b5a36f878afee0800c0010001861ae879819c03409b071799a38128bed800000006d88166ce1f23f2780ecbc044777fc0808e0020c04442fe3320298310e0c0032e044480478bfcf82802078065cd0271f7bc0f31f6f0080200f3f3fbf0080606078f6860102c180027e0000084134c230e84249f75839d9c00e38695030ecdf5cf6400203fc1a4402341bff9b9e27d33c205fdf7dfffeda0000f000d018800041f733d9c4e8dc42006ec3e020fc08014008081a00043c50120140028f0010000020010070104a0061b854400e000634ac08a0c103990306009370ea4cc13fe0823fd4f7f03dc0018fe7f8039a51c200002001000000000000001c2101c078300ac0003a9014300103e5bb84080514b7d90188effbdbf04000080913e7e10000000000200007e000599c620001f80005e1c19a878380c05cc7bbfbf634f00f1ffc06073f81ebfd1c400e01c005c0c023f488f301404fd01f89f933dad08253ea653f807f988001cff04046000060001f100717e02000000878218100f2000900511a01ef3cce8be593440207a1e0189c8879c0fc71f0000f03f00f6c7000003ee3f9cb00322e0009b3df8dedefdc3f1b0da86dac9b07035c43b7da0801e03b0020400000027084e600000080030041e2200bdcd2cc0842da0100000bc66063f8790549680360ffdf1907f8021043bff3a88c07147e00023e1cf1e0084000000045eff7000000000201fe70181a0388001f43f2faf318190c00068bace32bf73f043bd5f3a50cddd3e00843f3f00040dc400067be0000e44c320449f230080c7208f02200f8fe06440e07a060807fff,0x9f1ad5396d0c2001c003052433662209100006aacc0b904941aab6eada9072300540c6040e2a180150cc04d63edc8216236002770d00013018125021a548008060538e01f7ae06308c25026492cf1041059488ba808000d01b080726983c82256201ae37e574d81c054dc018000a0c14419ec80200010f0946a1ddc8221143323823b83fbc0009018040a706440f48c020143e3868674fddba1bfc9ffc8bf23c0c180480008918378663589ac783112e2100a087ae9240f7200200210034620a89201920113449900903013298ed8094050a0700627011853fbf868fbc664e07fe1796100002902080e3303106300e300602e39c4e7070bfcfc900400000a090070143c4c01f6c00128910c0000000c000024606081982f8004006000000004104030002090798305dc02031820488130000e60000137c8a0422b2201fbb9ed0570c60dcde21fffc2000600050080500002007031002a8dc858604c3e814f8018c4064f00a00084382205e880001001a00f811c601c3c39fce05b9487830f809881415500203e104187f5c16f03cbc3fdc693fcd0fe1bf3ffe0ff7f8039bc010c800000080000100000001e0400200804002e0041a805440010008bc2008c11537e8fe0907f813ff18be003063f001000000000000000800008000800006000029e021d506951ce31c07a0c3f634000f6fdc00071f8beafd0067800000071900000008f300000010e8117235cad0c203ea2538c07fa10e1e10038892012e876920e01818002000e01000400000d0001000904b12493c2882c8026c06fa09e0789c09bfdffc01e081f00c000002000370c000c1f30000500802038011e07014402a002b81329e37427b53009a723007c03180010010480000c4000040100801818100121c07dc4040de052000fbc6804378fe070083c400fafd980ff9fc1803fff3a00c88107660fdc0e00c0440800198e2880b2700008000207e000060200000400b0000008318016c1046080003c3f7003b9c0173452c40e3c4700003f0000f001918000000000980098229f020010078c8050a00fcce56d60e27927f8073bf,0x9f1ad5395d04259f403ea0343fe4359336218a208e23e84f804be2abda5af288347148410c24023170ae354436f9c40e630880352a3c6130196c40212772f4006053b001e16f46913730e17269c1334e0050a8bc009f60999b623fa498002ca08001bc3fed705ac00008701d000a0f04019ee03a3fe9c311c2f27a61800053343823c3c03082810a60e02a4e540ff4000014400028670fddbc1bfe1ff0cbff000e0d877c400d1a17866350984500902fda0aa007c6c340e80bf003c89711f00af101510612c002160d020032ccff9d2000f18540026101883f27f08cff847607fc6041007df0619010f7b100003e0e0049c2e0246888f0ffff84080387d00090dfa142dbc01ffcbb4d42e000404015bb0701c00730e907c0088d0607fff5ae0030c4021b3b071e3239e7c032108000000000e63f810b7c0a1ec3f8001f9f9f007b0d625cde21fffd041d9e01af218210fb9a07031000a8ff387184cfe048f866724d9300ea07f38025cc6033b071f8108f0156207c4c0c0a31863854400003f000046200000381f890801098e08c803fc1003fc407e03d00000fe7f803fe6e28000dceb400007efffffffe038e3c0f0380c2cffbdfc095803d2c02b8586e09163fcc000e0fdc13f08000570003e80100001fffffdffff01bff06201cfff8000041ee01905e8100c4bf0fe0c3f73703ec8fdc78fe1fe1eaffe018700e000504025c0008f3feba001808017439cef0a323eba538807f827060200c0502fed100024000e01000201f1fe001960600d9f80003360a20493c09f2d02245030201e79efd0d39c4fc01ef26007000e00180fc0f0000c1c3344400001403a001f06015800a502c01209a0f0258e3409e0406180000000007e7b58100c400ffbd2f6c0c018c80021c02cca260da6b00030ff700437e788580000000fadd1e37dc001003bffbb33f7018761500000002001300fe4315320b2701ff7fffc40001808040fc71800b0c0400831f810d011718000303ffc0c0180173050c40cbc9800003f80a100226e50041ffff0320800809f02c0270740b02ce00f9ce26640f078260a073bf,0x60e528c6b279dffcbef9dbd3cc99df6eef7ffc9f71fc75b45fb55d1125eb8dffbbbfb8ffb3d4dfaaaf73fbbb49077da95cfeff4ad7fffecde7bfbececa3effbf9fac5ffe16d0f9ee7a97fd9ffb3ec7bfebef7744ef5ffe4de4bf788347b9fddfffba12c01a87a3e787f7bf63fff5f3fafe610e7c3ffeccda3c44a79fdcffbcc7c3dc13ffc1ffde9fffbfcdf9bbf01f7f3feb9fffc7107022422401e00f4400fff0e5ebfffff663e87994af63b83fefd1feff5ff8797dbf0febfcf3fffba18ee57effe6ffeedfffe7b6fdffc077001dbf1ffffafff59ffc3fc098777343fb99f80077dffc7ffffe343f1401b3dfcff01feffd03f8377f8f00000f68f3fff9bf68f8de3c3f3fe000bbdf7fffffffff1f7ff873bff9fff6f83d88eff807fffffffef6fcfe79f4f8e7c7a61fffcbfadcffffffff187ec3ec81b0fbf50fffe02441bf8cf297a321de0003ff1dfef9fffffffefffff0fcedfb5701ffeffb3c0f7f0467ff0dfffff107ffffffff9f3bb97cc9e5eff9eff67f9ffff5fff801ab8020fbffbfbbf6ffdffc7effe0ffefef1ff37fc03d0fc03bf81dc2fffff01807fc000f3cd00defb6e0007fffffffffffffffffffe7f53ffbe47ec9ff3ecffd47ff96fee34037fff7f007ec00fffe5f617c0ffe00001fffffffffffffffffffffffffffffbe0e7e6ff83ebf2fa3f01f1c09cbfc10f003ff00201e1402ffbffff3fff81543fffef70cffcc6feff7f889ce110f3dfc01d8c77f8002727fffffd5dcfffffff35cffffeffdc01fffffffffff7f2dff39fbe7b5e7b6c1f66d17fc89fdf5f81fe763d6c61b00fe1027be7ff0effff0ffffffff3e0c3fff1e093fbc7ffe1f9fc3fff5bfd7fedf65b8dda71c7f611e37ffffcc3e5e07fffdf3ff3be0fffffff7fffe68fffde31d30bfa2247e7ffff0097fbc8784fafe7fffbf0522e6e8077fefbc40045bd3ffef8915ffc0fff20753e0fffbf7bbf4d801fffffffffffffffffffffee8744ff7fe7c00fe73fdf9e3effcf800ffffe7fe8cfa609f3c3ffffffc020a5ff3ffff7ffffffffeee9b74400a105e7c0ef3f7f1ff0530f9aa01787d9f7f8c40,0x2000082000001000008000000000080014000000200204000040004000240000100401b205400000000800002508001008000000002000001101081004000000000080100008048000004000800140000031020012200008058204602000044410000080518780000820000000100001181c0003024010800002300000804002c000e0020600000100000000080c00060001088800001c000000030000001121000000084000008000400400000010000000000000014030c00044e011000000000012000084000000d00006240e000000008000240004008000000000001882003800001cbc0084e4c200001e010001c03800000000030970c000640070000800000000344208000000000e000008c000000000002771081f80000000109030184000000080000000405230000000001813c1002458008000000402040000008000000000000e20106000000010000080002040000000000001080039800b2000004f80000000000c44e82060e1006000980200000000046003fdf040040400900200000000f0000000000000002f000000002000000000000000030c32ff210491fff800000000000000000001808000400012200c01000000001000880000000000000070001a0de801000ffffe000000000000000000000000000000011800001404010400000200000000000200000c0000100000000000000eabc0001000000039000004602002000400014020000007d8d8000002a210000001ca3000000021fe00000000008800201c6040840180002000028013200080600000020002003000fd841800f10000f000000000030c000e1f6c040000000002800000000000000402000008001e1c8000033c1a1f800020c00001f00000000000017000000e003401d018080000000800000030001800040000001000080004000000400000001ea003f030df8ac1f000408440000fe00000000000000000000011780b0090100e34080020004100004000000000000009320000000000007f5a00c000080000000001164fbb605cfa183810408000002010011f0800000000000,0x0,0x0],
[0x1e000000441004000000014010040000205000000040000240020d00400a60340100000000000250000000800000000206400010002010038000000c000100008010000000000000040000011000002080043010206402000004404000000018400000800000010500000000400800240100000023000088000428000c000060041010000010008000006000100800010183000000100000111013040000040000083000180000000000000004000000040208008400000000000000012080000000024800004042e00000000800004000400800000010000180200000002183c0084d4c200001e000401c038000020000300200808000004020802200c000100080000000001040008c00000000080066000020804000010006010010000000000040c400200000000200092010024020800004000400400800000000000000002001010000800110000800300400000000000030800390008a00010400108000000041c2b2160b704010180000000030005601b018000000402900300000480100000000000000026000000006000000000002a0002000000010000070020004000602000000001000000400000000000000000001104880000004000000050000d08e80100040300203020000f01803000000000000000011000041008000400000200001004000200000000001000008000001f00a10000100000003100000260200200050001002000180510d00000008006010000ca300000003180000a000000000020046210040100000002028202270080604000000002000020f0040000000000e0000000000303000010600000000000008000000000000000080002000006108000033800404c3120c000002001402000000050000000023c2050080000000008000000200108000400000010000800040000004000000808af000030c00a0000003000400000001000480000000000000010100900001008321000100140000040000000000000082000008000c000585a0000000800044900010600bb6258c2101802000010000010011f8000000000000,0x1802f34718001d94003a98480a85f10224218002e5a3d20904854030080ca20c3511006808d58ac020be341c04dc458802409153067c40c4392c40881589e40c11110080b8d0cc86304ac13a19e80b0e0381628600df610607ab8fa848802d856642b100f82b9982b473f109c260b202406051ba3fe0f61040e8724740121155670894b3e00a840b002806c050035002030600184ce18f4030108c9cabe3e000cce7a47840045937370244b825588950da12029d0940a74d5b8d13c810c38a5ab0c9560634023a2684d1e88794c99e3006f022400031132a63187693cff18b37fc0581e5f5f0001016d23212125c061c018621a0207888bfcf096843075080009e9a2048471c646f4d0ee0004040a4bb0021d003b0e002c4198ff80f77852e0035c1282229202c221a07a228ac03104016710c340c488005000b1c43024830041414380b000a49f20c1d92f8af210204edd0d430880002008a60a2ac0458f4607b25131cf03fc2002588008e3140c90007890646459c0f5e8180010045a04eb46808c4f2cf7b70808005042e3694a59fdd839e8107c11e3c3e0000001f9a029a191dce24800ff8ffc3ffe0010c3c0c0309800ff804242d8038019802500408003404c002000007809801064165a735a003fdf8f107fc0003f806201cfff00000280e0e64025740049b000012c80200007ac07800d103a092e03060022005944c7154f8f0fe8800480080e1001b9ea269a22408007b8cf0a5e05073e89ec000114cb4f708c0407f1d0001960685080018de1a1002b42108400200110104485b966004040002206083063871aa0cf1fc079b62fb4e44447ec0a027c300e03034190609866c84a80d324400b46b06c25ce08453207b2424c3acc611ffa92c640d902a91820006080018186a20230940040192fc258001e508d3a226211144262b91f05b1370023f31094018520018c1fe40150ba4d1c7fe7fea440001808052fc70568240cc685460000810130010f1c9c780c024010705312408018000037250000026e566fdbb6f02229004011073147849110ec038dbc091ae02662015008bbe,0x871d0838e3978061208042b2304008445ac04834000820d41000280bf78051800224d0010200000852000a0131020004e0000c2410802109c0008564e05200e04864900340081060468420016006943098501d786f0000d9700000029419c00081190eb705d00220030800221d194ca0b88f8e440000090106040010140080008820030c02a01100fa80c92e000c0a74e4001c02010630b44a6c70634404123c00004000000000088800804000240001006c0162f2001800a0702000002040a50f160100005c4400792a1100010400841001c80076c86c0484278140100a4448000054120800402801240021cc220802de00804444000100000005200002044700050085880000802040000000004100000020000800303080100040083080000800825940d8d20024c000104284efbe000c2002032000a21f742220a0100a08834201f40104000192c20c04000000200009200806007414700008518b000806005080220000210000440030080000c08826412002000080400000800840010986a20204000000300cc0c280894a1a00201c0026f0108183c000000040004101e6e200d81980040038001800820003008660c003d0c84200050260358810803343701c000003800246fe212000080007c000040cd80300000400000000080000176071911c883be02406b3cd1530001c801c0002241c060c00001000400021238800030800006811e950100c004009140d99667e0400001a000700140001000000400801000380024000000810d1f921002000050a1a108145824080f1b1200199204200005410402087800422000000048c0400800000395c580410150e00e0100401800901c201201043001030a20b08040380008100101828000001002047902c747f01400822e301081c028f22c4680098006010b7085d98c6c63bd1942c03a000000400000001e0801f012e0004081000000000001100000000002d0000a80d03331220089e97ee000bef0032006f0403fca8024cd110000053fc0020401040000900000000040d700002000a8004c6c002072400204001190002200000,0x486004000218024300c501508d2806f84b5e24a9c050250409a9154c04210cf108282a9601001d288841c8c240043c811c3260006703be310893324400261b00464cff10460021a80a113e84e2122081600e004081209e10001030410308107e100180020200208200140e290284821850100040001f04ca3893058008f9a9000058008001e16a04010700110bcc0108034381ac6010008290100020100410fc60000387bffba0cc809143858027400125000080003c100260702c37eb0480010026a839c00401f10204002020040c90180f88bf810200108000466620090080000a0a000a0ffe14002500004803f001607c81181387040000853010f8a93a2060401d093000081092751fffbfbf1b04ff100ffc481ea01900600010887ad1fe40385404900033edc2100c1010d00780090011ca50600010c014c818c00003a13442c4002040000062006c0150defdc2102c200001fa851108104052422608080408ecc228c03dffda77ff00812d20240000eaa00043f0a00e7f885e00025010081332064c04127f70280942640060410000009000080843c00018010000400008002192460007003c001ffef3c3f3fce173f003fad4487fc7e000682fe0679403033e05f8208010017e59101a0fd0200c02070ee003fffc07f9dfe3000fffffc802aa043c000d3b24fe80041189ffa3040387fd110010001fcf9ffd1e0000000aa008200174006310800840048f018081c088400400000010200011212fffe010022046340c00e27ffe69f56a05fe2001f3a5c00000e790001dc804000100604e13821f00000000b0000007008003f0200c02043bbb1000078400960920c00021e00010400035448384000010041044040040045bd8004230f40056d39bd21000870a40011421800414891cf43840040200066e1080010200005038000004408400e08fe100000080000002143001bbe2a0000258018015bbfffe7f7fc0038e08092004802000406845e8e042001000003bc40c00f80000240e7f801c00000341191a10124490fdc8008008102014040009053c1820148e8005a05f827f0401,0x309831813d60e43cc03a900502842103a421d2040423c030420482a108581200b3d100419ef00243248e35240cdac00ec1cc841d88bc4088012c49038c01e44020120061a96646103020c1600005434e00202000001f60c81800418418022d8088303a8048c459458ba07042381001600701403e3fe002000460fa4194005603108383081016859060c0e9cef4035004243c1e0080654f702868dd1ca0c3e2020ccfac7840040a035066081a450836eed843fc0030c240e41b84c3c81028600c331141c618110606100004101ee9800901f0754062c088841920b1084002000ffc70543df5f00060388010a1059c02001f8362204c18f0bfcf000883075401989e952290c63f676f4d02e000404024b90003c00337e142c21982860f77852e002ac00299240f0412250f9123020c8811e084e634838f7d0a1b4103811dbbd41640a82208deb5fffd011d9200af210208e9c143c70401088005ee140c0948f00580251308033fc200258800030440d09080111000b82c0041018000204205a1432104400900810d80821230810026923c40063d4808e0353c01ffe7fc1f9a020c001dce05200ff8ffc3ffe0010c3c0c0306840000040a158038000496500c0822740c01fa07d833e02081064004400b4003fdf8f11ffc0003f806201cfff0000010200188422042048300040120760010010078002c804803e0106002800d4000940800d3fe88201c010020b1c8508607621420817ba00200204480025ec000120041080000e07f1d8001960200c800800a000a084114000e4262050a02008207914c3dc0fc89e01c083001b89401fc000410c1c14444803970408161c2500601ca02780332de0803187b08fb08304310402c1840a4253000c501ffa92c640c280060002038080440186a56c3094019bb15794181060a00e0804028062800011270031f701077400c000060004001ee4015504b2007fe7fea44000180802cfc7080e20000048b1884130815180402036001c0190170020cc6dbf1802003f2000020a6e40101bb6f02248d0401c800487274c002c0c0ddca40000206806c8073be,0x8702ca3800840000210000201000880010000002080012c800020010d2066002040004002000000040300200820100200200020000000000004000001380001008810000000880020400000804c8081001108cb000000000870000000080000000c00501000a840000018010010a4c00000e8000c0000800400000180004003084001042220000000000020000300401588000430682000c00002003400800018020000000005110240004200000000000880003020100000408000000120542c00014000280000001200002400033040600000000340601408000808d94020000000000000000080200200000200804000000040000000000028100000040070120404200c0000000000000000040000040000080000800660d2000000000008400000209000800180042004503000200210000000000a0040a306000000000000010a00002000000e000120000001006020420c200024c000103a104010060721000004000000000000010381000000f06040104000d0030002000018000201000001000188000008000100181000080004004010040000000000020001d6006021000007000000000000000000000000800000021a000001c01000002000000c000000004480000008080202000800000000000000000000000000000000000c0000280c000000001080002000044004000000200806000200000001000cc4002640400008780064990021200002008211100800660e04f88240000100000008840b0081000000000000810200118100c00200cc00020900002010000440800a000200302002001404e404108000bc0432008000000000020380800813186041180000020003840000000800100000003a100000000010202000000000005d0002180c6c010004280000002860200680010000910000c5d1806c00088800003000000080014023e0711e0020e00040800108da0000000000000000000000040100c010004000000020200009d009710000002030500080000000000003a1c8e00014048000000010270400043828802023000000020306c00000000000040,0x46044018000000240800024005000008102a80080284020002001000008004000014240001040000000a20800200850808084000008000840b001000a02002006201a6120101c200001531444002408000420000050840400c00010000008800082421022008c00014200310c007202e008000000080048820480646420183403050100008006020100020a80218210040000000080404024003080d0302080800000000004264000022807eae0200fc04408040b00000c0000311100000080000084058008c0fc4148032002100001500000800a00a00000800042040020081400000000000528080924004120000020000000140304440e0000105f00108020009239080000000000000800200002000000055000000060000000000110000000607001000a80100900810002288c2004c877d08800005021d83c59040890400d8a1b60c2100004200000036001283cf000009633000b400000100020800000083400000000000200400095400200104b800000b0000008000000884400480e0816281000024140510100102080020710201000000000004406588051100002023800000000000000000000000000ff801021200c0005a810018400008080000000230689800000101400a0004000000000000000000000000000000008c4400001620100000470220440000b18000000263340100000000200a312300ca030d0000cfa0e60145b9c1200012000050be000010008000c3c380000000103d07b38823800000000001e130008104000a00412f184680400482025099982048380000cd804204c00000b100000819800481800000c0000b1e6132408200c8027803325600001c4048948006808040281abb0000415001840000000020084848159e28000ce8010144600001111a0500c00806099a21020601001023102d081808000a40000201e0801c0500100000210b24080000000000000000010000007400301c8b345a84300400890200284e001af054006002c3c00031c0884200228000242400000001020000001040020914800003000a40000040a068000800,0x2080008040216188c1402e85216300008080120003040c22c208e2802122800400c04000a001908291000139b12100202100132080000170400008206a40001c1100008c1010081141280053080010001821530cace0000260f28840c40240000d22003c91144445340a0304c0602002a89031810000c1198208002a800800241a744440804c3a03000000008c00a678005883952b0070004400038000000d00020000000000a200090180444ad0811000810270810321188001140000083180446000c0028b205840d018814b1221080800000014056008148700103200653002450088000000400401800201800000000000c020207a4030ca941c000642080002401400009b0020080000000100000000180407010506001009900000000040009464027040000160300321006045cd10198090000000000000800020080a03310357071800020c00008000000008020000104801302a02010002c0000000014000141880000000000000000100000000004142100000000020238607b00207b9040902846e000218ab18c86800a021918302f830208001ffe7f98065946020e000498400000000000000000000000008000003018000001d87000002a100088021f807dc0418670020005a00e4180800000000000000000000000000000007009012800900c0000170d046800008061f800608744aec0000000080e2c48003349002000000041808040000212c4844000000000280400fb8142c000000030c00904c348400000000000002000000c0040026300000081000180000082000008001c0fd00003c0b039e5148300004023018020000800008102088040b010e001404000901c200000b12040a412d338850c0000000320a204000000000006200124801c08431128400128000002c60000028000820001400e00808435428c00ce00400158004043e0c23e1025000000040c41210000000000000000000000020006d00004004000080000310002018b00000000800003800300004000808509d000002820000000810004802008000000068022002040f020419000080f041,0x40650400800a020200056502800a12b8011e24890258090399201d4400810d790808b2be010005000a41c0c2402039011c3b604271039e0430933280000c0b0006a86f100600214d09051e848200a0a1e08e000200009f00004906230310907b720000080200200000040c440484001800402001001730c2b81305a401e1280060004005010140949b0f042123c0a1018080002080108002860002001c200dc032004083bffb00e000900b039283000025340108083c8e130000003768c41e300880aa39e40001892200212020120000010e02bf81029113201800250060a880023a0a02020f9e04290082100001f009a03940181bc704403040000c7828b80020401d003000900092311fffbfbe0a04ff7207f8401e8529806051e0000a51fe82396880c28081cdc0300cc80850002810400040000080154020c01862402021a005c80020400000d002602c50de7dc00024100001fac0a2c59e49000036040984006ce000000c7fda33ff8c000c20200098a88201e3f234ce7f895c0860064890001000000000077c43406002014c40140840080408c2403e00180200658092c000210258000100000001fc71c3f0fc681730002910007f02e22248a7e006850833c201f821480a000008300080001ff000000020000fe400f9dfe30007ffffe00000692020140b18f848088808ffa3480007f9c0e800101fc78ffd5f020000240004000174000200100c4604200080004887000028021f10030000012effe040020000400000e01ffe69f00c04060000c1b5c982c0e711059d800cf5a000600613c01f00301081900c2000024003f0600100000bbb6e00838040060884407031e803fcc400304ca384a5040480000c00000000184880a508080042d09bd38022008000101000002014a100f4304000808502677046240020009021040802020800e08fe0086101c0100000488001b8e28a3048200080003bfffe7f7f92038e160002cae21044006000e8e0206cc808003fe00280f8110124067fca2008000f40591a18000000fdc2008000c80000043208113cc40030000000805f915f0400,0xd7775d39cc4d3a027e4743a7f37c22bd111e27e91c5f85c13d7abff2fb914f71cccef79e4d2a6517dbcdc6c777d8bb733bb678fbf9039f46f6d3fe3b6c440b1fb7faef1de72fb75c8ca51ee18201f0f1e69e8e393e809e306b0d4735ab74537b77ae6475a7127818400c4ed0058e4c1dafdec002001703e73b335dc622ec6eb8faa7a8053d5153f49f5f36216fff439b08f4e1e2197b3f4de3932c1fef9bf0c23d185c83bffb05f79ffebb5bdd0336ae2434e16e8ebecee38002c0376c902ee28c80be39fd2881d1ab32ff7aa9edc04beb0e17bf9d66f5d27f5f08adbc74deb7fd902a0c020f9f87e1ca5ddc2071fde9a03a7c5f9b877fbfcfb202907828bb902762df20f4ff6c0092b11fffbfbe0ac4fffe5ffe471fdae980605e00000a51ffc03ee940c4f7d9f5c9d81dfc2078606c3dc3c6412097ff5864a2e19c7f8fde69eb8ce15dffe1fffcd100612850de7de100241bdf79fceaccc79e5d03f4b7ff9185c26ce11f000c7fda33ff48428e373b70d8b81a0383f234ce7ff73ff018000a97ed190130058f077103d371eb4dcc7ef6687dccf7feffc03ffffffbff9a6014c000210240000100000001fc71c3f0fc7016f0043a92107f01e220e8a7e937ddb1fb03f9fff97bf56700082e9ff0cb000000000020000fe400f9dfe30007ffffe7d115f3a1a880cb5cf93ce8fe8cffef4fff87ff0a9cebfd1fc78ffd5ffd0a10223b0ff70177101608375af7ecd1d683fa6fbf80ffd10f1a10330806012effecaf0b00b067e000e01ffe69f00fd6064628c1ffd5fbdcf797ef9e6476ffa7a0689e5bf9dffcbfff01d20fb0019a7603f06221d9f10bbb0f060b93c0e76ece4e78fbee7bffeddbb68efbef2fba6108203ff3825e00184a0c85ed400042d09bf3cda552a01c10f3d647fa1565e0fff6f65b78fe2776f454e6e87d7997f18791d33f33a4ec8ff5f68af0c0180c01a08001b8e28cbf7f000080003bfffe7f7f91038f2100d3c2e79b932364a0eef7216fedf7203ff823dffdc213e7f67fee23f585ef71d91a98820000fdd2600bb6e78c6105b220513f0778ff0e55fa0fdfe1dff7bf,0x2888a2c633b2c5fd9fb898584c91dd42eee1d956f1a0723c62d5400d046eb08c73330961f2cffafc24323938880746dcc449878406fc60bb0f2c01d493bbf4e3c80510e218d148a2f25ae11e7dfe0f0e1d6171c7d17f61ef94b6b8da74efae848855dbc258ed86fffff3b1a9fa71b3e750211ffdffe8fc3c45cca219ff1391cf05583ffaccaeac6b64b0d9de90001ce4f70b7e1df68cc0b319efd1e01074023dc1f7b37c4004fe08600974a4207cc951dbcb1e917541310c7fff37c8976fc11d737f41c603f7fe2e54cd02cd56007ff6f4f1e8406a990a6d80e0ff52438b114801eff5f3fdf061fbde3d6f6fff8e03f65fc59fa3e4788000003dff6f87d7446fd89da0ff0b0003ff6dcee0004041f57b008da001b8e020167f9f21fffff5ae013fc717bf3908260a3607e207dfa79f93c23e39bfff7802e73bdd1e67807421d61c721ea2001e00032eff9fd7af21821fffdbec20b60715113861a2fc3bc803fe7abf931fe4fff38025cc00f7f7f3cecbff6747fdfc7c0dcb31805ec03ffffff56852effefffa70f88ffc2c8e14b233810bf782330807003fc000000400003feb37ffdefdbffffefffffffe038e3c0f039fe90fffc46def80fe1ddd175817d86ac604fc060006840798fff79fe01f341fffffffffdffff01bff06201cfff80000183fea0c5f57ff34e306833701730010b0207800f5031502e0387002a000ffffddc5f008fe8bffe9f7aea308330e797c1592407f007ffde5efccfff9fed1000ff3f4ff4f9b07ff1fe0019607f02bf8fff73e403a042308683861bbf9085e5f9761a4062003400ffe6df04ffe658ffc0f9dde263ef444f1fff46c3f189131b98704118400122449f10410d040ffffdfc03ffda4ffe7b7ff7a12afffbd2f640c325fad5fe3ef2febbd05ea9a1f000989a48703d8998bab59178287680ef86e6cc0c45f13700a08ffff3fe4fffeff7ffe471d7740803fff7fffc4000180806efc71dfffbc3c1964ebbd9b5f110cde901600dfc007dc2002bfec18098011dc05ffb08e26e5e77dffff023dff8fff3dffbffbcdffaec1f88701f1bbfdf0201e200840,0x20000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000200000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000001000000000001800000000000800000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000010000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000300000000000000000000c0000000000000000000000000000001000000400000000000000000000000000000000000000000000200000000000000000000000070000000000000000000000000000000000000000000,0x0],
[0x40a883c43182c180803819484015b1000189859225803a3c4054402c0024b01c03010025e80598880440001a009704c0c4090104054000b00300818011894041c04102e912908800c24a001e1dfc08021d2551868144018402b2880e440bc80088448900588d80003461a10bc060200600001581a100f01844882008481301470550143ac02c080b04208a0680025ce480090c14f48cc09308eddb801020120008e000180010fc48000144a08558c95003891a912504314c4e6114403e65c01d2360400e8213b40c44cc028512c082366400080042910a2d00e0e75203030100402f57c39150018018152a231d8412065415012060700004cd0c536c0340004e009920c40b102309510ec0400001813821000200404010463c4121c1400200021e0116bf090810083001a041dc269892001338107e5000c7204a14618050201414001880200001932e5b90040c00001d098a8420044b11002000a080088110487a324016e0600200a03082a4708100c0060606c070704d40018848c58fe7fec4081004f8ced270040cc8080e04b02181893582030901003a000000010d1a08ea3000002008b8e800c3840009000010010841009b006c6c00c2099802009288600403d00020040582109020114006342045800800008000014802042400004903902e0a0c1a571612001000170040000030000800c5030000064180403805954145005000000006018320a1001308396800004036022c90a58f005be81001040140f4f64c18000b00040000004021c01cf81a010a04216848005999880048585060800400020c00a408704c006506017f1992240e834961ffd04810008000308604c1441000603070000490609ec11d003c5104880460c37a00a019890400042252a05da10f2c21810544920830400804840108010822191280004008584e2cc0e4430000cbba610d30043f8058580a4004230000000e00600802000000620001fffa300c006c6b0020d20000109002019100050c28003de800000000121272008a2809625c0020020ddf87cb382e9e8849df2c00f29280b1aa0df40412000836,0x3242142042380223400542b5956a0ebc8a3672250a5400c1bf2a97d10dd84ee118ea6ad2130a0533f88cc7e556283815333060c8e003bf0990927e06a2721b801f0cfc164506272d1d913e81e00324c1620a8c412a809e49d00836619b64117b161b62868242785d4b8c4c703d1e0578b9dfe002001f00c23a3745b007ec0a38a022e9053f81739461c5611927cda0002000302008302140000000608d0c60de03185387bfef03a6c1b80b055283002f2460a046d238c23320102837c00806c04497a9306924005123303c32293f41c8110d832ca164f592a11008893848883803d000100a0ff467e0208040000341e02a68d81c1f8678c830f20000f8afbab063425d1330099c9082f11fbfbffe1a84de521df4011fed3000205a008878d1fdc13a290092810bd1cd305c9e02180708104c044a81260d205b34c38027888040a0444670cca0120041006d2150defdc21020039b41b0aed70219555bd736cf9585c8ac610d003dff5a477d11803c27009818e8300803b0803e77a6283018010b87ef3b0520018e7b7123f0d1e14b5a6a5248494066e8db41f85d5a142065e11400e021da314007003c781ff6f3ffcbfce604f100d480827e05e000343f68168243c02dfddff8022d636e590e9b98ca402202070ef8037ff807f9dbc3360fb6fc6010e5e26428296878ef8068e33dffb3cfde07f9201474d0198e1fbd47c24800aaa108220174c92634011e5044a00495cdd0b00044510d4000088414613ad3ec370208b2679840eafbfb7df12004382001e0609018c097b0802020040811052c0917835ffc828f10e10bb250083002806025483070b20600000028160e060b182110126cc519800f039b46826130021f03ae0304db9b008561000056d39bd2000108a00210d0102250102004cc31a381080092669018e2c0414d1036a48153021a80e48f34408ef0cc008063a12001bbe29cbb6e04018015b37dfe7f7f9c13ae000104c260900086532de8ef436ef800603fc83217fac010241e7f9000ad855010111280824490fdc0000000c20000043400413c0024040c1400005b88ff5001,0x80460098c4124140002a0022a00000000000008c003c1020000000020000000240000000420224000132000014001220880800000280000682c00214000800000000100084940100020c140020080288080000004210010210040000000040461a004390510000000001004000002014000003846200725804010010000040058800080005000009a02006010300218011283ca0102120c951000012000010030078020000000110404805a08000200c0040020080208809180038000103822900014010408098008030000040010000a8214931002000058001004c4b472818c00000800000a000008058c2000a000008200408001800000002c00000000009c000000440640662c00000000002403008d800136a002884390000030000000204480404040c020004400202000604400000000008802000080200000244e000980a1000300086000240208a0010000e0040844000000280d8600002048202000051380008040000100000a0242480001810006000c021480000012000000000000400000000100021406201a048404200030889010208007a2a5ea92800000091d1e04400010000002e00008002400019202202a000001100000484000611d3824020000001010000186a0002001000025800000008004b0042000086000000fc010118100400585004000148000000021b0061ae08b26801040020000020000020004f0800008080200008800020020240809b9000200000000018ec428000008000000401000000400040008064006018444000200002004020100062200060000a0000060081000000000098000000000c1080090000b84c000006804601224200108804700c00000140000200000004073200400000005640028600940080302000003c200008a000301000000000045100044000020000801030000140024135000050000000040000001f4001100000120c0320a408000808000ec5000000100010104008c0006000001009e00c02000000500000821000c004000200004e40000000000000008300500607000000280000100024030000001002000,0x365001880000081e42050202004000010804c81015858000000000080002025404050000704014016100002100c2222a06001180940046644040304001240220120300a2281010200000400000c004800c0009101a20220c040390280023801400304120200900000a00840180000026000a040840090183000040b000509040018a002042076001121000081000004420402002100120a002001800120c01b40028000014004104443000a00034800012444c80860c80040ec00028820922800016c9800043801800004a800100088a726000084400c0400000248c10a2042000a02020200a08000040000208b010201004830009063300008283000041010024802080600000000000400000404021200000c6000088244e8406038702020080804004464c000850030401002045efa0c2010000f01800002086580950234138a04f331dac0c000000d80000002000050040b24c00280020020000000002040040881206000080b082400c00901b606011098200400b000810140000000201000000110003840000004081000006000200002286050407a2a5eac000201006e2c049c0100087000d000804043000101a00042f0203812800046800850004a0030200200000004d00206005e00b0020183090000000044000042006004903800115b380888081001050808a84004001c380020000a0656641a0408238089c005c80d90a03309240440061204042821422a08800506800408000000004281288090001842180140004800a9fc207820001a440001040005a066070000000819628008000010f005000000000027d7082409040810900002bb380002009040002e480001a0c0280c0240009000820000000600800003c00404882200004208004028000a0000044082000003100403a0142008002000020008021000100001010000820c00000000203000000060004084044910030018008820000000010200000c101800290212000121000010496000000000305020010200010002000800508080522b80f001220700400d10103802000430000034045c009240500a280,0x8d400c1a060c3a42218522108c0206b852562001c248200221a137d0f3020ce0082a2a9a000a05218a00c8c2c020391111b062aa0303be010893124808201b0106087c004403218b08313ea0820130d16412027024009e100041300103f4107e6025440a0602249a40142c000200da1810202040001f00c2381305a202e08c08128e60c01d014004000d240043cca002191621c1000a220c16012407420401fe03181787bfeb0580331a03010a830205240020000039001300000037c11030c0040a28304da800218002d03069366c40400c00ff810a401212080800002410825b80000c0a0ff497c7e295d040734de18068f8180b06214030710010f8a8381060401d092081901082811fbfbfbe1204c60045fa001e8510500000688878d9fdc03401001000a3c7c2020c50000144000000004a200000008480c80000040fc82a034100080240200100610150defdc11620010401b086829010102014b60b90018aac4104003dff5a477d00c12c26241000e8100583b0204e778728301800300041b802202c007bf10010200200c41006c004740000204008001a001065d4040000218200a007003c001ff6f3c3c3fce124f4405001007e05d403002f6816910b200005d828002d8044980ea01100800102070ee403fffa87f9dbdbc80fb6fc4fd000000400010244ee00201409ffaf000047f91ae8080019ae1fbd0002202000012000017c0000003848040403800001c900000403070000002004212b836c03000100030000e27ffa69f00004000001c400340000870000180004080000200003801f050000032600000282dc0280000000313ab20e000000400c40600a00210a3014c010010003802c94610000e8c38290045b1a00001e120856d39bd25d815502005000c218a2104df0c68e840072bc226e8181440d1e3196e08030c0070900e08f20009af200100002a2a001bbe2840000c001c015b37dfe7f7f9003cf01010802208104404c05e8e442001148003be80140f88000241e7f800c4d8d0000111218004490fdc0400380c00000043000013c0d6840001002025b807f0048,0x100100000041002100388024601801412421cb200420400080588803040901108001904440802200100824000800004400401c0058000000122c28000404003c80a0800009000244910400002002002a00400000408000003000000090000c0001100010805042208000421200030085c88040383180042400408805010422200000000000000000fec000e81001018102c0000018610c41418000208089e00040030018000000048800004001240002000081000400c220bb90004814000000388041063040800400002300040800832080000014000000044710015000044800000a10145001000008080ca0040008090002608000800042020c00030004009a804200180020453c7080000000248108dda2013880000188105a114400000020426000c230001001a8000020f0032010060184019906407b1500180482000000c4000080401210d02482200120020000407a024800405040404944a308000000051300000182000008000002c2400080010020000c008000806000400001007000410100000000000001102003022000200000400018000000000004080201c80c1c001d47e878c010000100180003000000000090100010026081c000084a409800800043e840002204800008403f92404860017c000108000000111000000000200001000824aa01af00400000000238080000040388001000020040020230000700040000480083069a40341005021017700080001a307708021cc004002000000000002f01000002000018004526005b01e34e208725800602f7a782420940792018f21040808431ad1021000064290b0040040106040007e11990c079d80009822403f80c3c4001000006c00030000c402444008480001189040004002000005c00a31c01004500030000104100000010640000000002000400000028029c13000033000001e80c1c0401ee40151820681e0e0c60040000000001e010000412f05f10031880000108ac6400200ec012c090000007c3c18063e182002f60c2e4800000200000000832250c207002009200000138000038008060000502,0x6102000401004041e400000004000062c0000401002040000000002504000024010410004104004001210000440020800001c2020100006840004172c4280160084000000000002208000204000130400800000120040208444001020002281028a1064010001000000128008800100000000005ea002000100101024001080082c010000909060001814010020021802c0d00a01411c00000220022891800040000060400000203002301a10001000c00600000a000000000203000080020000048200000002708310cc48000010009070f400080010408808002820c84013900020206400000800804000002800000002040300800988020020020410808105028022c48e440000002000400008400000100400004a0000208400200000000088080000072000008040a80008000000404025000218100000000442008029020100104022404000000c0081200000e0400098320428048d8604010000402000400000001840000000005b0910000b69c8000a05800214b000100040000000068c00001001808000010181400c00004402300c0446020000000000000000000300c0100001007f0000e000000004021200000480000180282002100005000090400000000018400208414000000000080570711a7c00001000000000100000200100406000c048100000002812000c480400000010001000200000058000101a3a07040003105008c41023a853c0023a0601015980200000002000401050908c0000b0006410008000000e1fd209220000008018181030c82200710000248890100000000040000009800008007c00040c0380040000002404002346000000000000010180088000400201000800020000023080800c0080402220000401812404005c0010000602ab28b400b6400012be018001c482007d0220010601102800200010004400004003400000020000000089800100080040000000000d0c000000800180008023002014010100254000000021000042100000000c0500008001020000803b4f001220700400804101842000010000050001c0000000000108,0x81010832000418006080408111a0484150400804080000411483082082914100a00090080080000262a402043208c000004200511a844100000180408014242808300014002404e004040000000000100250ae30401a2009480945a00080000000000000200012a28b9000603619dce0017f82420040080000204a4610086000a20100010202049000004180640041037c240000000000006010001c43420c018c004c000000000200600000602404281860050250400040000028000102000008010000004400023020010080c08c01000103400000a5002117000000000c402000080400a0001020000000805008080000000400080630818100110000060000000208001008a2000000000040400200002802080120218380002e03852e000000400020b00422020e000002c10028222886000021202884000a1821021000c008002c10408188908000120200000004107001080040015028083a40008400000000281b0600000480000000008914000000000a000000000000000000000070028206012c0c0080000000000000101000058000200404f01c400429100301c413020422000080006100000420080000a00800011010000002608190006100001c00020183e290200002003e4180c0001800800400000200000018e08000000000000000a0000000000f48010000008400400400004003600020004001202680c028fb0a0800846400008800840400c0010e420200401a707780138200000010010903e09bc01c000194000000100100001a01e304000707800402f7a0810400647a00e071b043068401af90c000000200d0000000080000330fd03194c001c80a0bea200204023c0069220016c2f1c02c390300010000371a80000000001c8850200000400c6048004540020117806940f40064182068007c07d020a08200011800200000100201f8001d0504100408000616c03041800000010000000000000402301e00105800000000ac02c8204e0412c084000007c3c00063ea00000f60c400000180000020000000004000000200904200003a0e0000008060000485,0x6000010010200058010004000084200280801000002800000a0020000002000100d4040013400040050019218890000800048202002840480140000802000080310200eaa04050000000c10100004700000020080825404201000040001000000000028000200445000200000004000006000804000000000004820080008000001002440000a0000000001008020000000002010200002002000440044000200004a040400002104a808804040020801810402800c10500000cc48000080500401800c01080480200010000400021000100000024280000060000800000002404508000c0800060074210104200041183802280140050070c00818004574120002400100060000000022000400000001022400881201040000e00001400240001000000240000040400130201000001cd8000308004c100002001021821018200320603049d240400c000c222010222021100008000000002010204004130078000000000d980002500000004001020003011058000002b410001038000003980200000000000000236e60018401848208848309018c08100410011428214000000002182061000000200000800000004080f6000038000001405040000000000002d7a061005008c010000000000000c208001038000000006200400e000000000c000000020800100308000220050000030002008140880004000b83c4088000480005000e920101840040000001000080084a00200400088040000000002000200000006240100000201a00020800024002000800000100040000010000100080040010400180102025002008000804000000400900000002008000301000010800012040001003b0008002000040000800000003001080544002860280010080002e0000018b10000000808207a0000000812010485028088020010010100000c40178004008e00806002880000004050001bc0360a040001808000000000004c00000200841308011200080000200000124002000018008000001008501400001d210340002000000002110002000040800d4c404000020b200c80d270,0x8883c42182c180800018480003b0000000001227801a3c4004402c0024b00c03040421a80598880100001800a70480c4090104044000f0004081801188404040410001f0909801424a001e1dfc0800192151868140018402f2880e440bc00088408900588d800034618109c0602002000035818000f01844882068481301470540543ac02c080b00208a06800cfc6480090c14e484c092086cdb801020120006e000000000f808000144a007d8c95003891a912100301c406110080265c01d036000001213340844cc0085125682340400080042910a2d00a0e75203030104062f55c301000000181522231d8002065405010060700053f14c506c0000004e003920c40340b308410c400000018138000000000040154600012190000000001e0116bf0d0810083001a011dc069892001139805e400087004b14618050201414011880000000132e1b10040c00003c098a8420040311002040a080080138487a300016e0200000000800a4300110c0060616c070700d40000008c24fe7fec4081004f8ced270000cc8080e04b02181891582030901003a000000014ffdc8ea300000000408000003800000000000000841009b006c6c00c2099a02001280200400d0000004010a109000114006341fd0c00000000000002000000001000000102e0a0c1a571610020000170040004030000000c5030000000000000033954145005000a48006018300a1001308296800004000a4ac90a58f0053e80000000140f4f64c18000000000000004021c018d81a000a04210848004199880048581260800400020c60a408704c006500000f1992240e004460f9d04810008000308604014400006000700020906c9ec11d000c5100800020c37a00a000000000202242a05da10f0c21800400920800400804840108010822191280004008584e2cc0e4430000093a610d300433805850000000230000200000000000000000620000fefa600c006c680000d20010109002019100050c28003de800000000131872008a2001625c0000020d9f844918229e8849df2c00f29280b1aa05f40012008b06,0xfffffeffffffffffe1ffffffbfeddfffffdffebfe9ffffffdfafffdffff7fffdaff9fabfbfe59debdeffefffff5ffdafffffff7fffffffbdf9bf7feffffefffc7fffffff1ffeeffe6ffffffffffffffffbfffffeefffffdfffbbffefdf9bf9fffffbbfbffffffee7bfffdf7dfffffffaffffdfffffffffdbfeffff9edcffff77ffff97fff1ffff9ffbefefbfeff31f7fffff9fffeff7fffefe7cffffffeffffff8efeffffffbfbfffff7cffff87ffffffffffffffbffffefebfdf7fffbfffffffffeffffeedf7ffffffffdb7ffa93fbd1fffffbff7ffffbfffbff7ffffffeffbf87fdffffffffe7c3ff7b2b3dffffe1fffffe3fc7fffffac0e8ff9ffffffffffffdf7fdff7bf4fffdf7fffffffbfffbfff73ffffffffeabf8bef7f97fffff7fefef9fefffbfffffdfffdffebffdffffffffdfffedfeffdbf5f7ffffbfffbffbff7feffffffffffefffdffeffffffffdefffff7ffcffbfffffffffff7cf7ec46fff7dfffefbffffffffffffbfb57d29f08fbfefe7ffffffffffffa9fd8fe7ffffffbff6ffcfffffff7efffffffffffffffd9ffffffff9fffffffffffeb0021ffff613efb7e60fff7fff83ffffffc3f7ffeffffefbfbfffdfffffffdffaffeefb77ffffffffffffef2ffff5f317fefff1fdcfffffffbfffffc3fffffe701ffffffffeefffffeff7fffbfffffdfffffffbfffdfbffffffffeffffffffffffccf5effffefffffff4efffff99fdffdfffafffebfdffc75b2ef2fffffff7fffbffffe35cfffffffce7bff7fffeebf7fffdfeb9dbffbfeffffdffffd7ffdd8ff7f9fe7bfffbffdffffb90ffbffffffffff0ffffffffffcf3ffffef9fffffffffffff7ffffffffffffffbf7fffdfffd29ef7ffffcc7ffac7fff9f3ffffe5e7f7ffffdffffaffffffffdc3dfaffffffffffff7ffffffdffef7fffbffffff8ffff7fffbffffffbfefffecc750ffffcf3ff5fffdffffffbffff3bffbfffffffffffffffcf9efeff2ffefeff7c9e7fffffebfffffbffffffffffffff7dffffffffeffce07a5fffffff7fffffffffef9f8449da73defe7fdffffefffffeffee07ffffffff7cf9,0x1e000000401000000020014010000000205000000008000250020140401a621420001000000002500000008000000002060000100001000380000000000100009000000000000000040000011000002000040010206406000004404000000118400020820000000500000000000000240100000123000088000028000e000060041010401000008000006000100800010183000000100000011010000004040000083000000000000000000004000000140208000400000000010000012080000000024800004042e00000400800004000400800000010000180200000000183c0084d4c200001e000001c0380000000003006000000000000008020080000002080000000400040008c0000000000007410806800000801010601000000000200020004002000000002000120100240a08000040004004008000000000000000020010000000001000008003004000000000008308003900082000104000000000000404a82c60f70400018000000000000560030180000004009003000000081000000000000000260000000060000000000000000200009ec104819f00080007c0000003c08001000010404000200000000005001104880000000000000050000a0ce801000e02300000004000003c0000018fe0000000011000001008000400000200000000000204000000001000000000000000a1000010000000b100000660200200050001402003800510d00000008000400001ca3000000031840080001140800020146240040100002000028002270080601840004002000000f0040000000000f000000000030c00001060000000000000800000000000000408000000001610800003380053800060c00001a180800000000050000000023c2050000000000008000000200108000400000070000800040000004010000018af000030c00a000200000040000c4004000000000000000306101009001010083618000000400000400000000000000820000000010000785a0000000800000000010607bb6258c2101802000010000010011f8000000000000,0x0],
[0xff577c3fce77387b61dbe6a7bb6e5afdfc52da64ce1f84c39e8baab7ff9343e585e1f00817f80403dfbc0f65bf98912e37f69e7bdaf9ed1df825fc7ffe5452fe3bbe84bee56f06ff6fa473e1a403d77582d8ae787e9c41fb7d494761bad401a577fbf6bfed727fffcb9e52fd3f9fdef0ffffea479a641f0383a5fe96943ce738faafebc53cf237f8fbcc75b86c3be37b7ff6d3eb6bf33f6ef612a47fefdfed3ff70cfc4020000337ffe6885e7ba736aedc76e56edafbceb3a19ce38001da3ffbcc9e1fc03dcc487ebb33fd53f97fbd891b91f700346cf582ff1f30adbcfcfe7e3e50a83e5980c47837f6f590c27a0c19ea22e6c51ed4ffffefc3a09f7f77c7b51f87db1bf4effcca84717eb5599241ae1e72f84ebf276cb9800fdf94d5e02094c10ce940caf7e83dcffd978e23d9676dffecc62481a7fd385fb52b9a7fafdfabfbff277fdffffefcd11b6cfe0eae1d026ed573dfcba0feffdf8f5f73d754ec3785c1bf681b1889034a444c180d40093089bd41278f8782bfc0e021238000013bf7afd207056d8fb30237f7f1fb4fde7e748a7dfcf6faffddfffff7feffffd715e020c411e20f1118238260024000800ab73fcffdfbf7f4016b3667fd800d61177bf8aff80fdbfe79ef6e01623fe9cb0858c01401f81644401426080000d0160c2fe1f5f384a829f4bc07ffc8fff6969ecfdfa81f7bfcfefd00b61a81fffb60aeb2ffefff0400e9fe7cdd74ffc8f78797eabdbfcfe4c2625a70ffa416800050921c0b09f3e4e40002800060cfbfd87fa31837bea5fbdc11d7d7e24443f7b1a20b9f787fc0fdf3d05bb78fb3ff9af0f800e67ddbd104409e71aff7eff9ffffe779da3ebbefbf9f8f0ffcdb6fbf003ee2ffc82efa0310093085ff410082816009dfac5fa25ef2d89e7afa31edf6cbdf77fb7bfef74877dda6ef7ff89ff727f1933ffbb82e0316f69612cff8c07f27a601fc78d8ffff010591091044d93120bdc4100a8d8ff2fe93dcde5f6f564fff6ff9fe6e5cfaf3d70f5817d3f6107fecc488df75f5101da31b010137a07004d2d14093b600d2830d6d7f4e45c38ba26db077df,0xa000402080458080201900000025020109048a21003130400440000000801800040425a0059a8000410012000504800801000025000040004000800009a00000001341129018000002041e1b1c0002002440068140000480a20806000ac40088000000008480003461a100c0602002000015884480c018240000094803000705501438c00808030022804190001c008001001480004080000001800000000000c0020040100048000004208058c950028902902104314c006000002a01000000204009c213218004cc008002000234040208934003082d0080464203010180802f57c100000a00080002231d80b0040414010020210000000c516000080048803820040300032410080040000100102101030040000206404020000202000236f114200400000000004061d80098920010389040480080000004218000001404008080200000032e2080018000003c00228020044b01002000a000080110487a104090e0250000a0308220309c1080060016c070304d40200800140fe7fec4081004f8c28270040cc8080e00b02101090102010801000000000000000008e2111d120400b0c060000494090000360100c00000000000000409980240828000000750002004010210808081400634100504403a02c0a01c0800042400004983800e0a08601714030010001700000040300000000003000006418040000495004900000000000600830001001000206801000010082c90a58f0053a914852c0180f4f60c000034010404000040218010c608014a00236828001c0a1000481cd060800020020c00a408704c006508017f1882200a9b096008100010000000008600c1441000403040002490409ac11d00005100300044416000a060000000242040801980000061800404120130200800840100010822001000020000580e00c004400110c908610d300433805859300001230000006022000882000000420800e0104005006800002090001000800000900004040880200800000000100072008a0849625c00420008120040000002080807240000000031a200200410008820,0x1000008000000000040040000000084200000600004002014000060080020180002000000380000808000202001400800000002002000920000002000000001200000000000001100000040000005020000000002000000300001000852000000000000000000000c000000000800000000211b00c01810006000800000000000020101c0000001000000c40000000800000008000000000000000000c008200020818b1800000840800400000020000001000000000e00007a400000002000a0160000020000000000008040408000000c001000000000000000000000408000002000000700000040000002c00100082a00000000100002000000180260000000001000114304000000001a00c0000410005891403fa000002000016000000299000000002000281000000000000001010000000000401040000000000000100000000100000010004000028190000000000000000040008400a20080002a0000004016fc00091141002002041002a008000020000e04020070000000004020000000000851000000000000000000000000000022000000010000000000c0014804000a03800002a4818100e40000000000000280800000002360060000000004c0000080001172000000000780012a40012800002111000001000010000000000000400802000000000008000000000000000002000800140000005004000000e0d310000000000022004000140200001210090000000000632a836000000000080003c0006002000004000801c000000400820000002104000040200001801f0000200040000000000604000000000400240000000000060000100021000000000000000200000001000000000000ccc7300000000087145618d200000000000000000001ca000804000000000000060000000080000000000000000003c084000008000000000080000803860000003a000c24471022404a0011ae00000000000000000000a9800000000000210008007082002008cb80033905000002020000000400000000000022000000000100000000000800004182410000,0x883800182800000181808401184000020811001a04a08205400080004300002130031e8022140000000080043005080010184000000800200018001886001c44000011010a8008048800804b0080018011182011818040210800c4421300088040900120900000020000200000107000004080ce82024400800080a020041051000304004800004000a060300148480012c001404801109ed5b001020120000d202004000e408000100000408c84003891a000500304c506110011624c004034000200220b40d408c020412000002606c0800038002100060a95000020100010001c324000180c0090a0e3800012210011020c01000000034110547400042001820c603000324008040008405801a008d0021000010400000204108000001380200060108108010002001dc261080001301d07e180247200a84018050204400004800000000022208810185004050012a8c00000001000000200020000300101000070464020020080084c2030c40000200100070004000804cc80018000400000900281000002000000004000080827480020100001800000001000008ea001122861c0020654400215038424000488010020008087e40098002041290e804040001100400040000081c8010000186055233121020180800500600010000101000041b40020042000030000860000020040084000100000004000000860101001000e0800001002283001108384000004000102d04a58f0008418890000c630000001300002288180010400000442008401000000408202190880806000000820400020800a408704c006501028f19022428100461865008100000000886040144004060003000009040fc010000378104400802825a008418e428870000032044210d270081002000000000800480010891880259000001600880006c0000040048080960ed30043d80085912000125000020ea22080000008090020c0195723008016c2300000000000090020111004104200005e808012000100212208a2041a200300f2e485d8ffb2d0cbc6441d82828f2928080103c540000000800,0x40a00040200041809e0001400004000001080482300011304000400000208002490405000005d890044110100004068008080000044000520440000010020000000003000280100000020016590c0000002440048044008000a60812000aca00004090400884800034419100c0602000000011808000d018048000006011008600001c0880220803003280008002080000080014a000408000000080000000000800002000100040000034208050011000000090202400000e020288280100002020000f801300000040008800800234041000004801086d0080460203010001002f540010000a00180020210580b0040414010020010000000844680000000c00e0002008100048000c00400000006021000000400000062c400084f5420002060000a00c00000800048080000088120000380000400080000000240000001004008080200000010c1308040820002c48800020344f000020408000080000486a004210e0000000803082203040008b664416c070004d00100810158fe7fec0081044f0d64270140cc8080e00b021010901020108050022000000000000000010200020000000028002400880003000000000810020040000001800008000008003400020000402108000014006340610c02040002044056200042101004903800e0a08001794100010000700400040300008000103000007418040000011004c0000000404060083000000000000280000002003009800000053880000000100f4f60c080000000004000000224010c0000002002148000800080000481b12600000000000000040000000000001700090000601490018004000000000000000c00000000000c00004000002c01d000050000004800d00002085080000202040801980020800040440120030000800040000000020001200040000580e00c000400200c20001000003020050000840140000000004000048820000006000206a88400400000021a09100100000040080000400080020000400000000006000000c08405c00000001820000100003080827040000000031a200200412018010,0x41008040600210010848013b2029100010000000400201444000004ec20000a000008040c08020080001010005430000000001220010202000021944002091ca8004141004211080080402002250000010023210000003081024400000000400040002018400020090000000000000001400400c23801218000000108004020020d8800080004000000200060000000004088000200008000000000c011201000242018000008408100020000000000010000000000000400804000190000480001000000000000012000404000000000801000000000000000001000008000008300a40700140540000002c040c80800016c00040c00020000081800e0010800040440104300008000201300c6000490005c8000138101120005c60400f517193000070020010400000000000000000a0000000080c15040000400001800100000000080000010003051a00180000000001010000030008010c2009000aa80400083c1011d822c02002c020010008000000180002f73820030000000004020080080002201000000000000000000000000000000000018000000200020c0804800bcd5000b859c03460007192041001800446280860000002800000000009006000000010011320200000018413a850ce0c11b2000ee2380006a92e800200000000040000148000000010402000031e940000002f08a69a929040840000140001a200000000020000600010005c0000f0000010000000020332a8360000000400003b4117102e1e0000580081bd200080400814000400124000044200000801f00000f00000000000006700000000010a012006180000006800030002000000000000000030000000100000008000084433040200001600280400402000000000000e300018a80094040000000000246000000008000102000400000e40300b120808a1000000000a00000b3e282000000010193900d04092180128c00000000000048004042e864100000000038800800089800200e119c00058500000000000000c080040000000022008000000154000000000801800980000000,0x8828001008200000400084011a0000004011800c02a0821500108000c3810120a00d6480221002000e00a4022485080006184010412800208010001820901c4404840080080009048000042a008885801118100009c00021080084521104a000409001209000000000c020000010d0000003021122024404a016003c01840000000000205000404010a060084008400002c001404801109ed5a00102012000011019f9f64e48000110301000000010100180004000100400118040424c00403410000002095814000022404000002600e00f383820210006089104002008041000200027f1180c009080c2005412210011010c10200001030080080802000000004c0000000003882810a264ca401008c022000800300001000290018190908020006010810421002087004260000000300403e100247200a800000502040000048000000010000c001001050208011080c000010000000000008200113000004008704003494000100844203f440000028100048300000004cc04018000000000900281000488000000004000080827480020100000000000800000020080c0228220140028058780230003c4874080030020408097e10c00000157018e804000000802001840000081c801000e02000018404019ba281c893dafe07a070501000041b40020340e000200008612100204700840001000800013200000a01000010000148000100228a000108180000004010001104000000084008452c0c63000000131843ec06f91c00000000442000415000002600201d9088080600440004000000042f000000000000000280010004206a90018640080000000008000500001040207030012000006400000037800508a8c2821a001a001100810000132044210d270001000400000000800400000830800059000001400880006c0000001000210100e000000c000000840000040000c41040402029064e040023431562300801042300000000000010020101820100200005e000000400033a00200000248000c4b074c04d8fbb2d0cbc6441d80828f2928080103c5418000e0020,0x1e000000000000000020000010024000000000000040000048000100000042440000000000c0020000000000000000020400001000000002000000000000200000008400000000000000000010000000000400100000260000000040000000000000008000000000000020000000000000000001200000800000000000000020001000411300000000000000000000000002000000000000060200000000000000003000100000000000000000000000100200011000000010008020400000000000000800020000806000000800004000000000000000038000200004000000000000000000000000000002000000c00000040000000000004000200800000100000000800008400000010100000400402080400a000000000000000000008000000004000000000000000100000000000000040000000000000000000000700024020001004040000000003004000000000000000800000000000000000000000000418000000b604000080000000010001008000000000000000010000000200000000000000000000000000600000000000202060000030c11801800200404000140384200004000000000000000000000004000000080000001100000000000c4800000000002000000000000014200400100000000000000000000800800000000000000000000000000000000010004001000001000000000000710000000000020004000100200200d400000000000004410000080000000000008000800001000020002000000000002000008002230000000800002002000004000000000000009040000000000000000000000000000000000000000000000008000000000000800000000003000040c00000418682806000000000000000000000000000000000000000000800000000000022000000000000004014800100000000300000000620000000000008a000000000080900000000000000000000021800000000000040000000000008002000c01200000000080000282000020080a000000000000010000200000000000000000004000400100,0x100000010000020400060000000a000000022041060580000100012000080602100020c000100020238240004008480000006000201600000095d20000000b0000004014e000000b3000002000000085600200000000862080000000208000880000000000001900000000000000000000004000000000000102000001401800000cc00002004044000010000059e00000004000000000000000000000100001e000019f1acf0080001003002b800001e0020000000000100000097640000000100100101000000004000060005d80000080006c00000000000000000000000c3e000000087f100000004000000d4000000804110002073be3400000b8a020000000940000c8b4022002813f3be800010000000000002880001000280098d8180000000000000342800240000000000000000000000000008000000000000000000000000002480000040600400018002000000000800000000000080028e8000000010000006068500241020890e0040000080000001000000400020000000000000000000000c19000000000004000000000000000004000000004fdf9c0000a00001001400c881079080401bd0900100020040400010010c0000012010e00000000004020020800000540000000e0200208800c0e00c294118858fe0c2000400100006000000000a000000000112100004200000000001810000006f300000000000001080000004408000000000000400000e08000000000000000005090000000000018480c73831d280000010004000080000000200000004000000104001500000002000000000000000008000000000040a20000000000000000000000000000000040000000002b000000000000010310000000001a0201561802000c000000000000040000000080200000000200200000000000040000000000000000c00600260000000000000000400000000000c41048f4a33038064f0060500000800000008040000000a000000000004300000070000000004e000c4000000000800000c430d09020700400800001800000010000010001c00010000e028e,0xaf577c3ade75387961c0e6b73be0484dfe405a24c81804c39e8baad3ff93410184e0da0817e00003d03c3f65bf00a12f23c69e7bdaa9ed0df9282c6fee5404bc39b6a0020d2e47f40da47bc12003f77882d8ae786ea3605b7d4947e09810013577bb26bfa57246e78b9e42743f9fdef0ffff8a7612010f018274de16942ce630faa303c530503790fbc865b86c00031b7ff693eb0b733f6cf610247fefcfed3e000dec4000000337ffe6885e402536ae1c74e56edadbcea3a19ce400819a3fe2cc9e37c02ccc4a72bb33fd12cd203d891b01f700346cf582ff1f10adfcfcee700050883cc080607827e29090c2720c19abe2e2cc1e88f8000083a8920017c7b11f064319f02308808c713e00401264841872f8cebfa34039800e5e02002526e0c108e840f2f7ec354ff8130a23d9676dffecc62e81a7fd385f346b9a7fabdfabe3ff277fdffdb60cd1c060fa228f8702065573dfcb20eeffdfbf5f77c714042785453c281b9a080207c430180500013089b941278f8e02bfc113a1200000013bf7af9207012d8f004237f7f1fb4f9e7e748a7dfcf6f8ff85ffffe7f800001715c4024c01e20300102000008006008082873ecf60fb939001293667fd880c61177bf82ffa0fdbf870ef6e00203fe9cb0008388000010000000000200000b004042fc0f5f384a829e4bd0fffc8ffb78a9ccfdf90f63afcfefde024720ec00860aeb2feafff1a30e9fe7c9954ffccf78697ea3dbfc00002625a70ffa416004000021c0b09b3e4e7801000008207bfd83ea10025be25fbdc1097d7824403f7b1a0099f687bc0fdf1905bb78fb3ff9af08000e66ddbc104009e002fb7eff97fffc779da3ebbefbf9f8f0ffcdb6f940036e2ffc02efa0020093085ff4000000120d9ddb05fa25ef0d01c7afa116df60f9f77fb7bfcf50877dda6ed7ff88fd727b1933f1bb83c2014401402cff8c07f07a6850c0858ffff1b0094020440c130001d800000050ff3fe93149e1f2c170bef6ff9fe6e843af3d7074017d3f08063e080085f75d1341da30b000122000000c25140123600d2d60d6d7e4e44020ba26db07441,0xbf777d3bde7d3a7f61c3e7b7bfea6afdff5e7eadce5fe5c39fabbff3ffd34ff184ecfe9e17e00523dbffefe7ffe8f92f3bf6fe7bdbbfff4df9fffe6fee740fbc3fbeef16ef2e57ff2da57be1a203f7fde2deae786ea3fe5b7d4977e1999011ff77bb26bfa7727ee78b9e4e743f9fdef8ffffea7633170fc39a75dff694ece630faafc3c531517790fbcf65b86fdde31b7ff693eb0b733f6cf610247fefcfedfff60deddfbffb03f7fff68b5fffa736affc76e56edadfceb3a19ce577f99a3fe2dc9ebff9bccc4bf3bb33fd12ed7fbd891b8ff7bfb56ef592ff1f10adfcfceefefe508a3ccefffe7c27e29090c27bfc19abfae2dc1f8ffffbf3c3a892b8b7dfb17f265b19f0ebbc939e71bfffffbe7c84ff72fefeffbffdf9806e5e0300bfe7fec008e840f6f7efb5cff81f5a23d9676dffecc66e81a7fd385f34eb9a7fabdfabe3ffe77ffffffe7cd1c466fa73dfffe2365573dfcbf8eeffdfbf5f77c73dfc27854dfde81b9a7cffdff7ff1b0520113089b9f1278f8fe2bfdf7fa13e4000013bf7afb207012d8fef7237f7f1fb4fde7e748a7dfcf6f8ffc5fffffffffffdd715c6026d13e2032f1878010bfc57c3f1fee73ede60fb93907f293667fdafec67977bfb2ffbffdbfb78ef6e4d203fe9cb00083a8d84690f9be415f9ffe200bfff77afc0f5f384a829efbdffffc8ffbffedecfdf97ff3afcfefdfefffbffc6fb60aeb2feafff1b70e9fe7c9954ffccf78697eafdbfc0ec82625a70ffa416697fffe21c0b09b3e4e78bf47ffeebf7bfdc3ea101e5bfe5fbdcf797d79e4407f7b1a0699f7bfbdffdf7f05bb78fb3ff9af08ff0e66ddbc12fbb9e002fb7effd7fffc779fbfebbffff9fbf0fffff6fbe0036e2ffc02efa0338493085ff400211d7b9fbddb85fa25ef0d01c7afa156df6ff9f77fb7bfcf76e77dda6ed7ff89ff727b1933f1bb8fcaff5761402cff8c07f07a6c7bfead8ffff1b129cf7bfffff7f6f9dc39e00054ff2fe93149e7f2cfffbef6ff9fe6effbaf3d77f4017f3feffe3eff8085f75dbbe1da3cfb0fde2000000c25140763600d3fe0d6d7e4e44020bffedfef7cf,0x408882c42182c5809e3c18484015950200a1815231a01a3c6054400c002cb00e7b130161e81ffadc24001018001706d0c4090184244000b206000190118bf043c04110e910d1a800d25a841e5dfc08021d215187915c01a482b6881e666fee008844d940588d81187461b18bc060210700001589cce8f03c658a20096b1319cf05503c3aceae886f04309a4790221ce480096c14f48cc09309efdb801030120009f212204004fc08000974a00058c95003891a912520314c5e631a880665c01d236140064333b40c44cc02ed12804276e47008404a910a6d00e0ef520303110101af75c331000183d81d6f6f3d8403e654051d23e07000040c3c576d4748204e80d9a4e60f14436c618e40000041837b008d0101004002067f91a1fcff4018013ff717bf0908104a3007e0a5dc269892001339917e5802c7a0cb1465805420541c001880000001832e3b99058c20001dc9aa8c20340711002040a08838c203d87ab20217e4658300200800e4fadfeecf76460ed870701d4020805ec1bffffec408504df8fed270108dc8080e04b021818b7582030907003a00000000000228ea39fd92ec1dfcd0e787fef403a83c0e0118c1219f046c6f80d6c99802501398688404d004002404871091b2dfc01634fff7c5727b96f0641bea06001dff400088503f0a0c7b57d610420000370040012130206800c50301020100040039049f514d015000e48f16018366ab00330879681502403f137d9da58f005be99680001de3f4f64c1b18740b800114084023c15efe1a401a042308682861bbf8084e5f966084042002080fa448704c00650f700f1992243ed04461ffd04810028000388604014400006040f000009041ffc91d003fd105fcc7b6cf7a00bffdee2846042247a05da10f2fe38505ea920900608804840308918822591280076008d84e6cc0e44703500a89ebfd30073f80f859384015270000e4ed63084000008090623c61fffab00d016ceb6180d30004109006019100450c2880bfe80c01001c1007f7a08a2441e25c304f021dffffff3daebf89c9ff2c01f29281b1bbfdf40012010830,0x0],
[0x104001c1088002808001111800000c08020804940635823020000008084892b002000b042802001003053484040900080831018420108000052151000488240008000b4106000d032848328e90100901002c0000012270008000b01c0083020000000100000858000044c4000000001800004402060a00600c280480290108050410003042040002000240008219b4000340200004600740000408001000e045f050027fdb5060ca00030300a68bc150c7c00200311c21040042150982210000004080001231240100cc0008285d02040020084008010058010048000200000c2500028188300a0cc00900242086a12220611002a0a1b631e364100218102803181031852250b41004ff3ef71b91fc81089d0050110030c40040202800240801300a000080000003c01240005c028092000001a2400800a000000020000800040000a0a0000008002600e501818edd400108000003af01000070000800042b0010117444642a1c96826506410233044000036a0800266000001084a20000000400002900701110ed000000000400c0844244800000c0004408001a03dd01e02000006482204300f820000000c208a00280000e000000000110a8906228128808800241a00454000c1000010c80021102a01400000202004c1480580841020506101000046350020a428000300000b200002004b0000001004027b2c2004402119100050001031008000200403010408012024000a3b508a5810010000010040c810002000605000402000840402e00400409e51000002030200020b000060000420001001e0a0f244030400000000eb128022500308600805008100000000882040144004060087401000008000118000201000110420c504082000500800020180004200d07008000040002d020080000011231800250000005000800006000100014020021606120001380105003baa0850000e402c0c158ceda3604c0c09c00402004006c200060104040001004000068800420002668001605801c40100088191902000b0002081408780d00201000002a00f213800010340404043600a0,0xe735a832c46d384c71d8c2a7b76ea041f5543a4808882c491793afc2f3976142c1d8d08854e00407dcf0cb23fb10cb4221c47e6adb0461847000286feb5419bf71e240bea12602f40405086124a3d6f0c2d2aeb87c8886296c4906a0a010284977260c34a51126e78b9a1a603e99dde4efff8844b1642d8753028b1694c8f680faafc3c51173f7d09b4935b02dc203137cb242290b01b801420322024fb110ba00086980240006240b748842512436af0034f96ece83ceb3af9cc2f66d800aa06c8802ceaccc49feb333fd30c1a03c898143f7243448f5823e1f002930e0cc701050a838544f545027424890c2715c18020006d50046490600838091848797b00106865a90ab08c010008108e40c00020062be868e00c839ac2e5f9661db3308c800e8c641f754d017c83bca23d8606dffccc20d8197fd5844200b9a7fa381abc3bf0757fffff60cd10100f81250008206517fd7c8006805df8f5e33e011d427854083a81b102000088800188840091009b801260d801295df0301008000013bf7acc20701408d002237f7e1fa481c32348a215cf630aba3e7fba5fc20181715c0000001c40022015801015010425030101000ee00139100001667818009610024582e59130bfff0ee2240203bc9ca05184931c100204880802080c28815b010ef0135f0102808e13c203fc8fd07452dcfdc0246801c729d28800820ffbb60a222fc82034c4049f77cfcd0bfc14004124801a7e04002625a70ff8416c20e83225c0909b3f8a003f28ce8a09f3fd07f0720441a25fb1c0647d5ba040bf7a0a26a906a7ac2c1f5905bb78fb3ff9af01140c77d1ac107599e002fb36fed3fdfc779fbbebbffbf1fb200be5f6f940036e2fbc02cd84a8401b086a3408110000001dda650a05c40700c7fc2416df0229f77fa6a86a00867dd282d7ff80fc127b0822d03b80a2857401402cff8c87d078608045c58eff601100100202101400011204115269ffaff93931800000403ac62e8206e163ad0d4000117d3e00063e08008df75c00005a3c430509200f78722984001c200d00200803f4e01c809b06b88765f,0x1200010280100002080000000000000001000002400000044020000004000020002080000000200200000082001000000000000010000000829000000000000000004000400010000000000420000000000300110004000000020900810208002000000000000020008000000002000020000000800000000008000200000100000800000020000088000000000480010400000000000000010000000000068480000020800100000011080008000009000000001048002008000000000000000020000000000000000012028000600000004080020400000140000200020800154002002180000000011c00000005880000011800c80000000000000040000800000100032b800000000000003c20000000403704000000000000000006000000001008000000040401802418000010000024000007800804018050204000000800000000b2001a000020010210780280000000000000002004080000402000080000840000010020865000100002000000005000400000484909c000000000100000000202800000080000000001000000000200181004400002e408000031030401000000003000000410080048800000000800006800000010040020000510000080000200800040000000c00020cc240509212201482110102000210000000008001010015800000000000000005000000000008200401900008d000000000012280000810003000400206000000000040004000200000108000050000000000000c008000112000000000000000000000040080001804008000000008404002000400008400c006500800c10000020400040020000000000000004000000000000000000200060f800000000800000000800000018008080000000012000000000000000100000000080008000004008000000000000008800000000000000a89800041005200000000001002000001a000c028400040101020f020010000000000000000111200000000010000000000800800008880000020200022602000000800801e9000000000800004800d4000000000000004010400900,0x8d7640ca65043290161e6528c0052450a404823e0005586d908081505f3051d8408908c07ed99a9802a0051c104c5ae46ce22195cd4203d88803601120609fc31b7810201af024463b60010e949c76785404044ea4051da1de349c0104c506460d9c28b40e68638f403011dc5e72280171013840000521880845c94d054273a00c33442bdc83c01fae220b848000969400c91d7e29a60aeb41084fda00e0d06092875001c021910f5bc44ac007436af5434e5990089cea3018ce00401da35fbccbe97c12dc602012c103d93692061711e1d610001344833c08006ae8d1d327000af4824c832726b18b4b5c0810082cdc98ee9901e09a800008ae0e2989745b806075200f023088000000094488049001060f8088015403b902f5e0194010000c705ff795af7e93c2829830821d9276dffacfe2a01e7fd185bd4315a7d87dfb3dcf9140bf9fdb60dd90008f030500a8e02c5737fcd80defb6201dfc6578004984b8080788198200109802421258002a0940004c1f2008d2a000022343627fec078df04f886ae61a10de818b703b7234908835ef1080954441804420000001705f000002180000202280000004600b030076fd111fbf7f40003166f9d8c0861175bb880044883f871015d58234424e40008280180c10000800031a0420005a00180eeca0b8487250a011fcf0f2afb6410300392047be39c6128824088c00810ce6cffe8fd0a20ee38020924bb4ee7831fa03c1f800002f15a70ff67ae791004431cf7f44e6064898573564a63bfcd80b9dbb61a2be7f5388757c24c06f7f9d811bd68f81125f19043b78fb3ed98706000c6e1d81704b00e79a844effbdffff379d81ebbefac92050b7cc06f9403c6e50c4852fa075bd171a51f60060181010082488f1b82f288ff623c04920c8941703b1578c5287421a6f782808016504f11d2ec5b280284409f12cff8c07ee72602d568daffe91b170443b4a5485725bc00146a8d0ff2fe935c9e5fec436fff6ff9feae1ebefbdb0fd817f3dc9de3e085ed5f75c0005dfccb000186020000d273420a3e07d5400d6c783fee03a2b264060441,0xb708193348a53800608401a57171040ad0801688080aa04106c7a002fa0040a030004061900020025115032c3ee10000a0301c6283009100732108eee8500000800000010600c4838c000009020230101a959f3a0491000162181620cc90010197222434b51040c70b9c06603a18dc79e8ef884200080d410a2080620c084041fa2003950010039c05080707203df29225320a28190413104be871024f00026036400a5f837402e70a428b53840b004000890066ca041044e03101018204ca04030100200208d9f0d123c24492061c8a01029693364ab5803f7f805130e0cc8cc250821802000014274200180a600c1012400244411004411405000000008a43110021190444420020013a030341100000030054500033c003d00000002000063000000000000000c7c014360200408000530000da08020024220a818220000803048354000009400000e408800b140004000080002021049d9e003180040827844174821a240c02826400180020e11009b941260d8402d5e00001084000013b8720a20109018e4e0217e740f848dc26f438210ef7f0ab98426194bbdd00403809408010200000200048000000240000400020000400080000480000200200400040049002640000ee2222103bc90b200000cc241a0ba16c01480100262000202f0035f0002808e13cc030c0d504820ccfdc0002041c629e822580100040602012001002110001c67c90580480081c004801a01f184002258c00884000057880200009b1849800000000040400100000000001c418080000800410010000248c00100540180260380810001202800032000000800800d1040033000020000002000000001305c200001b004a1c3802f3b42c053000000248608000800000015da050e05d00400080c2016df0528607c4ea852a4103de01087d7a4fc127b08e2d03a00000103e000000002401009011200000001600200800000094200003c0888000000100000000200004000000020141600100040000080022201c0f780020801818800200c008000000000004940001902017000006c00000590408b05000,0x40000a00d48e18100002000800251c200411350030000047c00000824001320a00000044100800ec80000008000900400000000002000040000400240008004a001010013000013ac614140080402a0000002aa600000420020122800a00000040000000000040d8000000000000004000b72680821400010800818004001008080023c0020011c00087c200009ac0000000610c40000000000081e099c00480a04000000000003000628041108040000030120010004006fa400000000000000010110000004c000000590204000000244001000c000040000200010020001401144d0c0000000223449370002420000020861220a350101104001000081000260210947b947c8568341c24fe281006820f22800400008000201c01080008008080000001001428004000881200000184000000a00000002400080000000220a002000000241b00010184c14078000000320b0000006000000810004020100b0160021094000902021040180f62422210000260001f13900009d80000000050064040100020000008000000100100000000040023a59a2940001900c2003167064403205950010050900240028090000000000001682110600004900020074b210518000a10800100001210079055304000204800148058800112151600000000001090100220000000001000000004f00000000040003a6300000100800007004440000081000040001000a00200004000a8000003001011800a8320020802000901006000a8000000207e000041a40000004600080000000000026242800282c000008400000c0060008e81201e2348304f2000078000040000048423a00000400838c48324900100011800010000400008000080000114008000201000000000000018001000020008080000001000080000000000000008000000100016002000400810040200180000029001000020008080484a020000400f0200000004000000610011100000800000100000000000200000000000000000000026022000043050018000000000011000200280000100000000004003482000,0x882440c3210452300022440088051b60823c022e1401086c82810150420080d0c052412030d9ac804c80050000434a5560a801104eb0e79885e04001029c240061db4a458d9300843a2c5300948000825004044824409d211a24941124c449400d9d28b4ae680187401211dc1662200100033b948915218a0d570014036013a014c3c22ec08080960a4004850000868000c91d6e09a40aeb41084fda04e0d000123140000891910f48844ac005008002a0204910160000010002000105a355b90367d104102200008800083040041701e80000880340821c0803686cd1d330218af41462180802318a4b742110802c5c816e9281c00018c00086f6c6368400ce6e94800418000044b00400000220300d700412920c80402400100400a00c4f006f517392e00aa2c282000001801070000203c50006000001bd5f04000045e143c405008000240b10ae412064c20203d80a60028045096fa200081c0176a80985aae00108041c3687412d920250c02a0940494c1f2290d2a00ec22003627fec4085304f886ae60105dc8081601b7234908015ea1080954000000000422e408c2368e98581abcdd048786feaf298107cd276fc001fbe466fe8701881e43e006975ba00002a0000601015c8483442424184782021a20d416116a06062500c84ac800eeca0b848765048007c00702f008d23003a9097be38c60155805040002904c4c0368fca094a600020124000aa7830da5fc180004089100000063a804e1788100f6f44c0042340000000100800180b8d83200ca04e3998002444b00005959112d11002c0000008000600000010f114c1880c01e8000207990448010c0203000004000000080050b4000900083c0050408522280202441211c25786a7e7efe02408f1b82b288f3003daa920d2d40000115784586102086d28000b036504f11d2ec44c1d508008b1120001082e869e4000322100900c8323c03102088da2c10206a99400000004c869feeaa9c538d11de8081442b0bf7d8000c0142000005e7000a00e5785c304fa46c120040d06302ee3c0704280d6c4031ee03a2099001811e,0x2802800100800000200800401722000080000106800300004000000000100022c00001201221200200000a007a001080000000000040000280010000821000000000400000800080100000402008061801310101000004021000004421182088000100100939000020000200000103000004000040200000000260020000400400c0000084000004000a060024408400000c000404001009e8500000000200088000002002c000000000001100000011001800000001084e0100002824c0042300000f8000960e4000020400800002601c0000038002000060811000000000c60000000000018000000000000000001000000042604010541000000000000000000080040c610000000000800000000000000000000b003f802197d5c222000000000000080580000180f184261000000300003e000006200a04000050204000000800040001420000080002000000010880000000000000002000008171000000000200000001000000840000000000000000001080000000001640180000000000002800000000000000000000008234000201000000000000000000a00800400020000000020000010000400000080010000008080000000000040000600000304c5800018000013a148000000000000001c000000000110000000000001000000402400200000000000008000000000000040000020000000021850e01000010000000000000000300110838400000001ff81404800c000840330000006100000012000a13fd16e0b04000000003880000000000080038100c080000000002801102042f00000040000400600201000000032001064000100000000000000004100000002000800002640000003581040ccf90820a00008600010100000100400105200000004000000000800400000800000009000000400080000c0000032028430600240000050000000840040000000025010000000100200000008020000000000000000000000000020101000100000004002000301c033810200000008001000001000000280004b400019001000000008000005002000008a0,0x40000000100004021e000008008801b0002381101040000020201028000008000807251208004240000000000000320110018184002b0e42045e80100021c20006083418a84038080048c5000200000820000000000408000004801d02000690000010400a000000000020800000000000000039489100202059200120200080000000000000002000140041100004000000200010000000000408001040000000130000008920080001200008008000280202000060200010021000100100001040681040200000020000080400800000a0089b8802004000003800400200800100008221808000c009000c200801220011102a8000000200200f0c63680004e0e00820000000044b80400000228200c78c012120c80000400080400a00c4f100f2000024000200000000040000000000000050000002010001c00400000000200040000000000000e413064c202021803000002054000000000000006a0200002e00050441c3687412d940420f0448604490180049000020ec4cc1800000000000090010100010500000000400008000408000000600000000000000000000078e18481abcdd048786feaf298107cd20000ee8000002fe8400000043f0168880008002a000000400008488001000184782021a38d496116a06062500c84ac80010000009004004c0000030000008c20020290900000100155805041e30001001000000a0971000000200002000400015c24020034108000000000004e0000c8000000001023400000001000002004000004010000281502801a3b0000604800001002c0008000040000000000f00000000042088000080000800000000080004414000006000900000002000080000020000b020260c100005786a7e7efe00002004200817000001aa000104100000000000968000500000033028000060000004c1d5008120c0000200000009f4080304000000c8323c03102088da00102000406000006c20008002a890001004000081400420f002e00c014200100200000001e40200300fa6604d08100d0009e400680828f21280001034040980018200,0x8000000000000004000000008000000000400000080800100000000c20025000004040100004200000000000004000000000200000800000000001000003404000000000000010000000008000000000008010000020800000002000200000040800000001000000000200000004000000000000000441020000030010000000000000000044000010000000000000004000000080010003020000301000000000000004040000001000000000000000000004000000000008000400000000010000000000000000002000000000804000400000000000000000000000010000000000000000000040000004000000000401000000000800000000000000000084400800000020020000004000400000000000000000001000280000180008000006010010421002400000000000000000010010004080000000000000000000000000000000000000000000000000000c001000000000000000200000000000000000000000000000008810e007000000000000100000001000000000000000000000000000800000000000000000000000000000000000000000020000080000800140008000780000003c080010002006040001000040000010010800040000000020000000000040000000e0200000000400000280000018fe0000004000000070008000000000000000012100004000800000000000000000000000000000000008000000648800000000000000000000000000000000000000001002000000001840080001140800000106240000000000002000000040000001040004000000000000000000000000000000000000400000000000000000000000000000000000400000000001000000000000010000000000001a00000000000006000000000000050000000000200000000200000000000000000000000000000000000000000088000308000000000000000000c40040000000000000002041150280080100836100000000000000000000000000000100000000000000008000000000000000001020f78720880001c00000000080010001c8000000000000,0x100000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000020000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000040000000000000000000000000000000000000000100002000000000000010080000000000000000000000000008000000000020000000000008000000000000000000000100000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000080000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000001100000000010800000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0],
[0x40000a400400001440842000101c000420002208014800124180005010109c00015e985a4028000401008c104c4920089220859040244004e2481002609bcc082040208840048108604006921c66a80010003230004040c210800400826a0008008001001801000010000018000820210063c008002002043780142421e0201c2044080c038059a64007150000809000ca01780102000000005fca0020002000305004009000000b8042800340a8f101d319800011ea14027c004118004201c21020068020000040c10600700407100c000000000002100800a724101000100af614441029043409012c0980c00cd801629b010000800089a6de0808f21f8e66e0c00d9230a843a82000040600201d260590900880000c0101a00020010108bb334004400005400082000841313203090941000002c184014040bd400005100580400c00d9203e1e58b300000201e8263803ec05040012000f90a430a04884a0c801a8150230070100820218ce22014049cc000191c6000600210323806c078c00ce886ac61108d6808000587014800015c20000054000000000000021ecfde8e18a0810841008058000000340009204021140457030010d669804000e900101880002823f850000084b04004c0802c82028226000092880084749a046a0040070a080006440000000d00280201213000420d000210010c18010000088c016446904d00084e3102080b9259402054200c070000487508640063cc14e0000164c2f40c104004000000010300008010c002100b82c3900000000a080c581d802000742c01a11483fe4fb3a0a56941485781500d44006c08280c1feb4dca0278100e32690c90400a2440eb50ffc06500718099002084ca2b1f1800000700008001801c80480065633d8a02012801901c9010810620200fe40086c000d00e1d400458018108081902c010e008cf09f4404322100801180000202000080002306080345b91061300008040a81320ace8202292145390808011d101006260010f1d43c0e4ddbcc0400382020040081840e802009001cd48700e220202b1f0018c41,0x808028801008201000125084810800a000005b0d00000068048000d002410300201000402002110000800000002302dc422001500c0003808001110108000400609a000060900002b680000804009051d041100000041d210008148140010148051938b426840000004009f000202110000100000013020809c00000014012000000000000400206080080e0000008400001dc0748e003e9decd00110080f000000005f1a40fc80f001738400030000010204010000000010000000027e711c03100100000096004800020d10000002603c00000b940200006081040006300000000200203001a0102dad0c200002005801c002cc100000000002000110400000814080000000004100200202008140048c0000004100000040000008000060000402190a0880082020000000240000002000203e200207bac8300000542e0018000800000000000000700000000001018c0000300000fa000000c0000000000023644000080000000000c4c603000fe0000009e040000a20007844000000000000000000000040000000100000000000340002000200181004500000000000000000000000000000000000000000000f2fd001fba864fe8300001c000000ff0ba0008000c0000000000800040000000000000100000000200000000000000010e0c0079fc0a2020087c00002780812002000007fe00d60002780040000021018006090a193b000000324002223db0110025000000000000800082000100400000000400004000402000800800000e810300100040021802041d100000740010d00010038000800000000000006003000008000008001f7c04080108020300000000400000001a1000000000008000004000480186000000000000100005000402f4323b78f920000248000d500000100280a20000000028000000e00000012c8040000000000080003040000000398208000000000004000000006042c00000ac9200000006ce57f084008100007580108010020021ee000040400000000200019180000330004446d0838d567280635c80820002600004035900000060000,0x802000004005001e00500000000001002188000140000010100000009a080218062002600ac045800000000000020010008000042b04820610000001098203114010001172b2008000c11802080000204040840004000002160011026540000004404000800708e40021004440200400000181401040100000041029000089000018305c000400041022000000100000010000000000810000000000401004014810000084000801040000004850602a0080000560c00000400000000000000008001000c4200020902c1048202000040149db8002084200000000000001b00000002200800000000000020000000200000000000020000004000c6260000000102020020000000000000000010000000000000000403a000184680000c8015040894601e2520210021008780820cc000f600000d6014000020104218281a40480000019a00008020000064c200020000007410c0409000200040010600010118000210401c0680002c100000000c00040001000200100000c00a004000004000c000038000000108010010000000182820050010400040801020000000100000000001af49c840486fe2f298907440000000000001800040180020388160084000000800000200000000e800000204300000818d496014206020964c800c800000000000000004000002500000040000029000000000011400400400000020099000000040000002000290000000201c0000000028025800000000000000c0200000263183000000004000003000020040a206004000008000080020000040001080004008140003000000810200000022c0088000200000000001214088348400004a0020000181b148100000008004040000003045000e7786a787e2e0000000000000000840000100000004000040100890003700102013020000040000000c054000082f00000100020400000000400e0c4c0723c03102080da10000061020042e0a011000080008400000001000548044870000e0ed042001084e000800000000000008028100783208003004027040000800031800820080c805000,0xa7001872582538c0e08000a533e08800d000120c081820710683e282fa04c0c001c040001000040258140f2c3e04048021111c62a20001007000086eec52000048000000000004b0040000471006101202b88e3805800001e00806228812a10117222c34a51000c70bd8c2603a18dc60e8ef884200008d01062080020409c804fa20038d00b0039a0108c500a40002123ff3022c09611f40420020024f81e03800000800400006270a4288524000011000400066fa020000e012000000010a0000000000001949f0976fc00080001e8c010296007449b58c3f1f5a0132e0cc0000509418000000106742083146f40c102600024420e0500000010010000082040100001800000000007c000000000081081200062f0000040000000008000400090a0080a000000007d040020602c81200400000800000a004214aa002280008030623f40600000024008c080000000004100080000320049d8e003188100067a44000807a00030004000018909011100bbc03260d800295c000010009c0013b8720820745419e100217e748fc489c367508210cf6f0aba3e7faa5f8000000100000e0b260080000000000000000000000500ffa0044010110a010600000800020407f7a07180002fea201003bcb1b18208000010200000008000000000000002f0035f0703818e5bc0030c0d504000ccfdc0002001c629c00000000000061218a000702000001c7fd905044901004a04a01a04000000200000090300005788000080bb18c8200000000000400307e000403a4c4180800708004000100002008421002c0c00000180000001202805e80201c03c00000900007b300022000040002200000530d82448020000000301af3902c001000000800e00000000080017da050a45c00500019c2016df002be0fc06a84300003dc00087d780fc12fb0822d13a004001000000000000201108000600000001600000000000000000041000000001004000000000052040000000000400000000400200000220000000000000000000002000002000000000008008000000002000006400000090003002000,0x2c40422104022000000000000507408404840000002080800011001532104c410009108400018002050424000094202444000080408058000000000044000a01440000000000440000000009100c040400040200088080100400000000008e808000000020610002200000004010013000404080000004000240c10202010040300422208804000001000080005610000000002002000201008000004000400a02080000001100400000000240425000028000081008900046000038000438486fe0004c4000000001042490021011a00012000200000c00000888c18020100006800414f100008100000000140000000041900022000080080008400200000040046880001000002c108200a08020100222000000019c0204000001800880000c040005168200800000101c024240f8802400100c00001008058090150004000500b014424048000000000000000020108010000d600000000082400000000008000000000000000100108000800000008000200000030800020000000007003000000000100400000a002000200000000800008000408000200000026002000004800000000130000800000008000000000001200000006010100700800400000000000c000015c40000020000000000010000000000000000000000000000000080000010a00200e00088000000003800000008000000000000008004e00200820000000100000808800c4000084300880006600801bf00006c000000000010002600000008480000200000107080c00200000000e023800700000004000c804000640824040000fed500000010800000002000000300050001181400480000812001034004000010001c780040803220b80000004000000000000808208000000082008000000000c0040000a014044103c008000000400100041000020000800004000043fec01f6062000004019af0100000000000000000000000000000a201100001a00240200cf4310861c1022a803054000101000618000181f6cc0012100c43f708200a04408000000820010087210b8000c40041004080400,0x1500008400020801410302000000010000040000000c00410000000000000000008028041118002000001080014000000020800100000000000080020000000020000100040000000000002000c02080040000c0000000088100040000000000000000080400209000000080a100000400000000000008000000000040024000000000000000009a0000a000000000000000000000400000030200000000000000014d02400000003001000000208a008c400000000a0600288804000080a000000080020000000000018000000000000020000000400000002400000000400100020000100000000000000100010000001000000000000020008000800550000002000023008000000000000000000000000080010000000e32000000000004002020400400000000030000000001900000014001100000000000040000022020000080101200180161e00000000000000002000000004001020000000300000164400100000000000000000004000000000010000000000004000007f800001000100012000000000006003020000800000108010008100440000002102000000001000000000020000000000800000000000001100000180400900261000000000000842010000000610000804000000000000000000000000000040000001800000000000000800002000000800000000400010000000680000000108010000000000000000000001040080008000000000010001200070000000004009934000000204008000110007fc00000000009004034280155820402f3a0801090040800211800230f80400080400002c46100010000480000000000004000635c0be180206200101800681400004000421098200000218001000000000000000000000000000420000000000001101080028000400000000080000000000000000000000008100200100000010000000040400001100000202000020002000000000000041d00000000400000300000000200000000000e02c00000000000008100000040000000000000000000d40008102000000000820000400000020000,0xa760187248af38d4e0b8c0b5b7600e02f79c320d083861711683e542fa00c40020384a00108000225017efa43e00080828005c629210f10071a01a6eec50340808004b00010047c024113a871416319142baae3844bbf201600836a28912894b17222434a51020e70bd8de603e19dc68e8ef9842b76eadc31e208b820489c004fa20038d0133c392010bc500a3c00212fff2022909611f40420020024f81e0c000048aa0a53202670a42885380005110c4401066fa1c0000afd007fbe8000a002000002f801949ff9163c000a0001e8c0103f6247449b59c3f1f400132e0cc40005094399e4d6e1c2f420031c6f3fc1027e80244230f8000000110331c109e83190011192000007b847d9ffdbd9c74bc281384d6503680043fc00597f5ff230e2200008090060581c7dd9c060200c812004441ae800818a004200aa222a800080306a3f460000000041a0009b3dfdfc07c00008003ab20049dfe003588840067a4501ba07aae1c978bed261a106001100bbb63266d86e295cf13810809c0013b8720fa0741419eaf2217e748f848dc367508210cf6f0abc00001080000000011007107046403227b78010150d642f032c090000000000001680070e02c040000205f000550000002fea332003bcb1b07907dfd64c12b696c15f9798201339537af0135f0003818f13f7831c0f505f60ccfdc14f2001c629ee2807afb400061a0829807025e6005ceff905065841004a24a01a60000000200000090512b0e836018080fb18ca58bf379fee2f4003c7e0003c1a4051a084600800020050000222a4222f01300000c180182801202808030201e2bc0317f900007bb07c42002048023a00400130d8a44a79f000000301af3802c004457190000e00087948001017df050a1dc0040001ac2516df2928e0fc06a84304003dc20087d780fc12fb0822d13bb322ae0004000c0000201109608079c0000f63a278d83dccfdf7121c1cf9e000000040000000000111563000000206064900004082001e108b9800080000000260204230db0580180000000100010000083d780010640000009e668f85000,0x82640402500120000010000000500c08004080010000006800081004a000d404000104006d9c8988280050000081000256031140c0000180002001000800b411140002163208344806005889000400000040448040002805a2490020080200600800000006000834070100c0242090110002800000501c0104401c9200001300012c32f44c34000060201048001868000ce0008000c0002010006c0036000200786400180001107504000000598400002086900180e0200000300004080043c8ce14402422200020902c92102041701a00000000200002c08004888d180330000400840020004080004202010000200000000000000000000ee040000700280610a004520000000080000000010000000000000200402000004800000000004400002000b1283008002000781907c86f309e0001c62500411401400802d1b4c0d8140b1aa8a4094b0004100000001e00420340c0009e010200dc00070004005300000c8000000000000020000000000000000002200400000000001207fec400df010880ac60000c6010a702b6228008c296d10809100204800000000009c6f000e0128000000000000000000000001000000600008000000180020009000050000a0000031064015c010044346400000000000000000000000000000000000000c000000121000000001800c000000003800080009401000100008000904c6166f8fd00004a20004c00000887801da03408c00029f96dc3f8678a0011789200c1f044004000040200080900000010c00040d000010006024408000050180020d8008000c00084807d3c0d79301e850a80c03e00802208100068290e04011c8010026fc4800402404096808001850c2852620000401006160000010080000206080002400000000004120c00004023016945299c23805502000010104f2080000008000841240035ecd0be486003b02099af01000000400000000404100001141484dae0c0921a60240200cf43f9c69e082af84305411000060400e00202002218192210020000181050000000000108000000000009001d80000000040041,0x600000008a00140038885084010600279c200320a05180000406c00040040921e89a00a10200200043a08301000010098800080010f00001a006000200340020a20b000080410000913a8044202200180331031a3b32040040308045400862088040001081a00040201c000140010a00100100b76e02c2180013804882044805c00000090348010003008007c00080c00000120010000000000590a00000e801848232a53200c000880629c0000a00d4910908001c14080f8107fbe80484002020802f8900100f40000100220000008000000400000831000000720001000000ab01419e006e0f008010c01802b0cd81ee2980136dd8000090100318001803180a130321000b7b84013ef7df947c3e3061ded8513680003fa00197f5e72306a001150010000585c0058c01800010000000018e0009c01800000401d00100410401800024010006001a0001b3dfdfc07800f03c0fa80100607121065094009808901b1200b61c978bed260321600aa0140364c00016e8601f13820824380000080074e0020000ef2188080001014148023148220000447062788cb800000008007107040403227b68010150d642f032c08000000000000068000a002c0400000007e57d5f1808010001721600000007987dfd64c12b696c15f979820133953780060a0000060418035800040003f600300014f000020002e2807afb00000c00040000005f6000080000030205002040000801000004048024000001fb0a83616402000810018bf3fd7ee2f0000c800003c8120aa1c0560811b8040e5ca8826200228253c2211300300000000400814811001000377f040008040004401882002184101008003808038400407e0020000581004fc718c26908a087948101000019805801000061c03c5000022800a0041410084040000fa00000c000c0001d400443362af400890500002800a01608079c2210083a278d83dccfdf712180cf9e802001000a02000000011164208c000000608403900880002028b9820005f5e0102602d8cd0880090182000002009618001767d40d4940ada202724610700800,0x581903090100840300022608080e21b000038120c64780068028102d00001a2000010012020001400780000100fb3225d4208184002b0c38081fc11010a1c2400609b4fce849080b8168c1200240080425000000084409d210008049108110940051938b426858000000009d00020201000060284811002080990060a0340120001ce000000000206084080e003fe00400001dc0748e00be9de8d00110080f11fe1250000089f808800140843f8280402322020100022156100810001072719c43506950132002000800000d00df800060bc089b0b964200006081040006208eff000082200081a0902da00c200803221810d02acc1007fff7600b0003604000e081488004dcf4045b00400000228000478c00218c483fc0000d20400000c0f010400a190a088208202002f800240000400028507e2002071a48b00000502e0090004800000249f0106010044c000001018c0000004000fa000002c00061fb00002a00040441c068701259c446030440800000099049000a00e46cd7c000000000000110201200005000001000000081004082000002000181023147fffdc0200100104818b4dd008382faa5098107cd2f0fd001fba8e6fe8708001c836206bf0ba01080a044078d00008889801024004702021a380080102006042400484a0000f800078fc140004007c03b02380812002028097fe1096014780004bff7021001010000a093b000000324002220400015c2103fff910852000f040000e0000e813400000200340000000100ffc100e810304010043289816403d380a10744119d01012c1816602400004000000f000680600432880001f7c04020108020390004518180002001310000002a000000000200008008221590000560207e7cde0000210220b78f100001aa80004400202000000280800050128001302e00006082c804c0d507b6240900000400000900080104000000c8323c03102080ca2c00000289240000646c849f080088101006188101010420721ee00801421c1f7800401001400200300fa4444d0838d767280635c848280026000050348000030023be,0x50008181100000081e060000409e20000020005016078a0820500020000822021a062440481062042780000000f8004000000000240002c20641c00001000903004000fde000b003120004200088000800000080100004208254001422a444000004004008001900000020020000000404006011008000046142006101003080001cd0000000004c04101241103fe500000040000200800100070a0000701001fe01000000040000000030003f8020000800400004600150000008000401000010010080500084000200022004df80028440004080000040000030004000100efe00080000800000000045000000000040010401008007fff740040c600800040060846004dcf40020000000004003408000210020803fc30012802802001c0100bc400625001042100241f401c000018003000100100040a08340140004000228210000005249f0008402c20020202080307c003014000000000000200bf800000400010000200004008000081cf00f604090100000110000081003c000000000000000180000008000000000000000800400000104000000000007fffde0000f8e080103400084047c040a203c080010202ee8040008000060060150911040840000020020078800000440000000f80000008004d41683c2008259fe8020c8500000006000820480000200000001e10000430080000000090005003ff7000000000000000c00000064880000081b000000403fff800000100008000400001002000000011a400800011408000201072c00000001000070080020700000018400040000000e600000000040000020000000000040000000000080000001c00000004800004040800020002f000e00000000053020842000005a184a000220000606000000308a040000000101700000000200160000000000020000000000102000010003b742f00a0309400000f40002404000c400400000000008100030617d42c028190883610082a8100000000100804000088001000400001d0f7a00820c00a400000040003020f78720800161c02000003290811001c90409800183be,0xffffffffdfffbfffffffffffffff7ffdfffffffffffffffffffffffffffbffffbffffefeffffffefffffeff7fffbfb7ffffefffffffffffffffffffffffdffff3ffffffffffffffffffffffffffffffdfffffffffeffffffffffffffffffddff7ffff7ffffffffefffffffffffffffffffffebffffffdfffffffdffffdfff7ffffffffffff7bfffffffffffffffffffffffedffbffffffffffffffffffffffffffffffffbffffbffffffffffffffffffffffefffffffffffbffdfffffdfffffffffffffffffffffffbf3ffbffffffffffffffffffffffffffffff5fffffffffeffff9ffffeffffffb7eff7fffffbfffffffffffffffffffff7ffffdfffffdffffffffffff7ffffffff7dfffffffffffeffffffffffffffffbffffffff7fffffff4fdfffffffffffffffffffffbfdffffffffffffffffffffffffffffffffffffffffffffffffffffdffe76fffffffffffffffffffffffffffffffff7fffffffffffffffffffffcffffffffff7f7ffffffffbf7ff9fffffffdffffffffffffffffffff7fffbffbfeffffffffffbfffffffffffffffffffffffffffffffffdffffffffff5ffff7ffffffffffffffffffffffbffee9ffbbfeffef7fffffffff77ffffff7fffffffffffffffffffbfffffffdf7ffffefdfffffff7fffffffffffffffffefff7effffffffffffffffffffffffffffffffffffffffffffffffffffffef7ffeffffffffbfefdffffffefffffffffffffffffbffffff7ffff9ffffffffffffffbfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbfffffff3ffbfffffffffffbffffffffffffffffffffff7effdfffffffffffffbfffffffffffffffffffe3fffffcffffffffffff7fdffffffffffffffffbffffa7ff7fffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffefffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbff7f7ff7ffffffffe3fffffffffffffffffffffff,0x200040000000000000008002000000000000000000000000000400004000010100000010000010080004048000010000000000000000000000020000c0000000000000000000000000000002000000000100000000000000000022008000080000000010000000000000000000001400000020000000200002000800000000000284000000000000000000000001200400000000000000000000000000000000400004000000000000000000000010000000000040020000020000000000000000000000040c004000000000000000000000000000000a0000000001000060000100000048100800000400000000000000000000080000200000200000000000080000000082000000000001000000000000000040000000080000000b02000000000000000000000402000000000000000000000000000000000000000000000000000020018900000000000000000000000000000000080000000000000000000003000000000080800000000408006000000020000000000000000000080004004010000000000400000000000000000000000000000000020000000000a00008000000000000000000000040011600440100108000000000880000008000000000000000000040000000208000010200000008000000000000000001000810000000000000000000000000000000000000000000000000000001080010000000040102000000100000000000000000400000080000600000000000000400000000000000000000000000000200000000000000000000000000000000040000000c0040000000000040000000000000000000000810020000000000000400000000000000000001c00000300000000000080200000000000000004000058008000001000000000000000000000000000000000004000000000000000000000000000800000000000000400000000000000000000000000000000000001001000000000040000000000000000000000000000000000000000000000000000000000002000000400808008000000001c00000000000000000000000]
]

def permDigitPlanes : List (List Nat) := [
[planesOfRuns [(275,1484),(1879,2064),(2499,4150),(4759,5005),(5102,5157),(5229,5323),(5475,5509),(5541,5597),(5678,5751),(5797,5845),(5860,5865),(5878,5944),(5958,5963),(5967,5984),(5997,6058),(6071,6077),(6096,6104),(6110,6111),(6113,6123),(6125,6126),(6134,6138),(6139,6141),(6142,6144)],planesOfRuns [(0,275),(2499,2830),(3338,3910),(4495,4570),(5157,5323),(5475,5509),(5541,5653),(5678,5751),(5797,5912),(5967,6019),(6029,6051),(6058,6071),(6086,6096),(6098,6104),(6106,6107),(6112,6115),(6120,6125),(6131,6134),(6140,6141),(6142,6143)],planesOfRuns [(1185,1484),(2064,3102),(3521,3910),(4042,4495),(5102,5229),(5323,5475),(5509,5678),(5779,5797),(5815,5845),(5865,5944),(5958,5977),(6019,6029),(6077,6080),(6086,6093),(6094,6096),(6106,6110),(6111,6112),(6125,6128),(6132,6133),(6134,6135),(6136,6137),(6141,6142)],planesOfRuns [(275,1185),(1484,1879),(3338,3521),(3910,4042),(4570,4759),(5229,5509),(5723,5751),(5845,5860),(5997,6008),(6029,6033),(6051,6073),(6077,6080),(6093,6094),(6103,6106),(6107,6111),(6112,6125),(6128,6129),(6131,6132),(6133,6134),(6138,6139),(6142,6144)]],
[planesOfRuns [(275,721),(2064,2499),(3338,3910),(4345,4676),(4857,5005),(5229,5323),(5399,5475),(5568,5597),(5723,5751),(5779,5815),(5845,5912),(5925,5944),(5958,5963),(5984,5997),(6019,6033),(6053,6058),(6086,6093),(6094,6096),(6103,6107),(6110,6111),(6112,6113),(6120,6124),(6128,6129),(6131,6133),(6136,6137),(6138,6141),(6142,6143)],planesOfRuns [(275,721),(1185,1484),(3102,3338),(3521,3747),(3910,4345),(4570,4676),(4759,5005),(5102,5157),(5229,5323),(5399,5475),(5541,5568),(5597,5678),(5723,5751),(5779,5797),(5815,5845),(5860,5865),(5878,5897),(5925,5977),(5997,6033),(6053,6065),(6073,6077),(6080,6086),(6094,6096),(6103,6110),(6113,6115),(6120,6125),(6126,6128),(6129,6134),(6135,6138),(6141,6143)],planesOfRuns [(721,1185),(1484,1879),(2499,2830),(3747,4150),(4345,4570),(4676,4759),(5005,5229),(5475,5509),(5541,5568),(5653,5751),(5860,5865),(5951,5963),(5967,5997),(6019,6051),(6058,6065),(6071,6073),(6093,6094),(6098,6104),(6110,6112),(6115,6123),(6125,6132),(6133,6136),(6140,6144)],planesOfRuns [(721,2064),(2830,3102),(4676,4759),(4857,5102),(5323,5475),(5568,5653),(5678,5723),(5751,5779),(5797,5860),(5865,5878),(5897,5951),(6008,6019),(6033,6053),(6071,6080),(6093,6098),(6104,6106),(6107,6110),(6111,6115),(6132,6133),(6136,6137),(6139,6140)]],
[planesOfRuns [(721,1185),(2830,3102),(3338,3747),(3910,4042),(4150,4345),(4495,5102),(5323,5399),(5509,5653),(5678,5779),(5815,5897),(5912,5944),(5951,5958),(5977,6019),(6033,6053),(6058,6065),(6071,6073),(6077,6080),(6093,6094),(6098,6103),(6106,6110),(6111,6113),(6115,6126),(6128,6132),(6134,6136),(6137,6140)],planesOfRuns [(721,1484),(1879,2064),(2499,2830),(3338,3521),(4042,4150),(4345,4495),(4570,4676),(5157,5323),(5509,5568),(5597,5653),(5678,5723),(5751,5779),(5797,5815),(5845,5865),(5925,5944),(5951,5963),(5967,5977),(6019,6051),(6058,6065),(6071,6086),(6096,6098),(6103,6106),(6107,6110),(6112,6115),(6124,6125),(6126,6129),(6133,6135),(6136,6138),(6139,6141),(6142,6143)],planesOfRuns [(0,1185),(3338,3910),(4150,4495),(4570,4759),(4857,5005),(5102,5157),(5323,5399),(5568,5597),(5751,5797),(5944,5967),(6008,6019),(6033,6051),(6058,6065),(6073,6086),(6103,6104),(6107,6112),(6115,6120),(6131,6133),(6135,6138)],planesOfRuns [(2830,3102),(3747,3910),(4042,4150),(4495,4570),(4759,4857),(5005,5102),(5157,5323),(5399,5568),(5597,5751),(5779,5797),(5845,5865),(5878,5912),(5944,5951),(5963,5977),(6065,6071),(6086,6093),(6096,6098),(6104,6107),(6110,6111),(6123,6125),(6126,6128),(6129,6131),(6134,6135),(6138,6140),(6142,6144)]],
[planesOfRuns [(0,275),(721,2064),(2499,3102),(3747,4042),(5005,5102),(5157,5323),(5475,5568),(5597,5678),(5723,5779),(5797,5815),(5845,5860),(5897,5925),(5944,5951),(5958,5963),(5967,5977),(6008,6019),(6051,6053),(6058,6065),(6071,6077),(6080,6093),(6094,6096),(6104,6106),(6123,6124),(6125,6126),(6133,6135),(6137,6138),(6141,6142)],planesOfRuns [(721,1185),(1484,2064),(2830,3102),(3747,3910),(4345,4570),(4676,4759),(5005,5102),(5323,5509),(5568,5597),(5779,5815),(5865,5951),(5963,5967),(5997,6053),(6058,6065),(6071,6080),(6093,6094),(6096,6106),(6107,6110),(6111,6112),(6115,6120),(6123,6124),(6132,6133),(6134,6135),(6138,6139),(6140,6141),(6142,6144)],planesOfRuns [(2064,2499),(3102,3521),(3910,4345),(4570,4676),(4759,5005),(5157,5323),(5399,5475),(5751,5815),(5912,5925),(5951,5958),(5963,5977),(5984,6051),(6053,6058),(6065,6071),(6073,6077),(6093,6103),(6104,6107),(6112,6113),(6124,6125),(6128,6129),(6134,6135),(6136,6137),(6139,6141)],planesOfRuns [(0,721),(1484,1879),(2064,3521),(4042,4570),(4857,5005),(5323,5399),(5509,5568),(5597,5653),(5897,5912),(5925,5944),(5958,5963),(5977,5984),(6051,6073),(6080,6093),(6110,6111),(6112,6113),(6115,6131),(6132,6134),(6136,6139),(6141,6142)]],
[planesOfRuns [(275,1879),(2064,2830),(3521,3910),(4495,4676),(5157,5229),(5323,5509),(5678,5723),(5751,5797),(5815,5845),(5878,5912),(5951,5958),(5977,5984),(6029,6033),(6058,6065),(6073,6094),(6096,6106),(6110,6112),(6123,6124),(6126,6131),(6132,6134),(6135,6136),(6139,6144)],planesOfRuns [(0,275),(721,1484),(1879,3102),(3521,3747),(4150,4345),(4495,4570),(5005,5399),(5568,5597),(5678,5723),(5815,5845),(5865,5878),(5944,5951),(5958,5967),(5984,6008),(6019,6029),(6051,6053),(6080,6096),(6098,6103),(6104,6106),(6111,6112),(6115,6120),(6128,6131),(6137,6138),(6141,6142),(6143,6144)],planesOfRuns [(0,275),(1484,2499),(3102,3521),(3910,4042),(4495,4570),(4759,5102),(5509,5568),(5597,5751),(5845,5865),(5878,5925),(5951,5958),(5977,5997),(6029,6033),(6065,6077),(6096,6103),(6111,6112),(6115,6120),(6123,6124),(6126,6128),(6131,6132),(6133,6135),(6137,6138),(6139,6140),(6142,6143)],planesOfRuns [(721,1185),(2830,3102),(3521,3747),(3910,4495),(4759,4857),(5475,5541),(5568,5597),(5653,5678),(5723,5779),(5797,5845),(5860,5878),(5963,5967),(5997,6029),(6033,6065),(6080,6093),(6094,6096),(6103,6104),(6112,6115),(6125,6126),(6128,6129),(6131,6133),(6134,6137),(6141,6142),(6143,6144)]],
[planesOfRuns [(275,1185),(1484,2064),(2499,3521),(3747,3910),(4042,4495),(4676,4759),(5005,5157),(5323,5475),(5509,5541),(5860,5865),(5878,5897),(5912,5925),(5944,5958),(5967,5977),(5984,5997),(6065,6073),(6093,6098),(6103,6110),(6111,6112),(6115,6123),(6124,6129),(6131,6133),(6135,6136),(6139,6140),(6141,6142)],planesOfRuns [(0,275),(1484,1879),(2064,2499),(2830,3102),(3338,3521),(3747,3910),(4150,4345),(4570,5157),(5229,5323),(5475,5541),(5568,5678),(5723,5751),(5815,5845),(5878,5897),(5912,5944),(5951,5963),(5967,5977),(5984,5997),(6033,6051),(6053,6080),(6096,6098),(6103,6104),(6110,6112),(6113,6123),(6125,6128),(6131,6132),(6135,6136),(6138,6142),(6143,6144)],planesOfRuns [(275,1185),(3910,4042),(4150,4345),(4495,4570),(5005,5102),(5229,5323),(5568,5597),(5751,5779),(5815,5845),(5865,5878),(5925,5944),(6008,6019),(6029,6033),(6053,6058),(6071,6073),(6077,6094),(6096,6103),(6113,6115),(6123,6125),(6126,6128),(6129,6131),(6132,6133),(6136,6138),(6141,6142)],planesOfRuns [(0,275),(1879,2064),(3102,3338),(3521,3910),(4042,4150),(4676,5005),(5102,5157),(5399,5475),(5653,5751),(5779,5797),(5845,5860),(5865,5897),(5944,5977),(5997,6019),(6029,6033),(6080,6086),(6098,6103),(6104,6106),(6115,6120),(6123,6124),(6128,6131),(6135,6136),(6140,6141),(6142,6144)]],
[planesOfRuns [(0,275),(1185,1484),(2064,2830),(3102,3338),(3521,3747),(3910,4042),(4150,4676),(5005,5157),(5323,5475),(5541,5568),(5597,5678),(5723,5815),(5845,5860),(5865,5878),(5925,5977),(6019,6029),(6033,6051),(6053,6058),(6065,6080),(6093,6096),(6107,6111),(6113,6115),(6128,6132),(6134,6135),(6138,6139),(6143,6144)],planesOfRuns [(275,721),(1185,1879),(2064,2499),(2830,3102),(3910,4150),(4345,4759),(4857,5005),(5102,5157),(5323,5475),(5509,5541),(5597,5678),(5723,5779),(5845,5878),(5912,5925),(5944,5958),(5977,5984),(6019,6029),(6033,6053),(6065,6071),(6073,6096),(6107,6111),(6113,6115),(6124,6125),(6129,6131),(6136,6137),(6139,6140)],planesOfRuns [(1484,2064),(2499,2830),(3102,3338),(3747,4042),(4857,5102),(5157,5229),(5323,5475),(5568,5723),(5779,5797),(5815,5860),(5878,5912),(5977,5984),(5997,6008),(6029,6033),(6051,6058),(6096,6098),(6103,6107),(6112,6113),(6120,6123),(6124,6125),(6126,6128),(6129,6131),(6132,6134),(6138,6139),(6141,6144)],planesOfRuns [(1185,1484),(1879,2499),(3521,3747),(4345,4759),(5157,5229),(5509,5541),(5568,5597),(5751,5779),(5815,5845),(5860,5865),(5912,5951),(5984,5997),(6033,6051),(6065,6071),(6077,6086),(6093,6094),(6098,6107),(6115,6120),(6126,6128),(6132,6133),(6135,6136),(6137,6138),(6141,6142)]],
[planesOfRuns [(0,275),(1484,1879),(3102,3521),(3910,4150),(4759,4857),(5102,5229),(5475,5509),(5541,5568),(5653,5678),(5797,5845),(5860,5865),(5897,5925),(5944,5951),(5963,5984),(5997,6008),(6019,6029),(6033,6053),(6058,6071),(6073,6077),(6093,6104),(6106,6110),(6111,6120),(6123,6125),(6128,6131),(6133,6134),(6136,6138)],planesOfRuns [(1185,1879),(2064,3338),(3521,4150),(4759,4857),(5005,5157),(5323,5541),(5653,5779),(5878,5925),(5951,5958),(5963,5967),(5984,6008),(6019,6033),(6053,6058),(6071,6077),(6093,6094),(6098,6103),(6104,6107),(6110,6112),(6120,6131),(6132,6133),(6135,6136),(6137,6139),(6141,6142)],planesOfRuns [(0,3102),(3521,3747),(4676,4759),(5102,5157),(5229,5399),(5475,5597),(5751,5779),(5797,5815),(5845,5860),(5925,5944),(5997,6019),(6051,6053),(6058,6065),(6080,6086),(6093,6094),(6104,6110),(6112,6113),(6123,6124),(6128,6129),(6131,6132),(6138,6141),(6143,6144)],planesOfRuns [(275,721),(3338,3521),(3910,4042),(4495,4570),(4857,5102),(5229,5323),(5399,5475),(5597,5653),(5678,5723),(5815,5897),(5912,5925),(5958,5997),(6019,6033),(6071,6077),(6094,6103),(6110,6112),(6120,6123),(6125,6126),(6129,6131),(6134,6138),(6139,6141),(6143,6144)]],
[planesOfRuns [(0,721),(2499,2830),(4495,4570),(4759,4857),(5229,5475),(5751,5797),(5815,5860),(5878,5897),(5912,5958),(5984,5997),(6019,6051),(6053,6058),(6071,6073),(6077,6086),(6098,6104),(6112,6113),(6120,6123),(6126,6128),(6129,6135),(6138,6139),(6140,6141),(6143,6144)],planesOfRuns [(0,1185),(1484,2830),(3102,3338),(3521,4042),(4150,4570),(4676,5005),(5229,5399),(5509,5568),(5678,5723),(5797,5815),(5845,5865),(5897,5912),(5944,5951),(5977,5997),(6008,6019),(6029,6033),(6065,6071),(6077,6080),(6096,6098),(6104,6107),(6111,6113),(6125,6129),(6133,6134),(6136,6137),(6138,6141),(6142,6143)],planesOfRuns [(2830,3102),(3747,3910),(4042,4345),(4570,4857),(5229,5323),(5399,5509),(5678,5723),(5815,5845),(5865,5878),(5944,5951),(5958,5963),(5967,5977),(6008,6019),(6033,6053),(6058,6077),(6080,6093),(6094,6096),(6098,6104),(6111,6123),(6125,6126),(6133,6134),(6135,6136),(6137,6140),(6142,6143)],planesOfRuns [(275,721),(1185,2830),(3102,3521),(3910,4042),(4570,4676),(5005,5229),(5323,5399),(5475,5509),(5568,5597),(5779,5815),(5897,5925),(5967,5997),(6086,6093),(6094,6096),(6107,6110),(6113,6120),(6123,6125),(6126,6128),(6131,6132),(6134,6135),(6136,6138),(6140,6142)]],
[planesOfRuns [(721,1484),(1879,2499),(3338,3521),(4042,4495),(4570,5005),(5102,5157),(5229,5323),(5399,5475),(5509,5541),(5568,5597),(5653,5751),(5779,5797),(5860,5878),(5897,5912),(5925,5944),(5963,5977),(5984,6019),(6029,6033),(6051,6053),(6065,6071),(6077,6094),(6098,6103),(6106,6107),(6110,6113),(6115,6128),(6129,6131),(6133,6134),(6135,6136),(6137,6139),(6140,6141),(6142,6143)],planesOfRuns [(275,721),(1185,1484),(1879,2499),(3102,3338),(3521,3747),(4042,4150),(4345,4495),(4759,5005),(5157,5229),(5399,5509),(5568,5597),(5779,5797),(5845,5860),(5925,5958),(5963,5984),(6051,6053),(6106,6111),(6112,6113),(6115,6120),(6125,6128),(6131,6132),(6133,6136),(6137,6140),(6141,6144)],planesOfRuns [(1185,1879),(3102,3521),(4345,4495),(4570,4676),(5005,5102),(5509,5568),(5597,5678),(5723,5878),(5912,5951),(5958,5967),(5997,6008),(6019,6029),(6033,6051),(6053,6058),(6073,6077),(6086,6093),(6096,6098),(6107,6111),(6113,6115),(6125,6126),(6128,6131),(6135,6136),(6143,6144)],planesOfRuns [(0,721),(1879,2064),(2499,2830),(3521,3747),(4042,4345),(4759,4857),(5102,5157),(5475,5509),(5541,5653),(5678,5723),(5751,5779),(5878,5897),(5912,5925),(5951,5963),(5984,5997),(6008,6029),(6058,6080),(6093,6104),(6106,6107),(6111,6113),(6120,6123),(6124,6125),(6139,6142)]],
[planesOfRuns [(0,275),(1185,1879),(2830,3102),(3747,4345),(4570,4857),(5005,5229),(5323,5399),(5475,5541),(5568,5653),(5678,5723),(5751,5845),(5944,5958),(5963,5967),(5997,6008),(6019,6029),(6033,6051),(6053,6058),(6065,6071),(6096,6098),(6106,6107),(6112,6120),(6124,6125),(6126,6128),(6131,6133),(6136,6139),(6141,6142),(6143,6144)],planesOfRuns [(0,1185),(2499,2830),(3338,3521),(3910,4345),(4676,4759),(5005,5102),(5157,5229),(5399,5475),(5509,5541),(5568,5678),(5751,5845),(5860,5865),(5878,5897),(5925,5944),(5963,5967),(5997,6019),(6051,6058),(6071,6073),(6077,6080),(6086,6103),(6113,6123),(6124,6126),(6129,6133),(6134,6137),(6138,6139),(6141,6142),(6143,6144)],planesOfRuns [(275,721),(3521,3747),(4042,4150),(4345,4570),(4676,4857),(5157,5229),(5509,5541),(5860,5865),(5878,5912),(5944,5951),(5977,5984),(6053,6073),(6103,6111),(6113,6125),(6133,6135),(6137,6138),(6142,6143)],planesOfRuns [(0,275),(721,1484),(2064,2830),(3102,3338),(3747,3910),(4345,4676),(5005,5102),(5229,5399),(5541,5568),(5723,5751),(5779,5815),(5897,5912),(5951,5958),(5967,5984),(6019,6051),(6058,6065),(6077,6093),(6096,6103),(6111,6112),(6126,6128),(6129,6132),(6133,6134),(6138,6141),(6142,6143)]],
[planesOfRuns [(0,275),(1484,2499),(3102,3338),(4345,4495),(4676,4759),(4857,5005),(5157,5323),(5597,5723),(5845,5860),(5865,5878),(5958,5967),(5977,6019),(6051,6065),(6077,6093),(6094,6098),(6104,6106),(6107,6110),(6113,6115),(6124,6125),(6133,6134),(6135,6137),(6139,6140),(6141,6143)],planesOfRuns [(0,275),(1879,2064),(3102,3521),(4345,4759),(5005,5229),(5475,5509),(5541,5568),(5751,5815),(5865,5878),(5897,5925),(5958,5963),(5967,5997),(6008,6019),(6033,6058),(6065,6071),(6080,6093),(6094,6104),(6106,6107),(6110,6113),(6115,6120),(6123,6124),(6128,6129),(6131,6132),(6133,6138),(6139,6140)],planesOfRuns [(0,275),(1185,1484),(1879,2064),(2499,3102),(3521,3747),(4495,4570),(5323,5399),(5475,5509),(5678,5751),(5797,5815),(5845,5860),(5865,5878),(5897,5912),(5925,5944),(5951,5958),(5977,5997),(6019,6029),(6051,6053),(6077,6080),(6094,6096),(6104,6106),(6110,6111),(6112,6113),(6120,6123),(6125,6126),(6128,6132),(6136,6137),(6138,6141)],planesOfRuns [(721,1879),(2064,4042),(4150,4345),(4570,4676),(4759,5005),(5102,5323),(5509,5568),(5653,5678),(5751,5797),(5815,5845),(5860,5865),(5925,5967),(5997,6019),(6033,6051),(6053,6058),(6073,6077),(6093,6094),(6103,6104),(6106,6110),(6111,6112),(6113,6115),(6120,6123),(6125,6126),(6132,6135),(6137,6139),(6142,6143)]],
[planesOfRuns [(275,721),(1879,2499),(2830,3338),(3521,3747),(4042,4570),(4676,4759),(4857,5102),(5157,5229),(5475,5678),(5865,5878),(5958,5967),(5977,5984),(6008,6019),(6029,6033),(6058,6071),(6073,6077),(6080,6093),(6104,6106),(6107,6112),(6113,6115),(6125,6128),(6132,6133),(6134,6135),(6136,6137),(6140,6144)],planesOfRuns [(275,1185),(1484,1879),(2830,3521),(3747,4042),(4150,4345),(4570,4676),(4759,5005),(5323,5399),(5541,5568),(5653,5797),(5815,5860),(5865,5878),(5897,5925),(5958,5963),(5977,5984),(6053,6073),(6080,6093),(6107,6111),(6112,6113),(6120,6124),(6125,6126),(6128,6131),(6132,6133),(6134,6135),(6140,6141),(6143,6144)],planesOfRuns [(0,1484),(1879,2499),(2830,3521),(4570,4676),(4759,5005),(5102,5157),(5229,5323),(5399,5509),(5597,5653),(5723,5751),(5797,5815),(5860,5865),(5878,5897),(5912,5925),(5944,5951),(5963,5977),(5984,6008),(6051,6053),(6065,6071),(6077,6096),(6113,6115),(6123,6125),(6132,6133),(6135,6136),(6138,6139),(6140,6142),(6143,6144)],planesOfRuns [(0,275),(3747,3910),(4150,4495),(4676,4759),(5102,5229),(5653,5678),(5797,5815),(5865,5897),(5925,5944),(5951,5958),(5977,6008),(6019,6033),(6051,6058),(6073,6077),(6106,6111),(6125,6126),(6128,6129),(6131,6132),(6133,6134),(6135,6136)]]
]

def transBigPlanes : List (List Nat) :=
  applyPermMaskPlanes rawBigPlanes (permSelectPlanes full permDigitPlanes)

def colorPlanes : List (List Nat) :=
  greedyColorPlanes full transBigPlanes

theorem planesOK : cyclicBigPlaneOKOfRaw full rawBigPlanes permDigitPlanes colorPlanes = true := by
  decide +kernel

end CycRawPlaneW


/-! semantic instance -/

namespace CycRawPlaneW
open BitplaneCyclicColoringCompute PlaneSlotColoringGlue BitplaneFixedColoringReflection CompletionMaskReconstructionMin E19AtomicMask


theorem cyclicBigPlaneOKOfRaw_true_iff (ones : Nat) (rawSlots : List (List Nat))
    (pd : List (List Nat)) (colors : List (List Nat)) :
    cyclicBigPlaneOKOfRaw ones rawSlots pd colors = true ↔
      permDigitsBadPlane ones pd = 0 ∧
      cyclicBigBadPlane ones
        (applyPermMaskPlanes rawSlots (permSelectPlanes ones pd)) colors = 0 := by
  unfold cyclicBigPlaneOKOfRaw cyclicBigPlaneOK
  rw [Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨beq_iff_eq.mp h.1, beq_iff_eq.mp h.2⟩
  · intro h
    exact ⟨beq_iff_eq.mpr h.1, beq_iff_eq.mpr h.2⟩

theorem planesOK_split :
    permDigitsBadPlane full permDigitPlanes = 0 ∧
      cyclicBigBadPlane full
        (applyPermMaskPlanes rawBigPlanes (permSelectPlanes full permDigitPlanes)) colorPlanes = 0 := by
  exact (cyclicBigPlaneOKOfRaw_true_iff full rawBigPlanes permDigitPlanes colorPlanes).mp planesOK

theorem lane0_semanticCompletion_properColoring :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ semanticPairCompletion (slotLineActiveFamily rawBigPlanes 0),
        ∀ b ∈ semanticPairCompletion (slotLineActiveFamily rawBigPlanes 0),
          a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  rcases planesOK_split with ⟨hp, hb⟩
  exact exists_coloring_rawSlotLineActiveFamily_of_planes (width:=width) (lane:=0)
    (by rw [width]; omega) rawBigPlanes permDigitPlanes colorPlanes rfl rfl hp hb


theorem allLanes_semanticCompletion_properColoring :
    ∀ lane < width,
      ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ semanticPairCompletion (slotLineActiveFamily rawBigPlanes lane),
          ∀ b ∈ semanticPairCompletion (slotLineActiveFamily rawBigPlanes lane),
            a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  intro lane hl
  rcases planesOK_split with ⟨hp, hb⟩
  exact exists_coloring_rawSlotLineActiveFamily_of_planes (width:=width) (lane:=lane)
    hl rawBigPlanes permDigitPlanes colorPlanes rfl rfl hp hb



theorem lane0_extract_eq :
    (rawBigPlanes.map fun lv => extractMask13 lv 0) = [7,56,73,84,289,448,648,1154,1537,2058,2177] := by
  decide +kernel

theorem lane0_activeFamily_eq_extracted_row :
    slotLineActiveFamily rawBigPlanes 0 =
      (((rawBigPlanes.map fun lv => extractMask13 lv 0).filter fun m => m ≠ 0).toFinset.image (decode 13)) := by
  rw [slotLineActiveFamily_eq_nonzeroLaneMasks_image_decode]
  rw [laneMasksOfPlanes_eq_extract]

theorem lane0_activeFamily_eq_row0_pure :
    slotLineActiveFamily rawBigPlanes 0 =
      ([7,56,73,84,289,448,648,1154,1537,2058,2177].toFinset.image (decode 13)) := by
  rw [lane0_activeFamily_eq_extracted_row]
  rw [lane0_extract_eq]
  rfl


end CycRawPlaneW


/-- Every representative in this shard catalog has a proper coloring of its semantic
pair completion, stated in the endpoint's explicit object-set shape. -/
def shardCatalog : Finset (Finset (Finset (Fin 13))) :=
  (Finset.univ : Finset (Fin CycRawPlaneW.width)).image fun lane =>
    PlaneSlotColoringGlue.slotLineActiveFamily CycRawPlaneW.rawBigPlanes lane.val

theorem shardCatalog_properColoring :
    ∀ R ∈ shardCatalog,
      ∃ c : Finset (Fin 13) → Fin 13,
        ∀ A B : Finset (Fin 13),
          A ∈ R ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ R, ¬ z ⊆ a) →
          B ∈ R ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ R, ¬ z ⊆ a) →
          A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  intro R hR
  rw [shardCatalog, Finset.mem_image] at hR
  rcases hR with ⟨lane, _hlane, rfl⟩
  rcases CycRawPlaneW.allLanes_semanticCompletion_properColoring lane.val lane.isLt with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro A B hA hB hne hinter
  apply hc A
  · simpa [CompletionMaskReconstructionMin.semanticPairCompletion,
      CompletionMaskReconstructionMin.uncoveredPairLines] using hA
  · simpa [CompletionMaskReconstructionMin.semanticPairCompletion,
      CompletionMaskReconstructionMin.uncoveredPairLines] using hB
  · exact hne
  · exact hinter

/-- Exact H1/H2 coloring-conjunct adapter for any leaf-local subcatalog. -/
theorem properColoring_conjunct_of_subset
    (T : Finset (Finset (Finset (Fin 13)))) (hsub : T ⊆ shardCatalog) :
    ∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
      A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun e => ∀ a ∈ F, ¬ e ⊆ a) →
      B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun e => ∀ a ∈ F, ¬ e ⊆ a) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  intro F hF
  exact shardCatalog_properColoring F (hsub hF)
