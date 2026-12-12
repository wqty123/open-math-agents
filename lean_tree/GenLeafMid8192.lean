-- GENERATED COLORING LEAF; do not edit constants by hand
-- manifest.kind: erdos19-cyclic-coloring-leaf-v1
-- manifest.width: 8192
-- manifest.ordinals_sha256: 35bb54362f0ccf601d32bb42c3e7d72b50dc213e7a48590bfccfd354cdb9e60c
-- manifest.target_rows_sha256: 81f8cf938434b6634ce161a232113b8c78834463eed4d213c01170f175bacc24
-- manifest.ranked_certificates_sha256: d32ad2013ab01be65db0a86bc1b788418f8a06960aa8af348b9c07e5057dbc96
-- manifest.ranked_perms_sha256: dd977646b3f06f389ca8bc8ff501cb1a64af32467d61e3f845d9310675cf9733
-- manifest.first_ordinal: 1000000
-- manifest.last_ordinal: 1008191
-- manifest.contiguous: True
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

def width : Nat := 8192
def full : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def rawBigPlanes : List (List Nat) := [
[0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x800040e400001000010000400001d3301a74804000000000000480001004000000000008000001400000200000800000e400000000000000d00000000009020000000001ac000000000000000000000000000000000100000500000002e00000200000000000000000000000000000000000000000d80c0007008001000000180000ea07400010000000100000000000000000000000000000000000000000000000000000000000040000540000000310000000000000000000b8000001f010050000680000000039000000000001a60008300001032200031c5e00038080501cd00000040010200500780003006020000c1818000000020000000000002eb80050860000000000002e7800048000007000e16100000000080e000000000000000000000000000000000000000000000000000000010001fc0000000000000cc0009200ca000080100000000dbf0e0c50820060814000083800003c0000000000000000000000000000000000040000000000703e000044000000000000000000e3f102741004000000020000000800000078601e4000000000000000000000000000001082b18000108009180030000020201400000000000002800000000000000000000002000000000000000000b0092000c0044c2487908019526cf6bd6170011b0c204b7f32833e7002024000000004018000013720000000000072da808be70c0000347a510082a746ff1dfb9a02ec050c8ed3168035889b80d210a426ecdf03728008db04000780d16722d3d86059eeddc0362820000500002440021000600000028010001280002c010000400080003000040130000440060000001108000000000e0000002d80080080080400090000101008400000000080000100040000000000000000000c40025081b30000012000000000000000000000000000000016802c0010000c00380607000000600000003025004020000080000003000001a000000a00000000000000009000000c000000000001cf00040000001c0000000000007e000240000000400000006f0019040004120800000000000e180000000000000000000000000100000000000000054180000000000180000000000000e000202000000000471f4316c534817698a80000000030000028137c20774344cecb664002000000801808000000000006000400000000300000800040000000080000000000000600040000080000000600000001000000000200000000000000000001000000000000000000000000000000000018000000000800004000000000000c000000000000000000000000380000000000600000000000000000000000760000000415120000000004800000000000000000000000000000020000017413bdcf68ac0000000000000001ffdcf302c86ffee6fe00040000,0x1139015608092e7f18a070e0c0020004986de1cc094ce48320000600080000800300021a0058a48006ba00401f9000083a000103880015f9e3101102400004003c20081e0000000158070000013000ce6581e60b0c0600b0de1cd0430c101b21cc00000000038000c1054000002008029da040060001070184249ffc044820501080000038040520000225a01c81519201120800000000000000000000000000000000000004b8a4fa0009cd7fca06f3fe05a3c00ed2a33403d101c002f7083418019b9b4d1c00000200000440000024c34101411e444a000000040480d000000006002001de80000270880084c00000000007442200009c8207c78d0000000097956c0000012100028113bc070068d0000ad67ffe5e7714bed1cc7f9f8b1bfee7beeffffdebfbd6c17f6e5d95fd0000000000003e000002000000000000000000000000000001fe000020000020040359e621fce11c2fd75c1fffffdfdcffc703fbcff8dcfbdfbffff001a80810440c1838001003ab001a480cd7e7920511c00c0006bc3667ff2cdbfb8c0b6ffbdff819fe0bdfffffff8303fbfefdfdfffffff0cc4700a7110001156a40008101048d86000ad54b086bf0d40002314a2024acdf04a70388002101280388d804c4a00c200210a00c3686848c0ad9008000400e2a4201094004c780180410012454ca0aa1044ff0688c2384091000c05000f2408328883c900aade34581800e2002585031a013000607d80176061000200591000508452e2006b7fc03b06904c0421082000203fc0d4500c00281112242d0000994250182229c44949eac000040008057002420063a48102102838865031c820400883180000c4b4824000000020031e7408008a0080200800020071db10a0a100000014090060010d018c0c0c0044100800000000c0000000000000000000003231e910c080070002400001c8000000000000800c021a1e0c2c05068a00e887023216fd3d25adf6bee5b7ff800e00000030000000000040000851fa57b961cbbff140083800000095880034906b0c8190682241881325d6f7dc87dffd90e7fff8c0feff5ebfffffc812f002a8110009405d87f2b8101401200e1c0028000051c3061003d0140000c01e1020246812402288014454030e08c40002126c0008801c12010010800800000a0080000000200c00200090e00000040010020014008001004000000000020e20000000002000000080000000080000080000270000000000000100000000800000010000000000000000000005060200000200000000000000000301d3f77ed77c0000000000000800007eddb0ff1fffabc0000080000000012001000000000004efffb0fff37ffffdd8ffff9001000000000000218c000132006c00000042000040000000215e00000010339000000008118800,0x218c040023ea0a2720180211c81020c5458b16200041350830334c8baf80033deb67dec6bdce1e802013c8105059e806192f0c4211e300712400000014c0400671831824437e1fffffffea7f8fffffc0720000a7e1980e080000e004001bcf3ede4de33fffffffffc7cc102503e6461c3f26d00529271006400f2094900033016c481450afffec7fbfadefffdda5fe37eae6dfeedf7fffffffffffffffffffffffffffffffffffff0060800210602800000040160181a700150005400ac00800007828136006080c0201619f91eb8849c690000bcce8440b8842a06000221702402c5779080120c210ff04c8e4631693f7f2e767f481b498e186005e8001010789a00080093cdf044cc1830002402780006002025298001a1080b412e33806074e40118411000021404293e8091a26a02f108200f640a018003eddcf0f9e8492383024401400fc7f03a00bb45040e011223dca011ca031e605028a020000020230038fc043007230420400000241012e1183020401842200407e5b7f22008244aa000e0588003800000d3040473f410042000600010200000007cfc04010202000000001290540002b606480012500256093010b8940ab4b49006008eacca90db5b4020cb0838544982d80384172698201f0101102e0b31810073726000301429a8f1c40d3cf20808104c00e10018002b01a4162180050401143bd28e8638825705010c1777c028504214900a1000004407810e0f2412c89024a6004182c8c48800320ac092d1524908038442808912806978611020009000101da1208018850085a00140d0500c01a04001513109081072001a08d050042429020114149adc224d29151002400420003501632936f40884182e500658f179ff7fff04002242a5f5affffffe8a05184fc10b21050a36608eff7fedfffff3fffffffffffffffffffffc0c000240102080b0008c6280088155208571c65c358818091803059056914104c0c0902c2d05209411a480047206b0694812b6ac1e6fc1a30c7aa05a846823440028150840090d50a040f0b2f1431560086c48027c0c8210823782002610000073f0100a140000030c808ac4206cdf602a238080041486a41902247547effa214b101a80b495b3f04a0a0c09881288b5c01660288e430a30a7f45458083d708a0a930348920a00401c4260001400680c04480462000008850000170014200012c0910000000a1bc900000c0145b409c003400001300007ffff7805840fffffe000021f00824ffff7ffffffeffffffffffffe10a0049e0000001099cc048dc00550040d8e0002c088128820000002406c7c006f181224f008000540000000108019de00000028026780a8910004f000800000227000009580000020c8331d6100134808b804230971000000014607bd02000230ced0400011900218840db,0x2000000000001000000004181000000000000000000000000000002220000000408c0000000000000280008000000000000202000000000400000000108000c00000000000000000000001200002440010200010020040000000020040000000000003800000010000000000000000000000000000000000000040000000001390c6213c582ffdd85c617cae6cecadd7fffffffffffffffffffffffffffffffffffff000000000000080000004000000000000000000000c00000007800000000000402000020000008090000000000e0000800a0200000001704000040790000000000bf048000200020000002180000008000080000000000000000000000001c004010800000000780000000000000000000000000000000000e00100011000000000003e80008000000000000060000000000200000028000000000000000007e020000000200000c0000000000000006000000000000000000000fc002002000000400000000000200810004000000000000007e0000000000000205880038000002c82b888f20428e510204c13cfff2cf7803f7b6eccdd5beffff0000000000006004848000000020811808000002010000000000000000013400049050884008008080000200800030000000000010000016000001000002000000010f00800100400000008000001a00200800148000003c100024000000001000037c0000000050000000000000080000f24004080202020001000e000110df01728108c804000780006000d3d8605beeddc0362800000000000000000002000400000000000000010000000000000000880000420000000000000040080000010020000000000000000000000000000000000000000000000000000800200000000000000000000000000000000f56fa5fdfff3ddfffffffffffffffffffc0000000000000030008000800800042000000008008000000000000000900000c0000004200000001000800002000000400000000005c0000400000080000040000000000000000000000000f0010100000c48007c000c267d0bfc03990e7fbf88ff8b73effffffc0000000000000e600801800380000004080000000002fa0041200000000000700201000080000001c00210000000020000544000000070000800004800020000044000000000080000080002000000010000010000200000400000000000004900000000003400800040000000000000000001800000000000000000000ffbc7ffff7feffffffffffffe0020001e0000000000cc000040001000000e0000400000880000000000003c000000000070000001400000000000001e00000000000380001efffbfebb33ffffddffdf58018000000000000d610000080018000000310000000000001d0220000006d048000010000040000,0xa18c4573901d7083b38e03da0f1e2cc53e7e82c6de5df494c67dde0aaf6000a488490e26a8e231058a48406ba054401b152f83e211f000d1111f9e311580600671c210264141e1000000158070000013000ce6580260b0c0640b0dc1cd17fcffdbf3feffffffffffc7841c3147e6461e0380f81f2c277c06537038c3d98033598e0d151feec6e381c4326900025a01c83519103522800000000000000000000000000000000000004fca47a610ccd7dcb06f3ff65a3da6ed2a335d3d120c700f7083419a79bbbc99c101619d900bc44606925c341c1d17264c42de0001c0480100c010002000209de000184f0c827696e790f922947446206185c8207c79d13909a08b7956c0c20012c1382813bbc070368d006012c0b36002202012e38d2728416001460000002140429000091226a02f1082000041a0180c3eddcf009c0492f830244058000c0101a00a305040ee0172bdff9f7dfffe31c783fdc3fbffffffcffcf03ffdf84ffffffbffff025f818d1542c383bf85227ef001ff81cf50fb647b1c0cc2747bc7667ffd37d470709fb171ae859b3ec3000d30803c084913322a4100000ccc67fbf11310e15b252538315072e16508ed54f287b46dc8eaefbdaa36cacf086aa3358492351220389d8140fac97211e36ee3c9f86869c1a1f27d029c87e6e4f0d0b4004c048186510112454ca0ea5054c84248c378c129e80afffff777effe8c83fff8bfe1aff8bafffffbdfc7ff1f0dbef3f6807dfdffe0708000200920fc8d50e701fb90383f2e9ffa2c01982400202009d4510dda280134ac31085819424c1da2e9ce5141ecd70094010d25f02047016424f38220787fcffc3234fad058821c0642c0b6d3c432926f60831ad7ec00ef8f9fa00800020070db10fed27ffffffc2951e40d1183dc1ef3e24ff02904a00000002000000000000000000032f12b34e5801f0806404e2649080510285710e57e5703ce3c2c05df8a60ed97423a2dc481ba5a014016400041007b0090852b6ac066a01a3f87fffbf7dfe3fbfff3c058841e90d7df8c083ff01f2cc390ea3b458807ad3d980f4030c66118040070014841000000381ab8afea110d19426227ffc0515c0b21183ec77c62d05293a57028fb7c4338c49ee7e0348c3ac362814646dc27388bcc1a037ffffcf8fff37f2fdb6fe088040102000001400200cc40000210e000884000106200500081090810000000a03a0e2200001418208400300000110000600008000027fffffe000020310804004280000001000000000000010800080106020101920048180044004018030008088120020000002400c4000ef1fffdf8df9fffebc000008108001c00200702802044089e1000400448c0000020020a18410000020c8031210c000522822c4210944200004014200a211c3ffef792eb79feeefe01008800,0x8423e00a240071f000c001d33000005d200000010838022081108403196104d0d8150986002013a810508981e4e0000c0000033800c440000000190600000003c1a2be1effffffea7f8fffffc060000083bd980c080000c02002e80300040801000000000000480004000000003c2601c001d80000040f8014007fc0006040ea400000101c2808140020203820000021000000000000000000000000000000000000000000002088500030202300000000018001001500a0400811883005002861000400403800000201e001a0c008200bc10260c1831c00600222805a5c3c07004c0310621d406020e3410849106e04456081b01a8002005e80002e8680500480093c01040c2e4300044020004060e303ed3f4c9ffddfdfed1c72d8d7b09feeb9eeffffdebfbd6c17f6e5d95fd0000000f00003e1f00000000f00000c000092008600f080101fe1840dbf001200420060820001c8387c023c04000000300300000007900000000000000000200000007000000000007e0000202e000080e3f10000000000000000000700400c00007860000000000007c0000000000000000001319000002800100018000004000800128100a908480b020000000005800000f000000200000800184160680e0100800000801c260797803e5e0c82fd6178191b0e204b7fb2fb3e7802024002b00005038037013730030080004100000888000170000007401e000745000004203000e0000108017d800000188e10ecdee60002002e1036006fc040d100050026078011021fc000200005121803404e1000e01011020010100e88122811008042000182300403810010140100000181c10001000100080004012c12080180080c452801001010005ff7fff040832423010d80000000800000f00c3c00400c05b0008001002000c2000000000000000000000000d480080200000800b0018600100040000c000120981081803000050012000005923b3c45a5febee9b7ff860e80060038000001800041c008000400201c00000001003860000000000700006001046f040000201052000020000f000e0000070006008000000000c040000006c000001d80000180006000060100001c000140008183000118000000001fc373c53c817e98a800c0060032600000000300000c00d020100002000088a69808000420000426448400000004300100810440002001480000000180000400c400400810000086000200091ffff7804240000000000001c00021000100000800000000000000000000400418000008000800c040100000c0000df3f77ed77c00000000060008300000020020600000000000000001800100700000060017000000001004000002000000010000000000030000820130117c53bdef68ac0000000040700041c00108001006011000289940db,0x5e73bb186c74cfffde827ea67df204cfa40a63bffffffffffffb7df441fbfdcb77b771615f30443efdb5dfcf5f7bfe261ad0f3bdee0cc70e0bfffffeeb66f9f99e3eec5e5001a1fffffffffffffffffefff35dddc0e647b79afdf7db3408138005be1dc7ffffffffffffe3cfb999f9fddcfbee38fb27f3f9f8df577cef83fda635bb15b8b802e28d600a6900227a39e835193135229fffffffffffffffffffffffffffffffffffffb23d3d09ef3fd7dceffffff9eeda597bebff02e2f5660fcdfa8fb6959ffdf7a3c4fe9e636efc7650fb67cff7f6349954f4e301bffc7f6bafa307ff9f9bfdefc2120f87d8d47e9793fff3e7e66bea7bcd1e7bbfafdf8f4146f60f78d7b27f6dfbbf5185fffb6ff9ff8b3f1c9c4048a17a00a0140020b5212f472000c6007ffffffffffffffffffffffcef7dff79bedc3603c12270f7e17bf327df4dbf35ff3f06efc1f4ebe240f1e3af7d0001048000e00406080204000202300380c04307d2304207fffffdb87e7efe3e3e0a407fddbb2fbfbffefdd18c9fdd040efc03edfbbbbff01594137fd6b01022879b2083000d3087ffc84913322a417ffffee7680e0ecd8f0a3262dac7cfaf044f82f6bf5fbdf6f4d57715114250d8713813072c403b65cfed6ffebfdef345768fee1cf391d9702b6ee0a092084086893ac413df94808d7c0081fdfcbffd7fffbbbc6fc9eac8ddbfbecffffd052511641812fcffc9802ae32d58b900e20465fd13fa73312ce97fc875646f2def1b99120038855df300eb93f0072e98dd2c279fa611223fc9d38ef220fdeecb13c4efad06a9a3e85d0621a476fe50fe6bfeb2fa0edd40ff989e4c7dcb86803203ccca152ff67cc7f1bdfb7d8239c57d1097f8a18212ff08607203fffffdff0e0ce60109ffffffc3f6af1b76e273a3f1055e0ca0a000802000c23fffffffffffffffffffcd0e414b127de0f4f1b781d0b877fead97a8e7ba0582fe21c2dbda2071b6386cb1d6400201700809000c07ffbed324fbeb42d4953efb03a420f80005800002345ffc3ff74f816f29a073f3f7bfb4c3ac009d607a7ffb6110002f780104010004077f0748e15fffffc77d075615e8fe1ebd01c0128e6ea3bc9e61c038839f5f8ce8c90ef44483afdf3b431800b821000b1c0800516378c1d5c3b9bb836003c700041b313419bf55fbfe315967f6bff95f73bb59bb4bffff77abcffead7eb9bffed2f6a7ffffff5e5b61f9ff3bebac9763ffdb79ffecfff681ffffffa5bf07ffffffffde5ef7da004180000801fffffffffffffef5ffb61ae7fffef6e337b763bfaaffbf6f1cf20000010001ffffffdbfb7837c1ce000041000000403ffffffef7feee3edf89fd7fdbbbe264000043004040000227020bf6a6fffffdf37cde3961ffcbee008c00208343ffffffebdf9c3f840001041c2110011801d6e6ffff,0x7ffffeefdd83b5586d1d8d7db2ec2b3ac185bc5921a20a630184837efe1bfe769cd8af87e2de5abb57ec37a4afa616c963ff745ffffdc77f6ea061cffe279bffeffdf4b9b5fe5e00000000000000002d8dffbb22271ff17fbaf61a1ef9e420413a41e238000000000033fffaea7fbfe3e15d16e7d6588fffafa0efab361c0efbdbf66ae156c411108c7014ffdd85c617cae6cecadd60000000000000000000000000000000000000fdd772bbffc328014f90800fb467fe96c4cc679fe53a37f28f74df26e6404b2e0effffdcff17bab93dfdb3c8234bee1b381dbfdfff9db4f0ef7ba8e6f7fedf3def70fb13389d894c080d18999f1e0d77fff4779123969ec17ffff72ee58322ffe18e5ed7ec941e0ff9d27fff129012001a0eebffdf4aded0b8dfff39ff800000000000000000000003ffffff8fff7cce77ffdfbff07fff651feffbffebff43b9fc661f5fb03f17fcdd82ca609b60310e3978823c03fffdfdcffc7f3fbcf82dcfbdf80000ffe7ffd1ebfdfdbdc7faffc5dfc00001128f77fb261bf139ff9604ddc00d22406400090d638c78601f7cfff2cf780037b6eccdd5be8000f21a8ff5ffd4bffea9dffffffadfffb6fd7f5220463943b03ffffefffb4e8ff7efbddffdfffff27fd786403735be0f3dffff1d6202884411070d6175bf7976c53bec206b7f7283ff7faeff6db8834554cfb306bc072ec44376179288006e9800e103000207c41c500744ff1dfb9a02ec058cced31680378a9b96d371f7260d20c608220437106c0878d10722d3d86059eeddc0362f9ffffbc5f7fcbfb1f7e5bfebfee5ffffeff1be012beeff7fb5de7e5d8ffafd588fefebfebffdfe3e36e7feaffeebf3ff3f4a5cedffee7fff73be44feff67ffedfc00000fbf7cd3dca0a60000003f5efeff03f6c47faffab8715009053fdfff3dc00000000000000000003fff0cfffbfdeff4f3ff5ffe32ffebff9ffffb1f72dd65ff7e77ce7ffe9744fbb7c8edc40287f7f6fff3f80079f54ff97fd3ffffff1dbffed337ae0028669dcba00ffeafd3a3fffe7ffffcc040c3fe7b9f7387bfd02c8e2d9800003ec26e1ffbf880f8b71ea000003f279ff9fffb3361ffee78ed77bfff97fffbe67fffe1807e3c7c1e5d1ffee4e0ffe5e9e004c6fff4e3f7ffbfbf1ffb761d82fcd48c801888b8a0cecbe65f55ffffffdbeff7bff97fb7fb7bbdef1fffffafdfee9d7eafbf7fd3fffffffffffec1f7dbff7fffa5d7ffffcbfbfffffffffe00007fad98180001fffffe8effda00027ffff7fe0000000000001ff5fff67fe9fdfffe75f7ffbffffaffffa77df6203ffefffffffffffffd3dffd73f81220a20efffbfffffff7fffff62dfffbafffffd87edeb10000c140cbffffdd8fdf46eaefffffffffdcf4ef5feda5c8843ffdf7cbdffffbfffbfa6ceeac02208e11687fee7ffdf7b3724,0xde73ba084e0885584c600c2430e1d00a9a70201921a20a6301800175401ffc42149021194211e17a55a617940f22171086d0781dee0eff8e9aa061ceeabe9df98e3ce7181a000000000000000000002c8df3190018064937dff4123a3213cc3ec0000000000000000033e3caac19b9e1c2590720d28083f9a880472826600ca211b280a611390c621385820000000000000000000000000000000000000000000000000000000000b015b04def0300225f908009a5425812d0cc9a82efa3c7c08a04964c8642437235fe9e406e143316396583c02a8088b03301419ffc1d20a0b383a88693fccf0002808334131ce120080100800b0b89451e7037c103e62078760f7006a803b0fba12024d7e804180f8d129c9cad274c85e5510000000000000000000000000000000000000000000000ef7dff09be5f078bc10230f8617b69c7cf49bf21ff8340ec58144bad8019e08d00359e601fce11c28175c1f8000000000000000000000000000000fda07e50ea3c3c48787add810f80400010a1049b04e0003a038400998002c82b888020428c510004c00000000000000000000000000000f30218040ee6cf0b6442dac7ca8f0406807612800430489ab71510425469013003450c423b65c26d478700163904864dee1c110c2407908018520c8200000000000000000000000001acfc2dba0345108c2330a9300c840246179072da8003e70c00003478110082a0020000000000000000000000000000000601611340e0df01728008c804000780006000000000000000000003eef224c7e6c8538ae7b746bda2f25d0631aa370084ef6b7ef8db8f7f30fa9a393c6ddf87c030020d030d2ea67dd3fdbd3bc8212bc56c909774e03913ff9060600000000dbf8d20c55e500000000357ae1b8aeb4823a10019820f56fa40000000000000000000000000000d0eb24b167ff0fffdb721d17577eaadf7a8e35a88a064214353eba070de8368f9e15239fc0800000000000038d994fd6b6ed4953e1943a50c3051fa57996000000c3ea763dd6f282073f0c80088c2286011183a502810c267d087c03990e000000000000000000007a5675015ec3280bd104700062ea3d49e65d9b88381200d2b4aef56a482b4c03b590e1f43180000000000112398c55c21c4b8a8137c207743440000001ffffbfe317d77feffffdf3bbfddf95b1fff77fbefefcfffe9ff7efef6a7ffffff5f6569ddffbbebf6bf63ffef7dffecfff68000007ff7d8e00001ffffdf2ff7ffffbc000000000000000000001effffbf9af1fdfef7693fb723bfafffbf379efbdfc0000001ffffffdbf9ba37e90e7eddb4df1000003fffff7ef7fe731edfccfd7fd9c3f070efffb0ebb300000000000067f7fffffdf37eee886bfeee4d773000000001ffffbfeb9fc50e913fdcf302c868000001f6623724,0x0,0x0,0x0,0x0],
[0x10400200000022cc0a58b470001020000fc7b7000000000000002c0000000008000004000001020001800000000000000000000300000000000000002400000000000000000001fc0000000000028000000002000050000000a00002810000000c1100000000000040000400002261000400000000000000000011408a80060000001e3001180040000000000dc00000050000000000000000000000e3f40e3f000000820000000042000002000000000000140000000000000980080000000004000000000004041000080000020000014e020000040030000000000100020800015000804e01e1fe29266260000000000000000000051060000000000000000005180000300008000010000000000000000000000000000000000018e0312068104001046e0490050000000000000000000000000001002200000001000000c008000002240c003200c000000800000040000c204001000480010020400000f900a07060020000048000000400000180000000600800000051c0e89880000003c7000800001000000018790c18000020000001000000dd03e8000000000040000010220001080000000000000000000200005400000000000011000010041c00000000000000000001085cc181133dbf86773a7adf375429e8ffee4f2d8b480cd78c1800000000000080000000002c8c088000037938d257ffc18f16f1bc387ee9e755ffd00e20465fd10fab3712ce97d8a776460200e00011b20fe8d2ad737fa6fc87bff9fbf2c2797a411221fc9d0000002002002200508010000a021002000011200100080000000000008000080c00000000010c04448f000000000000018081000000000000200060000000002000002300a4000008000040003000000000000020000040048800002c2000401c1000204201080019c0bc000480000000000000000008080000000000000008a2820000000000000000400004000001000000001b20500026000004000000000008420090000000062003f90000342000000800000000180000810f006c000520c10000008010011e202000088000e3cf010c00100020000000200008012984000000040000000000000000800140482a481320218e0b4ed3acb72896730000000100180b0d7ec82dc88b8b1f13099b655fbfe004847d61c991521bb1988400bea57228fee8534a19e6e90c2136faeb51c4101909003eba490235b486987000080000000ff25800000028ba8800a00000001000000060000000000a17cd55b3402a1fdcee6413400001a0a80000000000000000015574d5150b12006800180000101000000555c7524915460101d09000000080a8900000100114000000000a464a27ffbe5f378cc0840f28a0a8b6442309612b19325228a00080400230ce9179601190004400000,0x250180048008508489e0c4020000000000000100000f40000000424001374001490210140000030580007040f02100002d06004ce08430800000200002698000000000000000000000000020068200c8de00800000040138000004000000038000002016010870900004300000919a100480400900000000000000000803008000000000000000003800000000400000026d002002020028a6a1e484c87ffc07d4148d04000080bb0153001ef03005040000180a4425812800c02008020020000000000824042a200761e406a002000314001800000890000000000a00100a00000000000000000000000000000000009000080090a09441c70350001800040240c20068002009981000057c804180f89020c8c52d8b31a1aaeb412e3bd27274f6015c611200021484293e8991a26a02cee64fe09bc581600000020e00020000683091200ee02004040000a000000008d30ca619f6031ee397e8a3c0000020230038fc04307f2304204000081007800a01028000070dd8106000018105100130000003003843899800d3754776edfbd73ae786b3e43000d3087ffc84913322a400a44620008000e000c2083420047800c0004003202020410541002000000000010231234a000304580600386021630042628000000000000000400000000000000000000070000000406018cfc0db00104108c2348a80008001eee000000000000000000640000006108000000000000000000400000000240080000000013220000000001000001803004000000000000020000000000000000c104000380e70000000200000401a0000000ee021c80800c1800f01018084148000040020082042c045403f0000000000000000080000000000000600000000001150800000040020bc08200001800c04000000000000000a0018a1b2800438c00df0e020221400d0e004b12784080f00001d03047c02980000000000000014253800060060068a0800dc2c2ca5a09419a4dfa38d100f000000000100003000020ae05a8669c3440003c000180080000520000062402000000203a53ac002d982f303ec26e1804077f0748a142056907000000158000003803000046220300182180208300038040810c000000000200002000080000000c001800020080000001000000000300040800040000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000040000000000100000000000000004000000400000000470048000000000000000000000000000000ea12408a22c0881288200000000000000010c01224e20e0005400000000000000208000fd7fd997e06410004e144c80000227020800000000000000000000000080008000000108000000000000000000000004000000000000208000,0x482020000420000000000002112000000000000040000021008000104000000200000000020000000120000000200600000011190004840602a461caea0001f98e3ce41811c1e1801f60d78079100000000100180000002400f4121a302c33c125be1dc0010000203e22a0403000a000c0110000400063f9a880472826000ca211b200a016c6939dec7a1c00227a39e8351921352298040000002010010000040282200180891400000040080000d000001e8001020000002a000080300000007000100000390000000000200020800008010074e20000040000000a080c2800a00000800000000062400000001000000001000002004001020800a0820200000000000036c00000120000802001c00000101010000000600000000000000018000000000040000000816c002001100280000001000000000001201001244120004400800001110000000040000001000000000000000000000000000000000000040000000001000020f8895480020000040400000a000009802380000000084000000000000000000000000010000000000000000020c0830800000200000001002390c200000050020000200000000300020040115410000000050008001288c008010000000b20420d4400848000000002220400000000080840000008000000000005000000000000000000000d4060020000000000040100010000000000000006908008000000000000000000000003000000000000000000050060000000000000d420000010000000004000000800000020000000002028400000000000008100480100000020a84000200210000004400008040000800200220088000000000840008a62048201c0000000200000103f080061ebda2dc0000008c421ad80001040048e03102001a3a100180470a905202000c22000000900200c2c4214000101008000202000460000080000000400240244004600000802201a0028001152000401200012000400000200000023025405220920000010000000000000000400040001250820215004300000a0000900000001210000004000040000086000000650010284000005000041401805000000000000000200001800a5140ca8400000000000480941000000000010000000402008404400020a000005000000020000000900000031112020a3604a120040310bb41520894000084a1821104234a490514a420240496f3800000740a4831078ecff76a450b800803f0001a174575e04f7da0042800019010200120000520220a48218420030102203b72ba5a0711e0314500000021000a8b2ae8b4818314012000000000000802aa38a5a66aa020e42800000000000000000800000010004400043820480041800040221210c41640008000108414e6c9ac915842780000000102000000000d2021d24,0x1100000044000000000000070960a00a420100000000000000000000000000000200000000000000000000010000000000000000000000000000000000000000000000000008100040000000100000000000000000000000000000000801000020060100808800004000114200000003f9a880472826000caa11b200a01ec6939dec7a1c00227a39e835192135220000000000000000000000040000000000000000000000000000000000800000000000000000020000000000000000000101000000000000008000000002000200000000000000000028000000008090000900024002000000001fc00000260000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000016c000000000050000000000000000000000000054000200000002010010080800000000000020000000000000000040000000400000000000000000000000008200600000400000800000000000000000380000000000000000003840099800d37547774dfad73ae786b3e43000d3087fd484913322a400000000000000000000803004000400104000000000400000000000400020008c0000100a4000000000400000400010000200000000000000008000000000000000000000000000000000000000000006000000000000000040028000000000000000000800000000008000000000000000000000000000000080000000000000320d68c2ad7377a6f887ad197232c2797a411221fc9d000120000000000000000000000c000000000040000000000100a00050000000000008000002000000000000228c2013501400000c00400001000000000000000000008000a00000000000000104012000002020023a100180070a905202000c220000000000000000000000000000000200000030000000000840020000a4000042100000000000000000040400000000000000000000000000009000000000120000010000000000000000000030000000000000000300040200001003a5028002d982f603ec26e180407790748a14000000004000000000018810040004000000084004000000010040801000000000008004020000000000000000010000001400002080000000000000800000000000000100000000000001000000000800000000000080010010002000010500000020000000000000000000100000060000000100000040001a00000000037da0042000008000000000000000200000208000000002200000a0000000001040000000010000010000000080000120000000000000000000000000002044000fd7fd983e06010004c144c80000221020800000000000000022020000104000000000800000800000004240000000010000000000000000000,0x5c23a208002000480400202010e0000aa58b60100102042100fb7550400888400000c00000104088158410800000200000000019200044060800001e6800000000000000000000801f60c200010820a001121100000e01341af4321a302c33c125be1dc0701080093902a04a2010a0000008002040009000000000000000000000000008a0000000008003000084000000200002001824028a623e584d8710047b4348d0c081eff000000808000000006f8000080000000040c00000450205c08a04960404000000048880000434121108240000c00080102001219f5c180100a303a80603fcc60000018110101c9f0000016600000000010200020182060004520350000001206a200004802000000000101010000000000000000000000000000004000e2000020880001090004900000119000002040003c1021011601b61034c40bd010010006c001441800011e08d00ca619f6031ee397c8a3c0000020230038fc04307b230520600007c8002504a241408400a00000000201e10800488000000098800380000700000000b000000000000c18020c283000290020000003e8a45000000000084830080008a000a82000280040002001000817511104040c01110103108004b20420940000200000030842204000000000002000000000000000000010700000000060020002000020100000000000004011c8017938d247f9c18f17f37c387ee9c75574500e20465fd10faf3712ce97d8a77646201050002000000000500008000000400009c0000000200000000038ee02004e2ca1004008106a9a0005d02200030000000696220500240080a8880042c0384800000ccc80102a0000000887a0800290568101760a00012c00000000bd227cca00400c421ad8608008144ae001020000000040000800020438a1c2801438e0de83e8e2e635fc00040000005805401b4000080b02a001788c7100008680000004a20009000001100000000000002008037fe020204096242d4952c1800a00028ae05a8669c347f9c02a4420167282020e0c407a48000001006c003d60000000018010000e20a60068806103ff569c02107500028720204018010180ca094024000180085078860c002540000004309031000082000000c001821211840040181b097cc83df88bcb1d13499a80000002111200023604a020040310b14152009400000480820100034a480014a400060496f3800000740a4021078e89f768450a000001800001174575c04c000000400000100020002007057e000a40010400030000003b721a580711e0210500000020004a8a2ae8b401031410c81224f20e000542aa38a5a66a8002a82810000001c00090000830001410000460044000480041800000000010c00c20084000101094e649ac91500028000230ced169601190000020000,0x4000000009e000201022cc0000000000000f000fc0000000000000000020000000000000800400000100000180010000004000000040220000001f98e3ce41a51c1e1000000158270601f00000000080020000000000040050000380a00022100000700c000000010000004c000000002266000400000000080300000011400000060000301e000110004000006d000dca00000500800000000efc00080200f3f48100b000040200000d054001e01a0020000002a0140003000000070980080003800804000002000004040000000740020010414e000000044020000000000000020806014000804e000002392000000004000000800a0000051000008000036c2001012518057cb05d88f89030c8c52d8b37a1aaeb412e3bd273f4f6011c791431225c14693e86ffb36a2ac000001000000100000200000000002000000001001000c000000002240c001203c000000800000000200c200001000480410020400410f8020df890000000000000000000000180180000000500000451c0e80000000003c0000800000001000018790000000000008000000000dd001002200c000000050002000200000000000000000015010001404000008001200000b00000001800000000000808000000003cc181133dbf86f75e7adf37d429e8ffee4f6d8b480cd7cc1800000000d40080200004802c8c008000120000001006000068048080000630008b800000000000300000000000240000001200a012118002801d02000019070012e084000000800000020000000000228000020010824000000090020000100a8500080000000000040000004c00000020042c00000f000000000000200049200000000000200060000080063e00800300040080080400003c300000001000003800000004c00008280000301c0000000170000019c00000109008000002000400000080000000000200004820200000800001a00286ca0920dc6c3fa5a19411fc80100006000000000000200000420010000000062000000000000000000800010000000008810e8200000012d100000000004110000000000004e000294000000020001000000020002804000000000000000200000800000000482a480320008e0b4cd3adb728967400000000000000240200400000002200000010000000000002080000000000000002000008000000002000000400010000000020000000000000000000080000004000020000c8080230000020000020000000001800010470000100400a00020008000020000100000000000200ea12408a22c088128920000000008000000010000000100008040000000000200000000000000000a8400000000100000040000a3820000000000040001000040208b684230965200000000008001040000000021000000010020aa00,0xa3dddffffbdffff6fb61df99ef9dd33f5a74b8efbefd3bde03048aafbfff77bffffd3ffffdefff75e27bbf7fffcfd9ffe7ffeee6fffbbbf9fffbfdc197fffe0671c31be5ae3e1e7fe09f3dfdf687c01ffeedfee7ffd7ffcbff0bcda5cad3cc06d041e0178eef79d638ec5f3547ef5fbb3fe6bfffbdd9ac06177fb8d7d97ff355ee4ceb5741390c62100400ffcc01c217cac01ec801c7fbfdaff5d7efbefb11fb807cdf304036080dffffb7d7ffff3fab9fe37e5ffdffffff973ebffd8afdfcff15676d7fffceff7fbff77fdffbcb2daef7df7d8f3ddf7eebcb1fdff557b2d45f5fffff7fefffdf7f9daafff7fb0fe1e01c6c99d9ffffbffefdf7fd5e7df9aef9fff7ffffc97cdfe7cfae7f2814fa677076ece363ad274ca5e5514bed1c42d8c8b09fea38609cedf9767a93ef091ea6fd2ffffffefffffffffffeddefee9aa49cddbbbf6fefeeeef3bf7febbf5dbf3efc52f3359e601fce11c2837501fbffedfd87f8603db8f84cc02dd5d8f9835ff9afb5d3ebf7bff5ffe7fe7fdc79ef2ffb77fae3f176747bff664382c82b888a20428c500004003cdf304c7002a7b4ecc0058175bbff7ffffbff2b7cd55cff257fb57cfbfd7ffffebbefcfebfa8aeae7bdad372ee4eece53be34dfbdf2bfff7b7ffeffef5a11e3eecc2407908018520c8abd6170011b08264b7f3287387ffffffff2ff97fdffffb7fd373b72ef57c86c72da8003e70880043478110182a002ff1dfb9a02ef054c8ed3168275809b9edff1fedce4df01721108c804103780006040d3d8685beedde0362c710ddddb1d35cffaf77ef9565f16a2dddffec957afff169defa5fdbab7f5777f3bd37c797f8f3f33370efd5dd73dff7585f3efd63a93efe88d5ff9ed3ff7ff9c142dd00355bbf73b5e1279f4ec3ea951feedddfcdc5efbe7b70f56581c55e0141ebf71f203c371d000e03ffeb6ff7ffa5f8bfe08ffff774fd57be85718e5bb7591defff7b5dfe56fdf934e2fb2393c25a5e4be640000fdfd9bf694bd2b6ad1e6df5bdfc651fa579901cb8063fd58bdfe98d75fdf0f3bce5b3fd7ef06d905af80f3c267d097c0398005f1988670b140800a863fdaf8edffd68de57afc3fed27b35f6b79bfbfe7ff5aeb731736fdabfb7d5b36c4bcc71f4b12c524897680cedee7beabfe7d45281378217743460ecf6656ffffffceeedfdf5c9fb5edffbfcef44beadf76bffff7b5e7deefbdcb4b6faeb5bdfd9fb690c7fffff8bf5b7cef871300895baf4b7f7fc1fffe4c8ba8a1fb0825ffb8ffffe6b9fdffedfb8f0c9ddf5b7de7bdffcfefddfc48d45a5f8040d8e30dd3f77cc769574d5174b7e7cebee07eddb0de1fff2b955c75a59955fdf13d7e028026701512efff32eba23efff99efd13fdfb7ffbe7fffbfddedef3beb9749bbdce61e4b1936536ea7bd87bffdcf306c869fee6fe299d40ff,0xb58e45f7b3ff7aa7b363f3bfce5dd7f55a7fdbe6de5d459c7e0fffcbbfe48bfdeb6f5efebdffbf4fa6dfe8fbf0fdeffffd2f8fe211f338f1f55f9c1515d9660671c31be5ee3fffffffffea7f8fbfefb3721ee7ffffd1bec8650beda5cad3cc06dffffff6fffffaff07cd1cbfcff6465e3fa6f9df2dff4c06577fb8d7d97fc355ee4cff57e9396c62100461fffffffffffff9efff3f7fdfff759fe9b7f37c0e3fbfbfb7e1bfff17f64feacfd610fc6fbb90657ed659bda7ed5df2bd7f4fdff93faffbeb7b7997bc5dbb09e19f95ff5ffec6bafe1bddff76ffeb1ede60a3e3dfff5cfc57796c0330ffbdbf7cefeb6366e3f7ee9f5ff4f5f6bae187ca7ffc7dafbf89f08ff94bbdff047caffb2817faa7f076ece363ad274cc5e5517fffffffffe7fffffbfe71ffffdebfbc6c17f0e5915f93108200f641a3e9fc3edfcf1fdb8edfd830f640de10fcff13bfffb4ddffee1f72c7359e609fce11c6817503ffffffffffffffffffffbff3eff327762a7f85ff17ebd3ffbf85227ef07fffe7ef3effe4bae7ffc67c7bc7665f92c8ab889120528c50879401bffffffffffd7ffffff3ffceffdc0dbdf7fff1bff0df7c9def387ff0fff9ff89ecedfbcfaf6ab8fff7ffedf77eccfcca7fbe049a3d92b879fde9cffbd9d011e3eecc2407988e58520c83fffffffffffbf9fffffffbf9fe5303d243bcbaef73dcbf553ff3fff198e86c72db8063e70a10e83c7811628aa8bbfffffffffffcffbffffffffdbff7fff8fe9cecdce4df29734428c8858047852e689dfffff7fdffffdfffffffffdd369bffdc7e18daff7e5dbefedbfe5ecfffff115de14f7ff3e3f70fe7e377be37fdff9d3df3fd1bd3fba3bc0e40c4b76dfe3fffff7fddfffbefc0ff9f9e37f7d7fee0b7ff3b5e13fffd3cfdfb71e4ff1fbf5c5effe7bb8f56589ffffdde7ffcffffecf5fffe7fb7f2f1f7b4ed879f5f0ff9fe2fcf383fd67bffdffdbf779bdebdac7ddf87f9f7974e3db23d3d17ffedff7a4fffc72ebf0fdcbdabfacdf6dc7bffce51fa579903ffdffbc3f8bc7ed2f7df8caffff97ffd57efeef9c5ac53d2d267d0cfc13d8107fffff9ffffb3dffd7bf8fefabfea3fffffc2ffffffb9ddfcffe59e7fc77c5efcf3d7bff3ebfb7d5b3dc4bed71f4333ffeff7ffe78fddf73fbbfe7c472833792277474c3ffbffe0aa0401cea698094006a0cc44a646b4e0008854301172815640812d0948000000a1be9e2600c4145b689c003486001300095bff67805a66fffefc000021f10825ffb97fffeefaffffedffbf7b610a0049e51e0201099ec848d440550040d8e30dd3fffdefea0000002406c7c83ee07eddb1de1fffffc000008108019dc12077028026681797efff31eba27fffffb9ff7819590000020c8331f79e0135137417fffef6b600004014607bf17fffdcf312e969ffffff299d67db,0xa18c45f7b3df7aa6b3fdd3d9ce1ffb357ff49ce69e5d819c82748a8bbfe403bdeb6d9efebfefbfc5aa5ba87bf0cdc9ffe52f8ee211f338f1f55b9e2115d9660671c31be7affe1e7fe09f287d86c7d053720ce6e7fff9bec8650bcde5cffffffff041e01e8eef7cd6c0cc1c3557e6461a3fa6b9df2dd91c06177fb8d7d9ffc35dee4deb5f47ff9fffffff9effcc01c217cac60ec8c147dbfd2595c1a7b278e03bc03c972e0036e0044fea87f610fcafefb0697f765bbda7ed3533fd7d1addfa3f456369fb79a6bcddfb0161bf91cb8dafc69a7c2b1ddf77ebcffefe6003a2d45f5cfc57796c03107fddea7ce7ef8378fc147cf979f4f5b6bae18fc85e7c79feb989f08ff95d3cdf044cfe7b2814fb277076ede363ffffff9fffffcbed1c42d8d0b09fee39ee9cedd8363900070604c85d43108200f641a3e9fc3efdcf0e9e849cf830b640ce00ecf3133febb45fbf2e1c52cbffffff7ffffffbfdfffdfbffedfd87f8603db8f80ccc3dd90070025f81af15c3c3f7bf852266f07fdc61ef6efb64bbfbf147f47bc76663efff7fffe4ffefffff786ffe7cdf304c700027b4eccc05b075980d3df7fbf12b70f5df9d35b83570fbf97f89eda9ebcfbb6fc8eaefbdaf37aec7ecfad3ffc49a3d92b8797969cefbc97011e3eefffffff7f1bffffff6bd6170011b0c204b7f32833e7e5303d246bc92ed73dcf757f73372e130c86ffffeff9ffffd6f13f7ffff9cf7f746ff1dfb9a02ec050c8ed3168035889b99de92ecffffffd7feaadfff7e6f8ffad1f722d3d86059eeddc0362c710ddf121935ec7b105af9565d17a2f9de5fc957af1194814f25f1a2bf056763b39234797fcdfd3335ead159833c0e4284b37dd63a93ef688f5ffded00f79f9ddc25f80240f3f73bfffe79f62f3ca951e4ed1dbc5c5efbe7f37fffff7c55e2359ebc71f210c971d180a832f0beb46d821f0b0e08fe2f47881552685718e5fb7d91debda435df8d69d7934e2dbffbfecda5f6bee1b000c52cdb0694bd2b6ac1e6fc5bdfc7fffffffffdcba063c158bc7e90d75f8c0f3bc85b3d57ff06df05ac04deefffffa7fefbfefdf1988070b10ca0080238daf8adea168de542fc3fed61915c6b619e3fc77c7ae8731736f1abfb7d5b34c4bce7fff7dec534817698aedce73eabfe7e457fdffefcfffbf5cecb6640aa0401cea698094006a0cc44a646b440008854301172814640812d0958000000a1bc9e2600c4145b689c003486001300097fafd3005a40ffff4e000021f10825fffe7ffff7bcfdfffffbcf88010a0049e51c0201099cc848dc40550040d8e30dfff77ed77c0000002406c7c83ef1fffffeffffff2b8000008108019dc12076028026641d1afffffcffffbefff9d8fd9419590000020c8331d69e013411ff73bdcf68ac00004014607bd07bffffffebdefffee6fefb9dd8db,0x5e73ba084c0085484c000c2430e0000a8000201921a20a6301800174401bfc40149021014210403a558417800f22160002d0701dee0c470e0aa061ce682699f98e3ce41810000000000000000000002c8df21900000641139af4121a3000000000000000000000000013e3caa819b9e1c0480620d20083f9a880472826000ca211b200a0100000000000000000000000000000000000000000000000000000000000000000000000b0153009ef0300004f908008a4425812c0cc0202e52207c08a0496048640432204fe9e406e143210396483c0020088103001019ffc1d20a0a303a88693fccf0002008310101c810008010080090a09051e7037810386004076077006a00120eba10004d7e804180f89121c9c0000000000000000000000000000000000000000000000000000000000ef7dff09be5c0603c10230f0617b6105cf49af21ff0300ac40144ba00011e08d000000000000000000000000000000000000000000000000000000fda07e50ea3c3c08407add810f8000001081049b0400003803840099800000000000000000000000000000000000000000000000000000620008040ec48f0a2042dac7ca8f04068036020004304090371510425048013003050c403b65c26d438600063104060dee1c1100000000000000000000000000000000000000000001acfc2db80345108c2300a8000c8402461790000000000000000000000000000000000000000000000000000000000000020101020000000000000000000000000000000000000000000000038ef220c5e6c81380e7a506a9a2e05d0621a0360000ee6b7eb0da0e5d00fa98180c6dcb868030020c02052ea67cc1f1bd3b480029c56c109770a00012ff0060600000000dbf0c00c400000000000356ae1b02e24023a100180000000000000000000000000000000000000d0e004b127de0f4f1b701d03077eaad97a8e31a008064204253ca2070960068b1c04000000000000000000038d104f96b42d4953e1903a40030000000000000000c3ea743816f282073f0c00080c2280011003a50280000000000000000000000000000000000000725075015e83200bd004000062ea3949e61c0388381000c28480e540482a4c03b41080000000000000000112318c1540180b8800000000000000000001f55fbfe315967f6bff95f33bb59b94b1fff77abcfee8d7ea9bf7ed2f6a7ffffff5e4161d9ff3beba49763ffcb79ffecfff68000007fa598000001ffffde0ef7da0000000000000000000000001ef5ffb61ae1fdfef66137b723bfaaffbf271cf20000000001ffffffdbf93837c10e000000000000003fffff7ef7fe621edf88fd7fd983e060000000000000000000000066a6fffffdf37cce0861feca4c000000000001ffffbfeb9f840e80000000000000000001d6603700,0x100000000000000000000000000000000000000000000000020000000000000000002000040000000000000000000080000000000082000000000000000000000000000000000000000001000000000024000000000000000000000000000000000030000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000800000000000000000000000000000000000000000000100002000000000000000000000000000000000000000000000000000000000000000020000400000000000000000000800000002001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200001000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009002000000000000000000000000000000401000002000000000000000000000000000000000000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004006011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004420024,0x0,0x0],
[0x1000100000000400680000400000002080180000000480e00010ca000410200000001017e880002000040000c000a00000801300284000e200000000000000000001000000040020000000011d000002c00020000000000000000000010040000800003ae800000000000000100001110000002000002000001000000200000000000000020000040000020000000122000000000000020000000000000031c080140983a0070862000308c9002441003e00c000220000000600000000000190008002804e0400000012100000400010000002a8008000800000800004c4000810000000000000480000000000000062c0006d00010000080e004000000800000000100480000000000000000000000000000000000000000000000008000201000021000284c009183680ac810800000000060100000000000b61000000000000000040000610100000008010000000000000000200000000000100000088000000104000008100180000066cbd090000000000010020000230e3a200000400800800000008000002000000020001200000110000004110001220c004239003400a600000005456da6fda9f645ec2c0300180160000245001706040084020021e643b65d27d4c600014036e075833e7eec00000080e4802008800000000000107000800040040400000000c0080004000000018940246586c00010060800290ec080000630808b80000000000030040040000024100026c0c60120800002801552000818070052e08dc0000080240002000045219b8d15f118000e7009983821463cd8004795208ee6e1e818c6c1c000000200d43c9a0300d000000056c0efc03f00005504051b5030884293400180023000000080047153804000002000040d61c00000000b0000000000000000000000040200000000102000063a43f2e00db12f86680f000c9d03077c0a997a082800b5010dd4e778600000014000000a0000000000000000802b8d104f00b0000000000007a1000000000010001402d7c0c0980000000000020084be9778007c00000a800000000008000000004000172c00180082b0f171f10bdb83201fd404000063eb701be61806cabc1005c28401c115b7d5b74cdfdc7000a3000000c30004d7603c000ce7d4d0020010300044a22042009aa040171353029e366cada44c4731b3415a8d960017acb4861116e3ca490514ae334ec4f6fb8145b2fcca4b71478fcff768a014000d258dff40d74577f35f7da26aab732462851adcdc20a52832aa48bd852003111ac8bff23a5e50ea12408a291e76c846aa8b2aeaf48db61690c2a99a01a9002082aa38a5b6eaa1b8c82e64940919340446abb2203aa10c8518119518b5d80041a0c8632d62f0d6444640ebdc641654e6c9add75cd96119b9c62162948208201de32376e,0x218c0420014032223f4182110c15033308300000002100100000000a0ff40325eb600e5e99cb1800201300118041cb92a52f1c42116320e0f0402000147843708a386c180236064ac09600780685800076400085d00086040070121a300348040000e4048ee578c400101025efe646187d2191c42ad804b80080470826000ca01190002001300840100400db80018211cac904800002987c0501c1a5a27910190028820000040000044080d610f02ca310001a0601c1a700151cbcd8080059878a07f72660043f7d3b01619f91cb2daec581180b201d961842150e3f5d380027a300100f8105ca54800097d1901c810010e581509401b682618600de77f1aeb9cf8471ffc938436b690c7da834fa277076fcb353890648e184004ac41002d8c80095603000000000020000000000000003108201f46fbec9fc7eddcf0e9bf49cdcf90c0f45bee811af7418ebc8161fe052c32182409ecc01468024020653c518025040201090488000000000b247012ff98342f6ffbcf7c376fc0041ffadcf1c1cc3e17a747bc7664382c0ab081920520440879401b8de20486002a6a0cc4005017198012c3510800933de2889251025609ba13d0840a86be1eb3a88aa6609000007b48f894198049a2d82a0017149fc914805841811040407100000500800b44140010b08004945328320061001800ab252797c1fa75d05230001108310505a0002630800003448110082a000cc1de31002480404821114803484980000000880004b00020008000410050000400043d040012259c03628000645002004085a100000006de200000a1a8605a711108140238083a5050643329034500fb02d03310a915103fc0e0000000004428466481049b9e50000906000018000400300c4181001948c28a35104401c0c43010018000c02180005a094003061c20a016180000000c0b6246d0210010fb7062f470815566853000430046502918031f7e127c3935f6d5224293405c018440000452c9b0694fffb39fc46078087d601e00498024080428150f67ffbff3f76e2c0009016004a001005ac00d29266005e413d810500900600214000000030c8e0ac4204898002b83f8d8101486a419e7f831412e923973ee1aea002a0023000081e010201200106028288e43fff318032a00370003642040842004000000004000000000000000000002040000000001000000200800000000000000000102000000000400000000000000000000000000800000000000000000000000000000000000000008000000000000004020000004000000000715e1bd6580000000100000000000000100682000001000000000000008000000002400002802660151200000108004000000600021000000000000000001000000000800000000000004000000000a000000000000000000821cc4091,0x1388401004000048000000000000020090000000000048300100004001498218006304407c00429ee5f2e102d0000e218ea18470c09139c010102b80771c393e5ac08002020010000100240178020f740000671d3ba0bcda5cad08000000000000000000000000dda0001996300ca2e3ac4008006177fb8d7d97fc355ee4ceb57400064000000612040004000000010400080000000840040100000200004010000020800480b3000000f0000002100005c00002dc0c00007c5200200018000000dc00000008000002614400000000780010008000000018020014000080002401408010b01000000000000000c081888003601000000cf01000000000008000000032080800000048000100000004020202000000000002000000020100000000000810004181000000000000000007e081040000080000030600000020000102040028000000000002100000000101000000000000010000088004400282000000004400000007000009ed0000000000000000080028c000000000000001000030400088000000000000000000000000004010004104000002000000000000e00000017848000000000000000000000000e000400000000000006890600004004000000000000001e0802000000000000000820000000000004000800000010002000000000000000001ff0018400802000a002000240000000200000010000000000200000000000120010800024010808000000000000000000011000840100000000000000000000000000204880000000038ce00004808810000080266810001c1060000000000001600050124000000100002c000c80000000000002a000000000000004a00868103340824002c0d06f9c00240000aa04d33b02000000200140867823e2401c5efbe7b3010400900040000401001000400050004000100000000581540000100000002a00000059190000802000004800049000000000000810000000220000000000000960000000019888004000100813000188000002a30000000000880d11c0000000010000120000000001400100000000a1010000080000000000200000000200200004006020800094000000000008000000000240000000000000000000000000004000100118000000000000000000010000048846000000008a82880000002004002204840000000410000000040000010148000000008802000044000000100000820003000951ae0b000000200a40000000c00825d91148cda091ac522039050c000000402508000008100000d440100000c021054210104200000000000604881060544410c40ffd2380000000000184412010b43f4800a020854410e0002e37a818e40000000000000001010080001011101100082480000000000032404a64409100c021de64f600010000,0x5853bb5ac005cccc800008a87280000c800400f69f5e11ad02800c0000000800000100002000000000000000000000000000020000800000000001020000000000000000000000200000080010000020000000400000000000840000000000001040000000020000001468000001996100ca2e2ac4018006177fb8d7d97fd355ee4ceb57400860000000610000000000000010000080000000000000000000000010000000000001000000000000000002c1001000000000004001200100004801800010000040000000004000044000003680000500000000020000000040000000280000000500010000000002008004000000010000000000000000000000002382000000200080000000000000050000000000000000000000000000000010000000000000000018100200000000ac007500088000000000023000600000000061e02800068000010000000020000d100000000000000002000000000000008020102040000000010001b1a20000000000000038d5a73e001c005c010d1810000070007bc7664380008080190010000087900180000000000280000000000100000000006500008001201000800000000000008000002000400001908000160000004100000000000000000800000000004000000000000000000000000020000000002000000000104001fc000001800000000028000060c0000480020000008000000000000000000000000000020080010000000000010400601080000000002801552000818040052e089c0000080200002000008520000000000000000000080000040000000002080000202010000002faf818000400000000123c06000020000000c8baab290000180100c00400004104000000000000200000000002000020000086da07e3401c5efbe7b3001040800000000000102000811000000000000080000088040000080000000200000c00390001105000000008001000000080a000040000002600000080000000600000c60038800000200000110000020040002008016ba87573e0c3c000020000100105ac00d210000058810401000000064000408000000000004100400400000000218000000400000000400000000008000100000000020000000000000000008208001800040000800000000040010000016400100218020000000000012400000840000000000ccc040000000001020121a400080902800000010080000200400001000000000800000000024088a0800a082500010000000100000000000000800000030008008011000010000000000001000000004200004000008004000060000010000000000040100001400410040002802660151200001120004000000e20022002111a006060050840020008000000002400801000000802080800000100000000009000400000,0x80004084068a0300402057008000d0005240980000000242010480051000e01116b000805104a3480010200000800840401000000404180006c000c400c10488040408001008181520092005800240081a8288266d116bdbff0bcda5cac00402c00080120084081202018202080000808224001000000b4188000000000000020020008010010022000000244800000500000a48014543812014000110000022800415000032140c301430000d3000000010c008a08019120084024026f9a030046008480202002000009a0248102010004820400ac268e11108d0400286b4585cf801b9602210201eaa6ca62301606000881809080809908072300101800000005004002005dd84002202534804080a89024cac04010404615101290c400000a0068a08619c6cd8322000450004b6dd000e00800310412000010000c000000104cb9a0f87bf0162bc4af1cfa5b911fc52c3040c2081021084015103fd2c28a485200005882844402dd000600c00601028100009000008000102c000200210000020100403040099800000000080000088100001200401000400406114208000c0719b2010888008664c0a0000000000000000000700000d08001000040000152920006380100200000000108010628000800008000000000080801800040a090030000000000236000008382e02c000000605a3a811003218862240086c00818060040290e8083000620808ba230008880023004002c2020240000192c210e444e41400700000c800001280002040900800182c8400000020420002100040000024a21410e0081015e00e00000000401e0201611000010000080003c03000000000008000c00135040004824824800114000000be000000142450000080b33b44007860c040420001a8000020a00000000244001c5040c01e8d00100342005000a4000000000001003a00083000000008040000294280b080000000080014c80068a00000111001a02480200800000000010002d0113f815b455bd6501242000389002000800200000000001518004100082507c83a5028004000908100000000f1098132d0000000030020000000020064000408402080001000004000000800000000004004800480000000014200c40480700000000001500e7c4d0830092301040a248c021645f9e68ccacfd61c993401bb3b84a42bea572693228134a79e6e90c14a4e0ab514c011109047eaa450335948ab8702008911ae037f2d80000000030800c00000d810c8cd8090ac520039850a9c555b7424abf5ce6e407400c45a1a8000c020050210000103570d515037208e9682544001c40ffd23951c65249015e0417918b43f4000a024854000c8002e37a011c400c4a06ee1e59319c80090f09a11001900000080318325228230406264408010e121de646e048d4090,0x6200000080000001f00000004680002000000000001001000000170203b04000000210100000020c0c41601a00000000200600500000003000800080826b80671c313e5ac0001000000040020000000804401000000000000000000000000000000044000000000380200080018200000000000010000000000000000000000000200000000000000020000000040000009000122000000008000400011100000000031c08008000081000180030080042002000c444001c0180000c00204000000000000c0070104300000060006003a0001800000020028000000000000000003000083c40000000000400800000000000000000200001e00070000060000f60479ffc000000b298405a834fa277076fcb353000000600000000000000028000000020000002100028480091800000060000600001c000240000010003060010400000000000000000000100000000000000000000000000000000000000000080080000000104000008040080040c0001d02004300000000000001800000020000000000080000000000000200000002000000000001001000000000122000002046002200008000000000000000000000003006000000e08013000100080000340002000400000000030e0000732e070033e7eec00000080e40000000000000000001070000000400018000207002010000078000000410000040000000000000000004000000010000000000000000040000000004000000020001010080000000000000000010200000000000002000000840000308848804a0ec97a000db442060009042201000000000010001400200000004000020020400810000000002000200000000104028104010020088000200206f9c00080048800404000200000000810028000000100000000000010000000000002000000008000000634000000000600400400000400200002000000050001040008220004026e00604935f6d400c0130000000040002000000080040040000000082000000080001000040000200400004000000080000800007800000000080000000400000000000040000000801000028000080000000000000000000000000800008001000000100800002041b7d5b76cdfdc700082000000c00004001000800400102000000000000000000000000000000000000000000000000000040000000001000000000800000000000000000002000000000000000000000000000400000000000200800000000000000010200002000000020000054000000000004020000000000000000715e1bd65840001000000000000000001000000004000080000000000080000000020000000008100000000402000800000800004110000000000000000000000000108400080140000040000000008000001004000000000000000000,0xf9ffbea6c163cccfa0fff97bfb977ff93ffbdfffdf7ee5adfefb783a0f850b34e84ace5e8acfbbc3280a421000f1e3d2ff3f1d5bfb7b7fecfd17be3a1c9947f98e3ce41a53f7e6dfdffefbfe4ffdbfe3600006ba3d3b840c4570325a353ffbffefbe7bbdff73f7edc503f1f517e6661c7d05d1c42afe7fb9c880470826802ca811b114a8bff79fddfffd9edbbbffbffcfff6edb6dd7ffdffff7bffbcefeeefdfffebface3f7de3f68c52c8f691c4f87734dec1a61303a68c3f01fc031859f238747808ca613f08dc7b5963bdb1eb89ef3ec8b63fc06a65ed06fc7ec022c7bf7854f909f0744bfaf4feffe83fb7fdff7ffb77e7f79505f412ef9c08fe8071ffbf09d806001ffe0e04527bfa45cb05d08f88010c0cffffff9bfeefffdeffffffd74ff3fdf5deffffdefde56b3ff6e7c97f53328719f643a3f9febffdff2f9e849efa349610da00f81f13bfe9244bcece1f252cfff7ff7ffdeffbfcaefdfbf7fffaff57df77ffffbbafbfffff1e47e51faf119342f4ff87227c40fc23df027cc2044ddfef8bfc0030003c7ff77f7f64ffef77ed786ede7bfeeefbefbd1eebdf6ddf3e8a4409f89515871900f48ba9259025609ba13d19c9fe52091f2fcbae7e8b8280d08b9c3ce199c49a2d82b111e6a90c9170a78418113ffffff771b7fdfb77f7dfdffffffed8fff3fffbffbe8e0f438ff0784643907e57fde7691db9a713fdfe7f9f7ffd6f13f7dfff9cf7f747fdffff7fff58febff9fffbfdbefbfd91f21eed77fffbd7feaadfff7e6f8ffad1f723ffffd7f59ff79ffffc121867e94712285fff5b59838f0b632d8a0bb0adf7fffe9fdeadec9eed0502c7ffd3fdf03142edc3f9fffd5ffd3ffecafaafbb55878066cc2371bffd00de9063ebd3afb75f7b08c4b9fd879f1f3ebd5984501c0fc30104184cfcabbf63afbf3fc172efcff43cefaf9c1bffefff7f9ffa7681fc4007f9ffffd5fbfff38604440b0a2ddfffb7d10b21eb0400121fe2eace5fdb59dbf7fd7ffffff69fbd2f28c0462000a409afe5acfefc74bf9ffd5fb5fe9457ca040204373414805ae836c003572dafff2f267efbfeff0af6788d27be7ff7d4ffcf60af4205c99a02bbb79e597fff6bfff7bf935436fea357b7fdbaa002a009300238feb5cf3bfb738f7db7bee7f6ab318230f7cff6dcbefab5db7299e9aa040171353029e366cada44c4731b9415a8d960017acb5861116e3cb490514ae336ec4f6fb8145b2fcca4b71478fcff76ae51f480d27fdff5bf74577f35f7da26ec37325f6e53addfc67aa1632aa48bd850003111ae8bff2ba5e50ea12408a2bdefefbcfca8b2aeaf48db61691dabbbee3b7002dc6aa38a5b6eaa1bac82e74940918f4ac97abbec17f791c857e01bbc0b5d80041a0c8632f72f0d65e6ef62fff7da3f4e6c9add75cdb7159bbf6eeb1ede219b0021008800,0x200001836380021009e20420102acc4a58f67004000fe42fd7b7005400a60000103c001400000a009015dee5f1e302d180001040404000002a403f0400400000000000241c1f8801f60d783f9783fcc08a00819802c080000842040052c37f93ffe1fab7110873bcd040200300800848200400010277040600000000080300a00011408aece93bfeff99e0437fe3de83537f33efeb82602da6a3e584d86ffc47fd36cce7fc9ebfb32044c210c00d054220e09b8a20058122a01422032840440701800900239408244a0186048208041c1074874feb09114d5e3213fdd780b07a302320602a024836055030844e21e9fe31266260808480410683020860051063003800036c09060165180120301c8800103008052d8b31e1bbeb413e3bd271fef6017cdbe631227c9c7fff8f7fb4ba25c4c70e0018c001000002200c1044302210201e01041156c008000102640e003a83cca699f6033fe397fcbfc0000120378879fc24707f32fd22eff8f00106000042ca00000400818890173be00502003e13c0e81888038913c7d3f54f7e6dfadfbbd786ade4320dfb38fffd84f13affa3f8e6760c0080a08724f21d7601000000000000022015610c014c56450087076f9f94b1070a043fb65d27d428086800040b0ea48000033dbf867f1a7aff3fd42beaffee4f7dfb480cd7cc78110f02c054029021c004882c8c009bcaf30838f24ff9c18f56f17c387ee9d75574500e20465fd93faf3712ce97fca7b6401218f00231b20d68caad7377a7fb87ad197632c279fa611223fc9d06000023a080367a50824001400190020100541f85000800020000120580000a4c00000034242d2fccef000000000013741449202001180008e0246003f080003ffda7fb000c02800e5edfe6bd3000000039c0123a0a004004cf2f9e76ffa1febfbcf9e2df7be9e2f9f5bc00149008000002a0048a00088800000000024e2cdae6f00000800001a48386ca0920dd3c6cbfa3fc5bff7fd02026000000000060221700d2829ee17e866fc367f900000000000008009102e3f2e01f834f82fe853d72d6d98bfa03ec27efa5e6fff8f5eff7ff7dcc01000420041445e00038012584000000000006cabe517dc68c100004480048b020230e1f4ddfedffe89fd60400000008003805fdc8efcc8b9f1d13599b655fbfe004847d61c991521bb1988408bea57228fee8534b19e6e90c2136faeb51c4301909003eba490235b4869870000802450bcff25a70001b28ba8800a00000044800019470200120470b5fcd55b3402a1fdcee6433400081a0a80000000002c08833895574d5150b12006801181224e216000d4555c7524915460301d090000001c0a891000ce14558100066702afe4a27ffbe5f378cc2940f28baa8be842319b5ab19325228a00290400230ced169601190000008801,0x400414100203001009e204601022cc0258b47004000e400fc7b7640804080400002c0002430448c0e00400000102000180081000080001000040235010000000000000241c1e1801f60d38249783fd0041a70180228100000002040052c33f92fbe1be971108729f7000400d01000060000400100267000400000000080200800011408aec6f39deffbff0033fe3de8353ee137dc382402da6a3e184d87efc47fc368dfbf49f7f241084a200008d454200e11a0422000202a01419c10000987fa9ff7a40c393080400080200020d04100300034c025010604e0200000400b0000000000000020886055100804e01e1fe3926626003042200008c020f00051060020000016c00000125180000301c0800001000052d8b37a1aaeb412e3bd27374f6015c79f631206c9c56b38fee37d22f0000000002000100000200001050802200060001000100c008006000240c003202cca619fe031ee3d7c8afe0400120278079f424707b33f922eff0e0800800002400000000000180000239e805000e0411c0e81880030003c7d37d4777ddfbd73affffbffc320ceb38fbd184b133dda7e8a4400c402e0701030208326ca6fda9f645ec004015630001405500188040280d60b1030ae21c000000000008780000038b200000033dbf86f7fe7adf375429e8ffee4f6d8b480cd78c7802100100540283a00004802c8c0091ca920038d257ffc18f7fffbcb87eefe7d5ffd00e20465fd10fab3712ce97d8a7f6463200e00231b20fe8dfff737fbefc87fff9fbf2c2797a411221fc9d0010112280062200508000040000d80a245e100a850008000000010004afaf89cc00002080c4ec0c0c8f000000000000240049208200209300200060000090003ebd22ff800404800a1ed860b13c0002020100083800004004cf0a9a7e3aa1f2bc1428e0dfc3c8e2ffc1fc01149008000090003f7000488800000000c0400660a0a00200800080a00280400120dc6c3fa5a1b419bffff02026000000000c0000024302009ae05a866fe343f90000000000000808000043724e88010e826c003572d3d982f783fc67ffa0a66788d06be7ffff5c0001f12bdb9721bfd43c012de4000000000000000241680c081000000000009000230e0bced3adb72897f200000000000020257ec87df88bcbbf13099a0000000000000000000000000000000a00000000000000010000000001000000000020000000000000000000000000000002450b48000270001b20000000000000047000019460200120470e360000000000200000002000008000000000000002c0883389600000000000000001181224f21e000d4400000000000002000010000000c0a8d1000cd145dc100066002ec000000000000000021000001a28b6442319e1a000000000000210400230cf9379601190000008800,0xa7ac45fd37de32322361d3958c15d335da74b8f6bfdf0bff038488cbbf8633bfea651effbdffff703032a4101fcfddffe5ef1ee715e7b8f1f7fbddc0b6dd47feffff7ffdbe3e1e5fe09f287d8687c000730110e6fdd59e2845ffdfbffac34c06d041a0168eee78d600ec102507fe669aff3491d53bd90fffbffffff7ff7fcff7fffeebf751390862100400ffcc01c2174ac00ec80147dbfd2595c1a73268003b803c972000360004006081df76f02fabdb51e4570199ef401522bd642ad9fdff8f67ff7ff406985dbba76d9f91cb0dae06be704b1fcf66eb9b1edf7f5fbef4dffffef7bb7812142b1faa7fe6630360e0146d9959f6c1b4dbf1a700de1879aef939f38e00293cdf7444aa7bfb7cfe2f7ffffeffff8d074c85e5514bed1c42d8c0b09eea38609c6cd8323800070004805d03d5ba21f640a3effd3eddcf0e9a849cd936f7e0ca41edf3533fef347daf2e1cdfc3258e601fce11c2817501fb7fedbd87f8603da8f80cc02dd10060025d012e118362f6ffc72a64c9ffdc61a3aef2e7aee3f10e77ffc7ffc382c82b888020428c500004003cdf304c700027b4ecc005807198d13bd7fa906b70555cdfef7fffffffffffe9f0a9cb1f2b6a98abe78d1d3f2704ecca5fbe3ffffffffe6178758cd1c85dffffffc40407908018520c82bd6170010b08204b7e3283387f5333c40abcd2cd63d8b755372772e116cbfc52da8002e70800003478110082a002ef1deb9a02ec050486c3128035809b9cdef0f64ce45f00720008c804000780006000d3d860196cd5c036286101dd121865cffa107fe0541d1680d25ffec957af1110817f2191a2b7ffff7b3290365b4f0d3f3f370a9151013c0ffdbffb6d8e3a93ef788c47f9e53ff59ffc1425d0084a8367ff5e1279f42c28a179a7ec1dbc7ffffbffb30f56581c55e0141ebc71f200c071d000a000d0b6a42d02192b0fbffe2f47081552685f38e7bbf5f5f0b18031d91569d7fbffedf2393c05a5e4be600000c52c9b0694bd2feec3e7dcffdff651fa579901cb80228153bc7e94574a8d1f3bc8dbfd7fef17d93ffc28d2c267d087c0398005f1988070b10080080230d87ffdfffebfe5fffc7fed2781486a41963fffffdbe87f3f76e1abfffffff4fffdcf1f4312c5248176809ac8e436abfffcfda81378207743440ccb665fffffffffffffffffffffffffffffff5fffffffffffffffefffffffffeffffffffffdffffffffffffffffffffffffffffffdbaf437fffd8fffe4dffffffffffffffb87fffe6b8fdffedfb8f081ffffffffffdfffffffdfffff7ffffffffffffffd3f77cc769ffffffffffffffffee7eddb0de1fff2bbfffffffffffffdffffeffffffe3f572efff30eba23efff998fd107fffffffffffffffdefffffe5d7413bdce60a5ffffffffffffdefbffdcf302c869fee6fffbbe77fe,0x5853ba02c801cddcdc000c2872e8000a0000000920a00000000003b44079dcca159c31204200001fd7e59befe020060002d0e0b8ea18c70e0800600feb22b8010000800000000020000000000000003f8dff6f0102c261f7ba00000000108000000140000009000000ebe7dae801996100db2e2ac40080000000002800000000000000000000040000000000000000028000000000000000000000028010000000000000000000007fbf3708eb0f0308cda03e49fc7c107fc0fe029bc5260200000000019bc0e722841696406e143210f9418f802010981060010080a00100a00005cc448ffdcb5480008011981c8100080000806bfe0b6d0e51ff016f8e0040c60c71ffc003209ba904040480001000000000002020000000000000000000000009000000008100040000000000000000ab4dde09bf5c0603c10230f0617b6106c9081f25be0200ec4010cb801011e0000010100000000000000000008000400000000810000000000000104da0fed1ee7c9d090038d583360000005c010d181000007000000000000000000000000000000000000000000000000000000000000400be0768056f848f8a200010800000000002d63e01a4d6c09027541072e04008f003050040000000000dfe011e732e070000000008200000000000000000000000100000000900000000eccc3bf00f05b09c6700a80018840240140020000001000000000000000000000010001000000000080c1004000000000e0d611b98008001000000000000000000000000000040c2080000079efe20c5e7981000e7801fabe2e07f0da000360000ee6f7e80de6e5d000000000d6fc9a4b0b0000000056eaefec3f00000000071c56c108771b8001ac002600000000007b53c90000000000000175e865803e240000000000000000000000000000000000001000000003f2e005b52fde6d4f00001d03077eaad97a0c3180000000f4e77ce26e096000000000000000000000000000038d104f96b42d0113c1803000000000000000000004d7eac43816ba83572e0c0000002000000000000000000000000000000000000000000000000000f2780000000000000000000003eb795be69c0000000000000081e5400000000000000000000000000000005371bc9540000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da33376f,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000020080000000000000000000000000000000000048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000,0x0],
[0xd8522a028021080c8000082b73940001000040f9887803ef03800b75f0ffeff05ff921780600042fefc519665528020d0231fff8c210450c2812b8cf517a20490000c0181021027280081100000fc03fdefcc45dc13620172a000201f8148001c410f9800085601f0004080003801800000b200a4400e2109000001840008806a3b401a000000400001c001802200041d40023da0084181100620201ac1000b0055ddf80001608007fdfffb18d0ff7ffa6fffbbcffed587fefffa09800000a000002f7025bfdffffeeb19a40cf543e98c10100002010901440010031b0210027a10b2bff87ef02548000801190108000186100c1897f6fb6d4708dba55d1ea20c20841e00002000a3b000124d040105603be1490e020800001f0570400b40000010702f86034814004000000d0008011036e75ffdffffffd52f00002000004900601001404000000ac4010cb800011400600101000000000020175012b83a06030000015d0001cc02104d858b0020002019342868020c4000000a4985c010d08500000700060c3ffc380040000408600b978000e0020c40c000030a88d6fc00f016fdc6ffcfae579f6ff8b6625b59825709bfbfd3eeffeffcdfffff77598f6f77d2fd5fdc53ffe869a2d82f3bfffebfe51c8de800002183140004000c09c884402001a10000080053c00003fedfdfffff3f7fbff3fffff3dfc62af97940d24000101000008064000380124f003f0b01804300018090bf160080001f812130169f0aa80010000c0006010300200f04183860060be6004207bede7dd3eb8aff7a01080067c7dfe9cf275e00fb8031111e04e7393e372f0781e02bc161fcebf523c060293e103d80ff8b0a3022e7affbd23deca40e7f04de0e020058188e0c793d638bdeb9d0c29e3865803e041af0d003c001c1e1c0d8fe03e16f0f9f200017bfe003000d1ff24ed07997f0f06060fcf083e44601d697bbff00102b18879a6e00628eb032c16a038c58dc0187a4559442e9b0fe47ed01138000300007641e0079e80c6807283e0727f6ba83572c094960016800008203b8c00c0c6e6082746fbe40d719048043592430fd6f0e8fff9fff7ade5fffdbffd7fb978fd418e5dfffffae87f573ee3e6bc97a009f802383e2743c76003ee0186f9fa2f5c3f82b8fa1f7000f7421459c350e00420068f82e81000003e04003a04ac400f0004d03001000600c0014158000e0000881238005c000050100000ba0003080f75fe93000c00200bc2000000c00825d95448cdb195ae523231e58d40010040250c078008105400dc4310715e1bd6594e18935b14000fc0000604981682556456c54ffd6580007f80000184436010b6bf6840b4309544d8e815af37a85a448610004201d7a1d18108901f905193b94239aa880403fec3ff324cea6463954dc025df6dde29cdc881,0x40d100080040000028d0418b820037860800180240800000000a00065000000040800020800800102400180000000000800000014500a200000671861624a14000801f60c20401b02b0000010002208000e08000dda602c803f2000f0001703a8620c5e800000000000000904e0000060006010e38e79f5403d10c0aca1446c6801de6619000008079ae21f68024d418040200143c1a51eece079202006c3b4181e00020000800000000090004410012008000005b27ffa70478746108d900000000004800000020806138f287fececf6febbf06e1c00286fcd85cf4c4001810252b7a2a7fee6ae372f3651a7c2e628000490a017201aa0e11df39e38e003ffdfff4c4abfa000301c0a1a80140201288001ae00a2012e3080616427899051a0000000040002f00000000000108000000000009010230d165db63f936e7e0ea41ff7353bfef347d2fee1d21acca011c2031e241d288a400000202000782082b782222801000004da0e6d15e6c950909c72a24c9ff5b67a3fef2e7afffff8ffc0034003c7d3240472659ef42857860de4020c2831f8d1372102dd0be80009003000000000064990000000003640002c0100100020000000000000882d00a003280014000001d0c400014000031201142ece308800721b936633502988fc400c6c03ef8c180fc000000000000000400c00000000001502868628824761010c5651183c88794510644000004600804c1a2740e8b840afa060c0c60960c0124c408a817401e4c0f089101222000271c4187830f00001822004000000008010183800103000000300010008003300c0004880000004000a000014080c000500002b82440000b480001800000002000020001000b1d434206200a0008290140000232001c00001002021052fbc33360a1e360201f014100060df4fc8401180a82000000128066000049f00000e0009217a096004009aead003006191ff9d70400d2a9020608421947811004020060000b8107ce83f9fcfffc09a20520604821238d000f840084444a8d1f2b69ffe97ffff7dfc0037f2d2108220038001af0086410b9822820f000000700000000401a0002400200400000a65022000004168028c1001843485a3007fdc7c0909c309a4011fc30000150a3c07c450500869008b9e180108f001000187001000002004030004001408010000000c01c0010010002000001f000000380000020000180080003400000200000000000002000002000e0000000000000000000000000000800000200fb341ae0086c4403a3ff2384808000c02104000000008180703f93f10067c071800000000000021801807fe3fc603c1f890000000c0a89000002004000000000a208200e001e0000000027600001ae000000000012003c000000002304000000000410000020d212146e,0x1000000020000000000000000000060000000000002000000010002000000161ffbb5010080611a0c7d9f2e4c0000505a738f3d44c023008054600004828024000fc0000000899e600040001022b200e419e08450f205805007c0401e00000060008c00013e6fae8786482ff2491d53bd90c01407041002081242800011408b80003e210000000281f801002000400004000000b01002002000008000000000000001000000000620008005000000000000000000000000010d0878a040020800000000006040010030002020408011000000000080e004018000000000000600000000480000001000400820402100000000000000000000000000000001bc000000100040401003e08080000000400003f8504040000040179c0a0006000008060903aa4c00000c0000c008000000000000204000001021a00000000000800be00000000000000900020080000040007c619800000101000080003f050000080000000c10506000101042000000002000002360000000000000000000000000f000000000017b880200000000000000000003ce0000400000000001000000000000000000000d00001da80000000000000003000000000000900000000020040000001d22000000000000a0000002d00000029f0800000000000001000af38100102020100c0000000000c0000000000000000040040018000800004ef380000041000008000000000000207f80604000014501500008000900000440000f6000888000000800000000029d001001808108000000000004000000024080000000000000040420800000000000000000a80000000000000000000000000100000000500000040000000580135bd180e22100214005012003064008402006000140068a7ec1dbc40a004004c82400000500000000e0000000000000400502000800000000000b008200000010000000084000050500404000000000000b000405100000024800000a0810000001000000044060000000000124000040800004010080000000000204000000000000000007000020010948080000000000aa040000080000008100000000812000000000000000402000000000001000000001001000004c00000000140000004a000000804040000000000000008280000000028201240c2e0004802460c0900000b00800000e0012007068000000e009000003e000004400000800001a400220348018fe8d0100000248120870000101f17cc0ec000000080000842000000041020bcd4000000007000a240000000180a0000000000200000200007800000003000000000020820200090407e0000000000000000000006200102000004140000000620002044a001e00000284c0000600a0008400000100003c0000000000000000008a0128200100000000000,0x262c45fd3fee33327fc7f7948c6bd726be7c78006081e410e47d90820300000f80041680180000000030e00000100400000600000040820001a04000a60080008e0000000002080000972800e000000000010000008040200020000800000000000100028108094000ebf7dbec78649eff3491d53bf91c00680002200080200800011408a801000000000800044000020000000000000000a00040820000000000000000000000000020000c007000000900000300000700000000400000010002000001200000000100001f000b00040208700000000000004002000d4000800004d4000810388000000000040004028200810066800049000600000020000000143000000000100040000a28800800000000000047000000000000184000002008200000000c08400480004002002000018a000000000001001dcc0098000020001803100000004000000000400000d043000a60400018000000000000059d8000582800040000020322204dfceedd4e6cb50955c72a7cc9ff5861a3fef2e7aff7f18a749030003c70090000020000000000000000001000000000000000000000009003001a8201000018000a600084000002c110010000000000006f000000000000020000006402010c40001400a000000e800000441000100000000000056020400010000800400100020200000000000000000042039800000210015a80000000000000a000000000000083e39bc0000600840000000490000cec60120800001000000100001030000000400000000040000000000000000000000000004c000000000000000000000000080800006000050587e1b90201e030002d03f9ad401800069002445cd48001000000000000000280040084b01004000000000025142000100069a7ec1dbc400004004c8000000200000000000000000080000081000000000010000050100020100081088002000400064000000000000000001030000000000030008000000101400410100000200006000003801c00c0000018040d041000808447ca8d172b08fbe97f7f57190003572d080101800400040802002004000205001000000006000002000000000200028002080082000001000000400000402001c00001000000400801a008010100040003c0000000c000680000004008120048442100000001000100c841000210012018200100227ca9820f00bca04201dff8106dc201003e0c20c40c1800111000200000200e20181800103017fc1fc000242880000000002001c20800050404008000900300c00000000042000000080001000024001980006c007000010c000008000002081986007ffffc68009f8a0000000c0a8900a002008000000020000008210c20001e001c000c00020000000800102038c4003c00080014020000820a002082010430237e,0x19000401084000010000000000011000005000000080019822000040010002002c80000004010000200800200100008c80000380800002200010000001830003121c10c841401600000630e4014c020022b8012489e0845d02042052b000a3a0c022d08401000000000041000036100400000800060680681c500202a4480504020430038180239800607f10006300a00400008a003ec548981240200214be8a02002040a6a160000004072800800000000000000200010000000004000000918000480000000120665a020800128000000011120000000b0000200000300000000001000c000055500080064090d00000200000090000088004480000486040000040000000000108010040027005c40a3cb011840071a00880100028001de800c00a44b120683592b3826a149425080000020000002a001e230fe637b6d1936e7e0ea41efff133fef347f2f2e1f202c21e083180805382e024840005000480825420483810d102804020200102090000876a0001181000000000000001000000200010000000000c028008060020400000000001b2040000004308000000110040000000004080014000a4006020804040000000000000000000a000000000020000800002100004c00000000010406036010110082060080260b00c2816008010000684180033a3a80100000000c080000000000800442a19600004200088a1000020434074009020100000c04200800201600041865a0000001001e0007100b02000218370023877040060000700085001053d6800200004100000000631240000200000d8a1fc04de4ee6614b1800c1880020000044148000000000000002c044421200103002b00040000840000000005180000180068111f2864008200000121020000000002018020008080014040001000008006000000d0000084104c0e000b00680080a02101d020174023004000800000040002438000000000004cc10009c40000062600e000389100e0000107ce83f9dcffdc09000a180134000800380105000010000000400000000000082004300812000054000240000000028000800448100407100000000010000000400000040300102120000000000028000c0000000404034000004010000410008014320280a00002004000000400014000200401a2084800241028d4068130068448400e40e6db2849c4834054007e00038430000364000402804072880010e444220420800a014490d347c7f42cc120032037da028037324e6b518ccc041224283a008b40112080132c0c0000082d0ea12400a2b0e76c80e9e2007f93f98b07e871aa9ba03a30009046088100000213800064494097a341426a1b24172210c85780393243d2304200400662d062a06c0c6c42b5c64014c4180ec3ffc59c01999c6a2414ca00100008000000,0x180000000000000000000000014000800008002000600030000400808000000000000068030000010000000080200010100000200000000000004400885478000040c024218000c000010040080400001001000200001009001018008001c000020001002000003001000000087800000000e2004000180001000000f00000000140000010000e0000000e00003800001f0080a0103e0000310000000ee000000000780002000000000008200000000400004400010800000000400000820018001030004020000000000000000000004000000000000000000100c000000002200000000000000000000000008020040000000100000002b0172012a0f804139e38e003ffdffe4c4aa7ac00303c080000348200c000180001100e8000001c0000000080000000000000000100400000010000000000000000e00000000001000c80000010600000000000080000080000004000000060000800100807c000204100000007800400c10000000000000000002800018000006000008000000000000000002210001c0020000180000e000180000001f000400e000830000c00000004000000500000000400000000008000000c00000000032000008800000000040080000200018000000400000000051e8dc000000040000300000300008380001000008000000008000000000000000000000400000000000040000001000000000180000000003800000000f40004400080000000003800000090000000000005000060000000e0000000000005c0050100007800000000000000040085f0421a000000000000000000000000001000000000008000000002000010000000000000000000004080000000000421000000000080010020000028000000800440000400000001000000000008010000002000010401c0008080000e000001e0000000000000000000000800000000000100800000000002000000000591ff9d7048012a01000020020000202000000000000802800040000000002001000008101108000008000100000002000020000000000004040200000008000100020028008003800101020c000000000000800080000000000000000001000000000020000000008000000090002300100000000001000000000100000000000000800001000050000b200a08200586356282806008809900390830100c202010010287080400408022004020018940a0080002001000944000a028000002100a00000010208000000000000000000000000000800009041000000004110200210000033808000c0210400000000000401800000000000000000000000000220100600000000200001000000000000000000004000000002820804008080a800080021014781e20088000000030100310000002100000000000010000020d2021400,0x7e6e655fbfcf33237fdff7d48c6bffe6fbf73f044001f410e47d9759f00088c0000080a08000008b07c4202008042020110a00bd05b730f3d46c023f40000186738b13e5add821807f67e60219703be9089c80200409200000cec02402e423383ac00668f1028720ff00182000018064000040008006008f2f6fa087907f53715c4aea5756cef31d8fe3f760ddcc7c00200fd425fe78e40e508e20545101ff447aa2207fffc9f7eb7f864f300090030880002000b02c005640e2441800183086019c00201200c002800081c05c34d25104047000c120000000183c0ecd58030000001000600005bffb7f57e66a8368ec259e7c3e115c0824010000000000150004003121c0000000000504c12c8c2709f440a347929006781a0ee0fae3483e3f1c4095079f6332afa99b7fd02f797f86fc100280018100042402c00c0104200600c8000b1038108c008000000010c0a2d9d2ca659be1f1e6bd7c8afe041c5a1dc9efafc22f07e33fd46a23a5b25e0100a000281042380198300003060000001000080c058b9e0c00000d3bc7e73d091d4687fff1ffef23f39f1fcf5042903ff0fe842300004102e000002081dcd269d0106004000020008004000024d2077168c298620238c0415b65d0700020000003221120ffcfede20a80cf3f470d63753a38a6e407e7af2000c07cc740400200000008800080000002189d52687be28aa5eef88fe7f7f80a37c47e5b0ffc8f4c0399c1e7e1f0400a8433eb6e07e0e00c04020534fee9ff24b791efc87dff0fbe7c592f8a018878c903ede7df16b8aff7a01c80a67c7df79cf275e00f121b11f5e0417393e33af0781842bc161fcefdd2fc0256d3e903da0ffa7414d4ae7affbd23dece42fff025ebf5634f8468e0c793fd39d26f9edee9e3865813e0423f5dab5b337cbfbbffafe3d577f1f9fb1f2f65817b6e80d1fea4ed07997f0f060e0fc7883e44601d7d7bfbfa105b318079a6e00600eb03005fa63b3dc7d959c51d5ac62efb0fe47ed011380023002130e7e527f84be2e07283e07a7f6ba8b572c8806104020080a0c6bb808000ffee225fe93d9bf5fff517436b69a2082bf0e8ff12bdb06013fd420000864148fc418e5decabc415dc808903e7bffffa32fcbccffe9faffffa4fe77eeac9f82f5c3ffdffbdfff793ffeeafbcd7e9400002008e9288002020210400221ca77c00e60f1c1c000006209001015db001de188853e007440300401002008278ebd239f5fe9b020800200bc3ec0000c00825d95748cdb194ae523231e5db40800040250e021088104000dc6010715e1bd6594e18935b16280000000604981682556457c5cffd65a2e00080000184436010b6bf6850b4349544d9e81def37a85d44c59000950008422101009100101193354239afc9da004000003240ea64639559e125df6ddf04602300,0x1811000400084c00020080033000008040000008700106000000400090000018000000218000000001a4611a2c1c9d2e400000208080b0c00900000008098308c3000000206030c009004781006000020001082180041001030041160034004000204560c4010803a00010515060119004000284020112010800640000010040380000001316800000669830200020c080918c1238300602400c1c800011000041d8011c0a0140d00000046002000001000000000008100100018400040c1000080100404020001114800232088450638f287fe0ecd6febbfe6c1c00286fc5cdef000000000880000800000050c11100080810000009000200a00440020001800040006000000010250000210000000021008080d074860e40108001c82c0280080400201804c31502214c7091e36e8ac00000020000000880c21c02c800088c0000800018000000000004002c000000011258a649e080044007002d4600580060000a000004c104a8000810000182a001340603c0010010000a49000000808400000000040491c0002c4a8005910100942879121901809400052c0086c1220410223000000080609001002220886000f005a000000000000000013259086973d2795fdc51e26a49a2d82a000000000040601001012058517084e58008c0280c150014811074072000700000000000000000000000000c001200801841c505b1162600290e839480062a888b80001e00002130040800000025004006100020001504b2811552248818040852e089c000088020000200000000020494000085f631a40818200010400003005e4ee0a1e8a800c1c000000060943c9a030022d03f9a92c047c01f00080a12901810000802131bd0000900000083828451508000202088000c1c20411000000000000400480010000800000e2a00100040b020060e3c50c0e000b10786080f00001d03067c02997a0820000018aa082538200000008004c25000cc1700802200ca82238d104f0030008000000000000c018089803321441003c06018010010000001494000080000000000c8050101149780184410004014f0248c5004329070100040000000000000000803ab3011e618013543ae923d736ec100000010600000000282000011c0002410200c0000001020220014700041a20040001aa000031251028c206c84804c44318211400d020016a8340410c6cbca040c40063342c0600b00c5a28400cb714800400040a014804d258dff40c0040133137da26ab3732462951accdc20a52822a048bc012806c55ac2bff2384250ea12408a291e76c846a1036000c08cb20290c2a99a11a9002080101380004021b8c80664940919340446abb2103aa50c85187195383554a0c57a5d6b2da0e0864006406bdc645642021800c00cd92119b9c6212294820820000000010,0x80a0000040000000002b000000000000000010001200000004020600002400000e0561cfbb40000000880000000800040040304000000301008004000000004000000000c101000004803008000000000000000000c020001800800000c101000440003000183a000000020002000080000200000040000018000000100280000000000060004012610400100180000912012200038088001c400001100001000011c0801c090000000010400000000000020002268000000327ffa7047874e0c8d82000000c0000601c0000480000080800000200140000000000000000000000000000500000002801000000000080000004000000008400000000000000100018000000003000001800300020018000000040306001000001000100280030020201080021000294c089183680ac0080000000000800001c01000084000000100000000000000010000000000000100000008000000403000204000000000000800000401040000081000100000180000000000042000000000000050000000000000008c000000090001b0010a002879121800001200042400400122040082300000ef519f6ff8b6401251025609ba13c01000000000000080860080000000000000198000000000000000000880000002000004028080ec000000801040000a001071e000004000012000000000004000000000002000000000001010064000290ed880000630808b8000200000403004030000002400400600080800000002801552000819070052e08dc000008020000200000021800200000000000400902000802098a1f80a000000000040c6000450507e1b4000040000000000400000280000000000200400400424c0000000000420408808801420010000040001000c0c41800000000000002002000000004800000c8280106000b021a00634412200100028006000048f000081000800842000004040104042c0440000020100008004401b2300000340a8600000000080020204000000002040000000402005e004008000000120000000000001400000000040080801000005801060102040107825c411c8429080600e942478de402bdbffdf9840400a000000000000100800010000000000200000000082000000c000240040100000001020020010300040a20040000140c154000010110001080c01100002208180000a0107ca990230000020108218001800010027001108e100020001000800000083805000000000088200000000003800000000000000000560100fb341ae30c03000180000000400000000000000000000240480060000040000000000100800000040040001800001000000000001000040000030008400000050041a8082011201800000400900000008c00000540000201300000000000000014210000000000000000,0x81900aa00020080d80380043418028c0458b47f9c879e59cfe7ff82400ff67105ffbe15c07cfbfe4e801594655f9ebd6fe31ff02d2404c00095eba30117a205f7d83dbffffe100fe9f78d30a4971bfd6d660445dc93e00170a00e2e437f88338ee1cfbad71856724c504000010061a1c000b60000026f316d70fa098d1feeb596debffffefd7941dafe99e9933e07ce1f416e134dc3f3c33f0ec2611bd12eff47ac2f86e3f5de3f28059b0018d0ff4f726ffdbbc4fc15829af1de08000008e78757a2cda49fd3ff06cb13a248360a0c1c1090000e132900440e1203132e7ff7b5dfb2bff87ef32c001d5a81895709a1f7f7bffef88236792d4788dbad5d07b26c21840c00002000a1b51812cd7c1f7d6546df7737ef9801a3aeab716efbc06175f4715f5ded7df56d57d2b3b66a3c93b536e757fde7efff152f4240201040002260110141400108cacc0008b02c0d143366fdef1ff6231ee3b7c8eed3be3b3e27a0fbf57d707b3afb3acfe5a00000000000000000000c4580000a79e5c01000050080e758860f2223fff77404764c72d52e5786ede53ecce831fbd28c31f2ddfbee1986ffcb410000000208331251025609ba13d3ecffe7fc9ffffc80868080882d00a0030a199449a2d82b39fffebfc8030221142e0fffbd0077126cd7375469e9ffe50d6f8a6973d78c7ffadfdfffff3ff7fff3ffffffde3395c29e863bd2e7f99b0c56f13c2877c9c55f74770f27c65fa14fbbb7bf5e86d8b7bf613330fe9f3fbe3d718aad57f726f88fad1f723afa6b7ecbe6057e9fc100002a80710085f885af000000960000a1f80affc0080000f0000004d0507e7f00000400042adc3fdf8000000000002c4b7ff90000042480005bf0000f80f1fcbf22fb00000082bc36f940313000011001000039052ffe7ffe1a1a772200f2bc902060d743c9e7f9c9be10001d0000000000048f8000880000008421400440f9bf0c8080040000028144c3fe94ac2ca7a1b61bbf2a582006000000028204000200023cfbe0db867fd343f8000020800101380000814f704148080a8e6c42f57ff29196f20aec27efa8a6678dd16befdf7d4000000ef4247cdfe02bfbfff79c0000000000013543efea357b7e00103685b3d04bef7c0b0cc389b70097d2800000000007e4547c086dc08a8b1c730b9adab1501cea69da9c1d6a0cff4a766b4c00018d4301172ffffc0a36d3ff8000021e3bfbe2778c7b45b6fdfe4b486001705497ffff7e8da7ffffffe000833f13ffffffc7ffffffeffffffffffa9612afffffffc020319bfcbffffc0757ffffffffffffffffffc0000006c0ecff83ffffffffeff7fffffc00000801c039fffe077ffffffeffffbfffffcfff7bffffff8ffbc1b590000201c0733f79e0075b3ff73fffffabe0000413c00fff3ffffffffebdefffffffe218dc881,0xa63ddf5d7fdeffeeffc7ffbcfeffd73fba74b8ff1f7e0bef0380082e0fff6735fff92fdbfe304424e8133fdfff2e122d033fff45efaf77fffea3bdc015ffffe9827ce418103ffe73e08f29f5868fc016f66054fff537dfdfffff1f1bd813fcc7d5f2f9928ef7f8df0004112507f9fde3ffefbfffffd98ef9a8f05f5f6e018ca6b23401a010280fe2501c007ecc3f835ddfe02fda0144dbdd0f71dbadeefc00bb857d5f80003600048059b0c79dfffcf736ffdbbe4fc1ff29bf1dbfe7ffff7b878a07f7266dff3ffd7fb15b9bb3cb2daefff7ffff3eddfffbff1fdfff7d390027a30b3bfff7efcf6b7e2ad7f7fa9fe5e0986500d19c23f792f5f68dfe55f1eeb9ffeffedfffffffefedae7ff7e87e187fabbe1c9c6126ff85c5f51fed1077f9c0a1b7eaf8601ca1c82e80400490448055037ef77ffe7efff9fefad9cf2e9aa49cdfffefffefffef73bf7ffffffd3f3ffccf80311e001dce11c2817511eb9fec7db5f04035f8f81cc02d57d97c025d192eb1936af6ffdfffa7ffff5861ffffffffbff7f1fa779f87ffc380883fb880bec2bd38000e000cd7307ce0203fbde3c00f007bdc6ffcbbef9fffffdf7cca4ae7da8f645ec13fcffe7fc9ffffd3a79787973d27b5ffcf5e26b965d27d539fffebfd7fcfdd6ebd1f18346ff08099f29c82fd63601bbf2800d965fe83383fbffffffff3f77bffbfffff3fe4c6a1d6079d66d080074f3808027578bb00a670037f3d9b9a35e81c0d8bfb77983481f992d3916df4ae9c01e600ca806c00070200f001d3df4071bfff8c367ffffffdd7fffff7a0f3a51ffffff6fff7f5e07f5003ff1bfff0ffffffb2faf81806fdffbfffbd523c0203bff7fffdfffd3b48007fffffbdb7fefa40e7ff07f0e03405d00fffdff7d43c906bfc2c2fffeeffeffffc6fad0018001e5e580ddff01416fcf9f280c1618000203ffffe7ffd7fffffffb707fff71ffffff7bdebffbbf064067ff7ffbfffffd7ebb3c016b13c0585e49e4005587dff9fffffffd7dfbfffdfffdc3041f2479800cb8072fffdf7ffefec7ffff7eb08fbeb7f7f57193bd02800c6e690875039800571988020a100020802ffffff10bdb83201fd4040000607cffeffffffecabc1005c28481ffefc97a4c0fb41083f4713c76483f68093cffdffffff80b8b81f7820f753441acb465e55fbfe315966d63ff95f333b58b94b13ffe72bcfee8d00003f5c92c207ffffde1c4041d9ef39cba49721fb4b79f7e8fff6800000572580000001eff7cc0ec0000000000000000001000000001ed500000001fdfce6403400003f8a800000000000000000007fffff93f13007c0000000000000000027ffff7fe3fc60001f88000000000000000000000000000000000064a6bdffdfe3f8cc0861ff8a4c000000000001fbffbec3ff000c00000000000000000000218dc891,0x584220028001001000000000000000000000000020800000000003d1f00098ca000410200000001b17ec80200000040000c000b8001080000000400fea00000000000000000000000000000000000029099fab0002c020200000000000040000000100000008000000fbeedae80000000010000000000000000000200000000000000000000000000000000000000002000000000000000000020002000000000000000000000000ffa64f3862000308c9002441b03e00d640e2001800000000000000019200c002804e84404c141210000000000000000000000000800000800004c4000810001480000000000000000000000063dc086d0a0172012a0e0040000001200000001000000000000000000000000080000000000040000000000000080000002000000000000000000000008108800181000601010230d0615b610000000000000000400000000000000000000000000000000000000000000000000000080000000000000000fda2e6d14e6c950900200000000000000000000000000000000000000000000000000000000000000020000000000000000000000004009003400060000000000490080010000002c0300180360000245000706040084000000040020000000c6000140200000080000000000000000000000000000000000000000800000000400000000c008000400000001800020010000000000000000000000000000000008000000000000000040000000000000c0c60120800000000000000000000000000000000000040000000041000008007100000840010000000600800000000000064000000000000000000090200000000000000044008000200000000001000000000010000180000000000000000002000000000000000100000000000000000000000000000000000000000000000000000000021000050028000000000000000600000000000000000000948000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003830010000000000000000000000000000000000000000000000000000000430020000000000000000000000000200000c0111000000048001d00003300020000c0000000000000000000000020000000000000001680180000701e00000080005400000004000000000001000000000000000000000000001000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000180000000000000000000000000000000000000000000000000000000042000000000000000000000000000000000400000000000000000000000000000001de72376e,0x0],
[0x262dd55d7fcef7e2ffc7ffbcbe6ad52ea24438865f17ee77e7c8008a0ff4112ffe06ffd9603ffb54f832e6dbaa0719bb21efc8452daf137f47a797e0a884bfb08e7d7f66aa5ffe8d60972bffdffe6216f7423b222e495fc9f5ff9fffcc437eef13fe14de8f72bbff847be6daf879a5e3f7e4be7fed1905e968fb7fc7fff767c7de4d1b5adf785bfaffb73fe7cc5feffc3bfd9affa57be7ecbf9dfff85bcfbb4fdfbf6dd8e26b40468069a0ce72fedcf6796e1fe74fd1a729bb1ddb27ffa7054ffa23dbffedfe36fd730765bfb0abcd6f38f28ffe0edd7ffbff06c1ce0d0e6c4cf2b4d4086810cd2b7a2a57e76a8f21c025068516f6a3f7892a8f7201aa0e11d73425b25fffe5f7a5e4a446fa28bbeb71afdf8b8f0d47fbf7f537a8eb184ff1fdfbf0ff6fb4c804a88ac8592fb45708ee4f918a546078128bed0db778d3775b6399ce69eb2bffe773137fff7cfd1720b1d9e3e58a607e8f9353ddffd4d07c459d8efe6b622bdfef689efb23a54da0e6d14e6c950901db3ba7ffea5861ebfefffcbbb6d1e0079f35ddff7fc97cbe8cfdffefbfd1dfa0dd3b30f4fd03177ef2bb5c609a549fef3fff9fffffffffea4ae65aaf645febc9dfdb7fb2fe1fdbaff78f9fbff7bffffbffbff960521d6c5da1c069aebff36eb51fa4c46f7e99fdf68f83bb656027ae3f56fdf0dbffff8613039b67680e7ff8c6ec03ce87fffda9e6bed75b801e6a3fc193ff4eb7d4f37cdc0f6fe39bcfffa7f7b00addb5de9745edecde8407556b3686fbfe305f4d0e09b7d8aa5059ee9f019b9bda84100002a80750084f887ff000000960000a1fc0ece40280013f000000cd0f87a1b00020400142ad01cda80010002400074fcffd90000042580001bd000ff01f19dff27bb00b006423c7489463e3800068a7ec0fbc50f2dca7f703e0e772701febc80f060cffde9e7bbddbe10001501000000000f9f0203880011208421484440def80c80800191ff9d710fcff095fc5ea7a3fa6bff2a603016000108107ce87f9dcffdfcfbe1fd827fd3d3f800011840084444a8d374b08fbe97f7f571904777fff2919f7b01bc67af28a6eaebadefc3cf7ed0d3780ef424fdefe029fcff3f9c68796be79e213543f3fa1ebc3fe5c43685fc6075f17c1d838289f90119871071dd9f7c0774646c08ee5089d43863c860c0111000000048001d0000330002000a000000300100000118080008220000000000201c1680180000701e0000000001540000027c0002000003c00000000c00200030000087a0001000c1f7a2000000000e60200000220000180008000c021f620c00020ea00000000000007c0718002093eb00093c0000080000000201f890000062febeb00000517ea00000621bf79ffffbdffa85e2f7ff7fff87fbe085000001417fbfff13c00fff3ffc00008a016fa00102205904390,0x800002000020080400000000408000000030007900680188001088000008001001f90000060004000001180450280204000003000000040008002800000000090000800850000010000800000000808008200001811600060a00200011108000c40069000001400002040000000000000003000000008200800000180000803820200480200004000008000000200000c40025000204000100000004a41000a0004010000090041000101000000000000691e0180000004640e204c00058fa00019c24000001c9000c8080404c141210c60d7001f122000400f93e3130610333010b2bf787ef12c005d5a81895709e1ddae102c100000812c1008c6c5561ec28c2184080000200021b518104c040100e502014106020000008c015000030000000030090411481400400001000088611200011000382e53002f248872c88a49c420010141400108cac80008102c0d1420610101000000000ac0000032980206030000015d40010006104d858025d192eb1936af6fe0000580000a79e0400000040080e1588000a220080000000110200100006200100000000004048010100230040aa0010800000000000001000000000932000040004804900e00000080000000000000400000004006010000e2b80000000000000183000000202007000400200181000010003240000786454600006f180033810f0306000004000012000000180001020003148200c0023300018003000000849f5200a21603012130169f0aa80010004008fa08000c6082011800610409e602401580000000000000030000000000000000000400001000000000000000000002840000000001000001e30000001000000003030000000000000000440000000000600000440100010180082000810400000000330000004234008801d00800240002000183100200004420400000080040df9fef006081800166aed801d697bbbf210760047cec00000280003004000321000000100080880f014f96f44282040062000203000000348020240007eae4b84101380000814f704148080a8e6c00080000000004ba0080100000101410001c000000000000000000000c520300c00000000418000000000001e143400012000000948a0e000068400002ce06608000020000000890000010a4320b8200169a00000000000000000000000000000000000000800000000080000000080000000000040000000000000000000000000c0000000080000070000400000000e0000003800000080000001f300001fff04cbff19fd93bbfddc00de7f7f0000001c0003000006007fffc06c0efff8380e000000c000000c27ffff001c039fdfe076000000100004000000e000400000044000000000000000000008000000400004000001e00000000000000c0000000013e9000003d500002001,0x10080000000018000000000000000000004000a0800000002510240003660000000026980000a000040100051024405a103402d240c80020004010177a00400000009104a000628000000000011148000144dc50a00030000000000000000020018220008c00000180112507861a1c0018400000267010000080200008180000802021000100000040001800000003000040000800181000600003000000100000000205042028100400018d01200100000000800058100400200000000000044000000200000000301a00034020800100000000008000000000000000908004000000000000000000000000000000000028280800004014700192009002000002000000000058000218000000040000002000000000000000020400000600000c0000020008005133200042200100106e64ab9c040840100000000000000004010000000000004000000200080e040000000000003004002000080203800000010408002000850000000200000000000000000000c40000050000100100010000200a3000c0000000000040400000000008004e02c4000300bc20800000001621016000000000000000000000002040000004320020000001000000000000000000000000000000210083825014140000040002204000100040000800340400000040c000000c0000000188a804989100000401030c010000001200000000000010c00a0000000008000100401000000000580006000200000880000020120800000019000040002081104003000f8001206004402420000000000000000020000000040000040000000001600000008000000000000000800000000000000000100000000000800000000080018000880246c008008020000001001c090000250000000f5e1100100003840000000000000000800000000000000000000000000446000c007000000000038000018000000000000000000000000000800000010000a080000000004000000110000100000000000000000000000000200000000000800000000000010000200000000000000000880000008008000400040800005004000201001012000000200001000000000000000800000000000800c00000000000000400300000002020400040400801000800000004080000040010000000400010000000000000010000000000000000000000000000000004a0000000000000000000000000000000000006000001771728008a01400001c8481401efe833f100480680000142000000440000000000011400000000000000012000000001060000900024800000000000d0000001000008a00000032000000000006420000000000110800000002920000000009090000000000000000000000000000000240000024000000000000c00000000002200000000c40000040000,0x818002a00010080500380043419428d1458387690060110818037c00000800100109000007c004000001180450e842040400000000000480185820100001400f71828000110001100768d4000000040000000001811680060a00000000388000cc00610170014000010411250786021c000340000026f2009700001800009030202000840002a4010008400013a00000c00025000004000140000000a01000a0000010008010808080000000000000000690c018000000000000008000000ab000002400000001000480000000000000c00100002000000000010031f2a10022090b2bf687ef02400000801090108000187950c1000000108000000000000000c3c84c800002000208002105d74010060020543060b8000000c0150027b00000000300804817f357042200000980a211000011000202853002c000000000000002008614c4000800ac00008100201140260c10759f8000200000000129803a6270008015d00010102104dc58025d192eb1936af6fe0000580000a79e0000000040080e05886008000000168100200000004000000202000f00000c0000040000800001001080000000000000001510814000a000040000004800c0000000000000000000040000001a85801000002800504000014060183b8000200000600440029fd810008000012000003820006000020100030010003000000044190120a47fe1000004000000002000000330001c643001000809f1004800600012130169f0aa800900000000008000000020018c0600409e40040004100040800710000080001000080060000000000002001000007f9f7d1010000e466dca1fcebd40c01053aee6fed9f6000030021402002400000000a01000800000080000000000000000080000277f110010000380000048002000080000000001802140000020800000218022700100000105000400410804002020000000000000580001000000000c00000000080000004800000040000a008000001010000300000040002000004080027eec438a101380000814f704148080a8e6c0008000100200000010800004001000000000000020082010008001002800000c0201400800000c808100c00000340020808000300000c0000004100040020402c020000800883189202010000230034201cc0111000000048001d0000330002000000004000fefff83667f73ff435ffffe21e7fdbe3f680180000701e0000000000540627840400000006401efe833f10180104400380000000f0000e00100000804000000000000000c20000000f80e02000001c1810000000012000000068003e0600000306027ffff001c039fdfe0760008001000040300600800800c001000000000000000200000000000000080200700c008000000030000000001f0060001000c0c0cda0b1401,0x100800000000000000000000010200080000008000000000000024000366000010000000000020000001000500800082103400c2002000800000000002004000000018002000629800000000018900002144dc50a00000000040003280011000000000000004007c000000000018000800018012c0001600048000000008000112c030000400040000801820001000000200005000181200600000002044100000822519051129001000018d01200100000000000058000400200000000000040000000000000008301a000340208001000000000000000000000000008000000000000000200000000000000000200000000008000002147001920090020008000000001808000108000000000080000000000000000800080204c00008020400001010000000210406c000081000806e642b9c040844103248872c88a49c640110001000108c0080000202c0c0020010000000004048000000200603800000011080000000820000000000000000000000000000c4000015000000010002044120104000c000000020020140000000002a201000c4c00802b0008008448108202260000000000000000010200104000b001832002000000120000000000000000000000000008108020382400014010008100880010000014400000100049800000100280200000000418cfc0498915000040102fc0123395c29e04000000000810028480000000200820040100000000058000000000221009a00002000000014c020000000000240c000000403a0012000000021280000040000000380000000000102000271a0001318110bfec000008220e01050001014800000020022000100010008208000000000000000006400012000606000018000401f08cc181201941c0080001800c04023010310040c02100405a01400304082002041000040000090800002000008000001040010004080000000000030018030006006002000004220020085c011400000840c84ff6b78282040062000200001e0049000000000010238700000005200200000020000000008080001026408044021000010904041210080000000c040001500000010003000040000600006110002000000140001830402a00010a0081e21004120010460c907d9cf54310102000350002440840000280000000000000000000000000001c00353ff19f4f000000080000400000000000000000000000000000000000000800000000c81900001d0308bc20000c002022d21880140330400b036030088000000100200000400000010020000020011cc0a5d02165e1c7fffc06c0efff838000004960150400000000080200020000008005008c014700005980017005008c84094000000000080000000000200001700180b2a21fbffb13c00ffd2fbc2001148080430001120002000,0x1800000000000000001008001020880080000000000000000000e00000000000000000000000000400000003000000c0000000480017780000000000040000000000000000000020800000000000000030000000000000000000018800008c000000800000000040000018000008000800000000200000000000080000008000000000000000000003040000040000000000000003040000002040004000000200000010000000000000010000000000000000000000000000000000000001080000000000000000000000000000008000000000000010008100400001100000000000000000004002000000000000004041008c6c5561ec280010000000000018125180000004000000000040120004000200001000000000000c0004000000000000000000004000000000000000600000000000000000000030000000000000400000004000000800000a00000100000000000000000000010000080000002000000000000000000000000000040000000000001400000008000000000002220080000000000200100400000000000000000028010120020041880000000000000000000100000000100020000004000100000000000000000000000000000400000020001e178080302200000002000080000001104000000000000000000c040000000000000004a000003801000040000000000008000000040000000080080004000000800000000000000600200000002400000012080000004100010020000022000400200000006020200050000000000000101003800000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000040000040000000000000000000000000000001000000020000040010000000000000000010000000000000000000000000000000000000000000000000000000000000007ce400000280000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000010000000000002000000000000200000000000000000000000000000020000000000000000000000000000200001e540000000200000000008000000800000000000000000000000000000020000004000000000000000107c00000000000000000000000000000040080000010000000000000000000000000000200000000000000900009000007c0100400040000504002001800400818004000030000000100002000000000008000bf7f1001000030805020002000000200100000c0000008000201000080000008000400000180100010006000000800002044001004010000000000000000000001f87e1c200500000140000000400000000008002010200840000204040000,0x5a844e156b8b401853d286f337ca8d1c58fc78009121a671b86e48a00f4112a5e04335820500014f82280c2a004004941efc84311cc0b1f62fa91c0a8003a0003f0408144895a003805d561a00e4c16f7422b000240184120962a01e9832441305012a37850b01f027be6dae850e0438240200b57500c4637a00e034008000e83966501200d29220054002467840240182042da1a8002020400cb8048240000251dcfa108821f110069a0cc620ed4f6696e1fe74fd10229bb1d8907678601328a42d303e9fc36fd73070488b0890d0c283082400e911212f900800a0b881014ac44c4081810108965d538094de01e1fc2881a08f6a3f7890a0172012a0e004000220c4c6489b040248a18b237100cd0739e60e00200d2040b3808b147868600a1800268210008171814a4c0d0a0110093918a546078128bed010230d0615b61007460c0c011056000401658b42d060ce88022081f983a1c0e23752a0408001740a014a004200c43400204024da0e6d14e6c9509000e0205d902582048823debb631906873f605ddc3002ea8e0938c00a978240e1d0401df470040d11c6ec0ac8f0a549fef3ae519f6ff8b64036bb67a8f645ad7c8dfdb7fb2fe1fd3259886973d2795fdc11e26bdfa721fcc5da1c0697f8fdd7ff79e4203ce40860bcb8cf8a8383fc320e001c0025802000601019b6768067bf846ec030c84c6a1960cdc4e00ffe200e0126e7081f00b28f3200aa006e400a000018004424000014a0c0c4000000000c81804c14fc030703448d754202010000004400400000002280040084f2bffe000000900000a1fc0eca4208b7fbf000000cd0f87a1b00020400142ad01cda92eb6fee5f0070fcb7f80000042580001bd02cff81f1bdffa7bf00a006423c76d9463e3c00068a7ec0fbc50f2dca5fb83e0e7f2701febe80c060cffde9a7fff9fc00201000030000000f9f0a00881811208421484440ded86800800191ff9d714fceda95fc4da7a3fa6bbfaa713006000108107ce87f9dcffdfcfbe1fd827ff3d7f800011840084444a8d374b08fbe97f7f571904747ede3919f3e81fc27ffa8e6fa9bed49f7df7fd001000e9424f9ee4029dcff17980000200102213543b28216b42e00843685fcd075f37c1d078289fb4199b30000410a3c0764446a08fee089d48e538962000000000000003c000000000000000b3ff19f4f0000000100000001007fffe21e7ffbe3e000000000000000000771728001088248000381800300004c00000802403885908430830000c1076a000000000020000000200950000001008c02104201000208200000202c00000017180020920a15392400000082060002000011019062c0b8b002007144804148623a26b800000000000000021000201a208c909001412000000430c002104021008a4169274d020da1b146e,0xc010200183000000000001000300000000000800000000001800000000400000050e0029c0000a000002080900000000000400070020000000001000060000020001048000000000000000000004000020801100000000000000400780000000000000008000180a080000000040000000000001c008004008280050000c0000000100000020020408000000000000400004400002200061400a8801004010000000308800000000008001000000000000000800004000012000000800080404c141210060c7001d122000400f83e00c050030000000000000000000000000000004020001060200040000000000000000000000000000000100800000020010004000800000000101804080000000020000802040000000a007200600182000b0064002000008000000004000000000000000020000600000008000000002000000800000c080580014060a002080000000a0001008000000002140000000000000000000000000000000000100040000000140040000200000000000010030126000006800000400000000802018000900400110000000040000000000000001441852088850000200000040000088a67090882d02a023ae19940058ce00020000000004000000841800800812000000208000080000100a802000000000040000000000000000000000000000000132000a4000015002414003000010300000000000000000000000000000008000000000000001400600000800012b1000000400000000000000000000000040000001380000000000102000401a000121851008040a1808220f01818047dde1fcebd42cc0250814001180e00700080000000000000c802011000606000018001400300c4181009940c00a1001800e0400301001a006c06180005e01400b361f20000618000000404b200044210010d06010145167eade01d697bbbf21040018031806006000801020220382005c018440000041c9206803c001010000300001041e00798004080000140307e000000520000000002000000000002002002660417c039800000900400216000000002c86010158000003d0000000606c7fcbfefdd808304178c808101a2a082a0001800081e0b00012001660080c0e0260831803889437001274207004240400000000000000400000000000000034000040900100000083ff3ff41f8000000000040c00000000000000000010000d000043092000000202b8200000004812511548000319500063270ec85800008001845ff93bbfddc00dd4000003019d2484e0053591400000010000003028600e456cd40204100000000000000000e000000084194100304dae9958000084a0c861000bdffa85e2f7fd6fe00004013b80009aa88000040000000040000e0154cc0640808c820e0c880,0x100000000000000000000000000000000000000000000000269800188000000000008000000000000000000060000000000001000600000020014000000700000020000000080000000000800000000000002000000800000000000000000000000000000000000004000000000000000000000001000000000000000000200000100000000000000000800000400000000000000002000000000008000000000000000000000020008000004640e204400058f000019800000000c000000000000000000000000000000000080000000000000000000000000000200000000000000000000000000000000800000000000000000009c000000000000000000000000000000000000000800000000000008000000000000100000300000000801000000000000000000180000000000000000000000000800000000000000008000000000000000060000000000002800000001000000000000000200000000000000000000000000000000000000000000000020000000000000000000000000000020000400000000000000000000080020000000100000000051a860900749be8000000000000000000008000000000000000000000000000000000000000000000000000000000000001001000000000000800800000400000000000000000000000000000800000000000000000000000000000000000000400000001000000000000000000000040000000000000000000000000000000000000001030000000400000000000000000000000400000000020000000000c0000027040000043021000005e1f7d10002006428000801000001000021001000000200004000402802580002040e42000808020000000110011100080000800280000000300002404000000001800048200000100180000000400000000c0002c110de9fef0000e183008004000a0000000000200104000008000002102100080010080000000000840e109000400000000000000002000000000000200028000000000000100000000000000000000088001000080000000040000100000000a000000003d2780062000401ac0020002804108004000000008000010000000000404000040000020040050400080000208000000040080000400004000000001000000000000000000000000000001c000000000020fefff83474004008000000000000001000000000000040000008000000060400000000080c0080000000812020020912000211088018000049fff04cbe59800040000200800000082c000008000838000400000000000000404080300001000000c0000000000000000100000400002000000000202000048000210026fff000000a000000800000000808816000004000000000000080009000007000000030001000300,0x7a47b11ea96743e27ac2d7808002552e224878065605f400fc7a6751ff0088c5a002cc81402fe3cb07d866390a1339b0380000bc2c3310000505062f408485b08c0d3f42ea16a58d41922e9e5ff01261009c90222c096788d569b5fe05445aae03ae045c87220be0ba000800102905a075a49e70000901a9485b71c4bff777c840411e4afff0f2d8ff837fc3985bedbc23dd9801a77be5ecfb9f347813cbbb4fd880201be6e8744f6f824f3210f00b0890000000302ea580000052389821044d71b908fc14020002804861370022c06310c20dbe004c6de1060641c404466f4852b010006000ed369a2a47e6220f21c22796e736015c0024208e0000800011973405b3339b6447a5c02446480babe3a18c418b0f8d4729f3f407e04a184971fd5a70fc0385e906a982cf5dff6f5f3eeeec00000000010000000cb54803160002998a092b2beee213133fe104091220b1317fc5a260e6858b55dc02d6d47445888e5e7bc22bdfc11cdef923a5b00200000000000001f139a226e80001a37cc00001864180040938003c7fc1d41e1971ff0003d7d1a1f93a21b0fd424660001b7060942200004000600000000004800800100000000120000004000024500870604008400000004002000000002000000200000080000024c4213e1ff4340003134540248e1f573df083fdff801202000000080400800000c2180002000002915f007c7a1fd1e98f4e07f6d80cfc85cfe11bcf5fa7f6300a9db7de9601e1e09e8407556b3e87ff3e309fcdce0dbf08be5059fe9f019bbbda83efffb957f8afe40054000ffff2f49ff984003f02588c6400000060000200400649020120200010e000544008000201d84004826bfd7f9827ff120218000f0002000c004ea4e08200202562000050008640000000080800020cf0000089080000374380000001040442641a394c03ea8006000200084682600000170082000002124926300026000000c60012b4000135000000040d51280200000002d001280000000000000000000280407d000000016ba83420c0800000000000000033038121d40004588404050d650107040a63430812c0001f068830601b00420002807830010000006c20c417c0808900001811000ba0002000084396002e080344300200000a01023178010b90000b79841033feeefffffffa783e2ffffccffe1ffcec00e2000000007b564008002d580001de1802000097fe7ffff8f81ffffe08e802bf6576bcbffe27a74bb210130c003c35d94776a6bd46f74aba9cf0f36000f6ebe51a00684402036adc40806dd6f9e30d6c2d9b799780003d8121000006f1ff775f61eeacde58000077c39840200001efa6ef7c1f9ffdd6dd7c5dfbab6f6da2ed800042005701d08021000581a3db66e6fdbf5a04000e80f30021043d6fddf977978b39680060887e,0x7bc7b1bea95743e37afad7d38d177fff7ff3bf06d605e410e44d9351ff008845a002cc87d9effb4b07d866390ac3d9f2e400001e3c7338e0b55d063f4085c5b6fd8f3fe7afd6a48d5ef2fa9e5ff02fa1009c90222c09e788d569d5fe26ec5bbe2bae067df7220fe0c5000800102f47bc7da4dff4baef79af5f5ff1c4bfff67d15ddbfa5fdf7752ddffe3bfc3abdbfdbc23dfd825fd7be5eebb9f347c13ebff4ffaa2a27c7b69c3f66f824e3210f00800100000003026a580000056789879f4fd746508fc04020002004861370022c06316ce7dbfd16e6ded06fe7fc44696fc585ef010007000ddb69fff6fee276f7ffde50e9d1e011c0024208e0000800011973dd7bf339b7c4fe5d27ffe491cafe729dc41eb6f9fdf2dfbfe0fe05affc97fff5e70fd079eea7cbef3f87b2f24f749ee5c00000000010000000cb54803160002b9ba9f2bfbeefa9f13bfe9244bfaeebf1163cfc7ff67f5e7f9fc8afcd0745f8acf5fef422fffe32b9ef927a7b00200000000000001f539fa26fda7dfa37cc2174dcf6f8ffc6970003c7ff7575f6c71ff46c7f9f1fefb3aeebbff9f06629c7fd0fe94010000051ae60900749bfda559a5709ba53c010000000000002cda677968c2d86a023ae1d9469fade2a000000002d1702e914ae1e7cfb1bf79f63d637713dddfe4cfdffe3ff283fdffc01202000000080400800000c21b395e3feb6299fb7f9cefdfe7918fff47dcd38fdc854fe57fcf5ee7f6700e9ff5dffe0fe1e09e8407557ff6fefb3fff1f6f0ff9f70faa7c79ef9f019fdbdf83efffff7ff8efefff5c7fefffffff9ffbfffffffda79df4817f21fffffffffff9bb9237ffffffff3fffaed159013e0fffbffb7defffffffffff7ffdfd3ff7fffdfff7ffbeeee3ffffffdaffffffb8a1fffffffffffffffffdf31fffff7fffffffdefcfffffffffbfbbdbbdaf9ffa7ef821ffffffff66fcfe815527ffffffffffdedb9b7b831fffffffffbffed5ffffecffffffffbf7feef2efb0694bffffffffffffffffffffffffffdffbfff8153bc7ffffffffffffffffffffffffffffffc7edeeffffba77bfbfaf7fbfef8fbf59cbeffeff0d87ff9ffffbfe5fffdfffd7fb9786b41963ffffffbe87f7f7ee1abfffffff4ffffdffff7bfefffd3f7fcbef8e636abfffefdfe9ffef4fffff49cfbefd3feeefffffffb79fe2ffffccfffdffd0c00fffff01ffffca980bffffca00001fffffdfffe97fe7ffff8fe1ffffe88fffabf1b8f433ffe585fb44c101fffffefdaeeb86fdfc6b8eff4cd630f0841fffb341ae4027ffffdfff72380ffff2f261cf393fe6c866980003ffffffffff90e7c99a09e1fdf21980000ffffffffdffffefffff183e060fefb2083a23ff7f1905d101fff42007fffffffdefe07fe5d6413f9f640a404004fffffffdefbf69fe2028869f7e69600000010,0xdc7a6e43d689bc1c8505282c72e88000800400f929fa0bef03800bfff0fffffa5ffd33782610043fffef99e6f52c060d03fffff9c39cc71f4aa2f9cfff7a3a490270c01810295a72a00d0161800fc03fffffefddd3f638772a960a01d817a441d451f98208ddf01f00ffffffefd0b843825b200b45108650a0a00e3b40008826a22401a000080d22001c003c44240243dc2027da00041a110462cb83ec1400b0055d5d80001600007ffffffdef0ff7ffefffffffffff5affffffa99f67860b028a02f703fbfdffffffff9ec8ffdd3f9ce93182402e919212f901803bb92900a7a10fefff8fff025de0009011d8908000186100c1ffffffffdf71ffff7fffee68c22841ec6483b01a2d8001b6e050185623be1490e020d20401f05fa500368000a18f02f8603481400c0000009000801103fffffffffffffffff34ab7fce9fffd464560d404110560ec4016dbb4051140ce80301800180a10020175012b8ba07530a0003dd0001cc02106d858fffffffffffffffffe2ac605d90258205c833de8b2309070039687ffc3800828a0808e00b938000e0024c510440020399d63800f006fdcfffffae579f6ff8b6406daae5a9f645ac3fefffffffffffff77590f6f77d2fd5fdc51e66bb60521d5fffffffff2e8fd1eeb51e18304e408009c29c80ec22201b302000c00d7c02003fedfdfffffff7fbff7fffff3dfcc6a3c0149d66008003002008027000b800247003fa301a8030a018098ff160082001f01e1f617bf8aa80010000c0006000000200f00183860060fe6004207befffb957f8aff40077800ffff2f49ffd84003f0000ee6f7e80de6000020040000d6fc9202000102000056eaefec3f1d80000006bfd7f9827ff92001ac00700000004000fb5fc82002000620000175e8640000000080800000010000009080000164080000001000000201e3f4c0bfafde600020001d6b277eaad970082000000000f2677ce26000000c200001400000500000000055038d304f96b42d001280000000000000000000080007d7eac43816ba83420c0800000000000000033000000c400000000000005610000000000020802cf279f008830200100400000003eb795be69c06c20c0004000081e5418110000a00000000003860002000005371bc9540a00003018000090000018800013feeefffffffa7e3e2ffffccffe1ffe1fffe2000fe00078003f48002c07ffffde1800000097fe7ffff8f81fffff7fe802bf8106003fff80070001fff30c002c10c80066868400e740880000005e00f2200001fde844000362003f806d06200001002c080001fffffd8121000000007c1100000e8c003fffff77c39840000000efa6e1000000fcd20000003ba3610000006000ffffd701d0800001fd80014002e0f40001ffffbe80f3000000340fc0000001832000fbffdfef,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000800710000080001000000060000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100005000000000000000000000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000c0111000000048001d0000330002000000000000000000000000000020000000000000001680180000701e0000000000540000000400000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104002000],
[0xf9d62bb280714b9d1afa00534d972ed17db3877eb6ccd198dc7fff75ff0bee55a1fb4c069fe31cab07d9193955e9fdd6de10373ad272ece0b95d4e3f577b404f718282bf55e0a1f29f68d6902401bde100bdc48c10a0a6b08a09f5e237bcdbb0edaf8f6176ac0600ff84192507a65e1c19ba4d84bae6fa16975cf1f00dd818393dbbe4bd26c7a6cdf26bc01833fb31bb059fc525fa9c3c13cb43347f04e3dc302262927f7d95bfb96f925f339df128011791c058303efd80040074f89878fabd75dd2480000109028cf87b370362e0e3c78f7d37d12e810c06f93e3172f093930d4bebf787ef12d485d5ac189570de3dd2f97ae9091c0076c1008c6c5561ec29cbda4db39a780bda1b5bb90dd76fc4ae50217470f2f82dfb0ac87716e7b97fbe067e01975b37fb577137a6f80ba8f511b06e752b9e07ed7012f248872c88a49c7e319614d4a4b88dec9408a34ae8df4e261cda759fa5f4edace288ab2f83ba627101949dc42032b76104dc5ab25f192eb1936af6ffa5e47a2435a7dfb57902174dcf2e9ff8696a2238ed37d75b7f72fa56c7ef31ff23e4cfbbc6dde8839d7fa3ff45ab6010851ae60900749beda559a5709ba53cb62025004901e02cda677968c2d86a023ee1d9469fade2b3a25e3f96d1702e914ae1fbfbb1bb67e239737d469e9ffcdfc6ad3fce04002439acfc649895f100073913fcb17b395e7feb63a9a47ff55fdefe7d8f714bdb0f8f33f0d21c65bd03504e7fe42242207cbe7313237bf9abb4ddffdd3ecfaf72f5f7cc2755afa71d01fc2461257befffb957f8afe41054000ffff2f49ff984003f01508c6400800060000200405e49020920200010e2325440080003f1d8c034826bfd7f9827ff160218000f0006000c044ea4e08a0c201262001c500097401010438808235a0cf0011889080014374380010021658442641a394c83ea8006000200004682600001970082000002023926300066000028c6001254000335000041440d50a80200000002f821680620002000000020580280c07d000209817bbbb420c8b4f704168080a8e6f30b8121d4000c58203d8105650157412b61c20802f2d87f068830611b0062300e8679786b41963fec20c4d7c294bd01abf811003ba0a0e800288796006e0066cef8e636abfa0903b178011b9020bf398429f3feeefffffffa783e2ffffccffe1ffc4c00e20000000078000008002c000001de1800002097fe7ffff8f81ffffe08e802bf0106083ffe0707000010130c002c10c800e6868401e74088000004c000f22000000068440003620000806d06200001002c08000180003d8121000000007c1100000e8c0018000077c39840000000efa6e1100004fcd20200407ba36106020a100042005701d08021000581a3408ee0f4014204004e80f3002104340fc0142111832001e1e338ee,0x1800c20068462600057808000502e024078804001240420000000000000800e0080800004e3401000600000000020000000802000100004020000008004800405394028000405000020065b500000120010726c0941085560001c0040000e0200001c814209e00000000000000000004492300001010148010604b023670040401242980050000d802f0008000604220018000161418430bcc1801300214ec8802800806840060000200062000308c0400000008102393a110800000104400020087d9402000000070488b0890d0c0040000000506ce1000641c404066c4852b010087800ec221a2a43e6220f21c2250685162240058834fe0192809013961405b20000040425c0244660088023418c448b0f0403000074278008184000011980fc0084c804a880885907645708ee4c81080000500006000cb54803160002810800290b000002132be104011020b11163040020400000110c0250d02400808c0829622bcfc1081ef823a5000000000000000000000080000000000200800000000100040090000510000000000100000000c200c00020000022044000001000a010000b40000000040000000000000c0000000180025f34000040000000000000000000000000000000000000c00000020000001000040000181400000201004000001112c0308b7ddb8013020000080e47e080000042800000000010041300080000008210860400c0108c0124a01840102b31800add31de004180e09c84065401220002813010050a0023188a101880ba019a98d88000000000020000000000000000004000002000020800001c000000080000100010000000000000000000000440000000000000100000000000000000000000000000000000000000002500100000000000004000000180000000000000048000000060c800000000000000000010017210013c00080000099552684214844408104008003180000200000000a000000800001000000100000b0694bc000000000100000000000000000000028151b47e0000000000000000000000000000000000000000048400042800000004000201001000000000000000001a80010000000000000000000000002000000000000000001400020000400000010801000000000000005400000000048000420290080110000000048001c0000320002000000000000000000000000000020000000000000001680180000701e0000000000000000000000000000000000000000000000000000000000100000000000000000000020000020000000000000000000000000000000000000000000000000000000000000000000080000000200001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000700,0x20010004900000000008000000001000000000100200000000000000000000a1004120140080010002286040a02020020c100040c090000000020008004893088180400821600084092082800a0020001000001811600060010000000010000000060000801400000780000100901a164010040000800a800820008020480c00000080041300810000010c38000c800c04020000402806804000000a01802811000000002000040800000000000000000000000000000000000020000000000000000000000000000000000400000001000008820000000000000000001002000000400001001000000000000000000080000000080000000001000000000002000000401024000000000000000100000000000090440008000004000028040400100000000000006400000000000000000000000000000010000004000000000820902204a4210000000000002000000000182400a0102401000040050450802564200101000008001000000002000000000000050190102c800000004400000004000000000000002c028040000050000100000181a0040390002200000400010000000000008000000000000020000000000005000000000000000000000000000000000000000000000400000000400000010000400020400000400001041000100084000012080000000018000020000000000000000000000000010480002200101000008000410004004094102024c84800011008c008200000c400000004a00002000000008000810002040406244024106020400000080040001808300000000000000038000000000020000000c00017000000000001000000a0000002400000000000000000000000600004000250000a1200002800000030040080000800028a1000800000001000000000400000000000000100000000000000000010000400000008000000000000400000001000000000000400180016000000000000300000006c000000000000000700000000090000000000002c00000004000001c0000000000021200000000000000000000000000032600000000000000d000000000000000000000004580000000000000000000000000000013000000000004000008a0000000004c000001a00000000000000000018000000160000000000040000400010000000000001000001000000000000000000000000000000000000000000000000000000000000000000000000540000000400020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5843a00ea0030062000053808000500e024838000001240020000351f0008840000080800004e34b07c860200010002000000018201010000400000f4080048004050140080000050000200608400021009c90222c092108550000000004000a0200001801020100001808001000000000048230000101014801000480236000404010429800500009802f00080004042000180001614180309a000010002142c8802000002840066f824e3000000000000000013026008000000018000104400020087c04020002004800400000000000000000004060e1000241c40406244852b010007000cc369a2a4366220f21c025068516011c00240000000000000000100193200004042400240640088023018c408b0f840100007005c0080840000118008c0084e804a88088590724570aee4c000000000100000000000000000000010800290b000002130be104011020b11163040020400000100c0250d02400808c0829422b4fc1081ef823a5b0020000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000000000000400100000006000000000048008001000000001000000000000245008706040084000000040020000000000000002000000800000000000001014000002010000000011000030807c1b801202000000080400800000421800020000000001000800000000000600000000808100000840102010000a8531c0000180e09c8406440022000200300001020020088010088090018a18c083efffb957f8afec0054000ffff2f49ff98c003f04848c640000a1e082ea0140002b923560214290200006d159013e0fd80000006bfd7f9867ff12911800070a110144000ea4e08200200062000038a1864000000008180000031020204908000016408000000d0000002a1a394c03ea80060002000046826000001710820000000009263000360020c1c200001c000005480100801550280200000002d109284000000400a001000000a0207f8151b47f6ba83420c0800000000000000033000000c400020000000055610000000000020802c0001f288830288100400280003a30010000006da0c22840010a200019510200a00c0580100ba60202000824300200000a14003618008090000018900013feeefffffffa783e2ffffccffe1ffc0c00e20000100078100088002c000001de1802000097fe7ffff8f81ffffe08e802bf0106003ffe0007000010130c002c10c80066868400e740880000004000f22000000068440003620000806d06200001002c08000180003d8121000000007c1100000e8c00180000f7c39840200001efa6e1000000fcd20000003ba361000000000042005701d08000000580014002e0f4000004000e80f3000000340fc000000183200000000000,0x2001000092000000000840000000120000040010000000000000000009411004000215940080000600006000a020000202048040c010000000000000004813088084400a21600084092080800b00204c5400001811640010060021c0040000400000004800020e400000000000901a064000040000800a800020000020407c000000a0041300010000010c38000c800004000000402806c000400000008020d100000000240004080018000000200220000000005400000810c820000000000000000004044027020000000000000001040008820000000000400000001000000004000000001000000000000000000080000000003200000000000000000402404200001020001c00040000000100000000000090600008402004010000040000070200000000004000000400000000081085440281287400cb5480316000280820902204a421000400008000200000000018240020102421004040050450802564200001000008001000000000000000000000050198002c800000004c00000004120040000000002c000040000050000104400581a200039000260000054008000032010000000000000000000000000000008028800004a1a8000000000000000000000000000000000052000280000000000000404000400004400001041400000080000001081c000400009222200100802240104000000000000105a00002001010000081004d02044040de112024c85a0000000801e82000000000000104b0000200000000c0808114022405062480001801a00000000800400004a8000000000002004000a006a0800108140000000000402010000000000000101010800000000000000000010000000000001280000000000000000000a030021016500020200000000400c080040080120008082002003010000000014000001100001000040000000000000080000000000000000000000104040000000010002000000a002000000180001000100000b0694bc00000000000000000004002040000000000000000000000002000000000048001000000000000020008c001c8800040004000a2100100000000000048000001804000000000000000000001000010200c00000001800001000008040001800081112c8e436abf0600000000600000800c0001000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000400020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000002000040000000210400000000000000000000000700,0x4000060000000000000000000000040200000000000000000008000000000000000000000000400000200000000a00000000000002000200000000000380000000400000000005300000000000050400000060000000000000000000060000001480000000000000000000001100000000000000000083000800000000000000000000400000000000000c20020000000000000200000a31000800000000000000000000001080000000009000000000800000000000000000000000000000000000080000000000000000000000000000c00000000000000482000008000000000000000008000000000000000002240000934fe01928090139600000000000040000000000000000000000000000000000000000000000000004001000000000000024000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000010000000000000000000000108000000000000000000000000000000000000000000000020000000000000000009000041000000000010000000080008000000000220400000000003000800040000000000000100000000000000040000000040000000000000000000000000000000000000420000000000000000000000000000800000000000000000000520001230000400000000000000000000000000000000000000000000080000080000004200000080080000000010a000011180c01000004000000000000000000000010800000020008000000260250060004000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800318000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aae0000000000000000000000000000000000000000000000000000000000000000004000100000000000010000010000000000000000000000000000000000000000000000000000000000000000000000005400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a20000000000000000000000000000000000000000000001e1e338ee,0xa0940b3000504b9c1aca00134d9726416898007eb6ccc198c44808240f0b7615a1fb4c0486231c20101119195539dd9686d03700c222e4e0b91d4e20177a004b2082823e1160a0f28a2852900401a8000021448c10a006b08a09d5e23690dbb0c5af8d4036ac0600c484112507a21c0819ba0d84bac2e212915c71f00dd008213dbbc0bc064006cdf26b801802fb31bb059f8525f01c3c118b41347f04e3dc300262927cf8158180001010039df128011691c0180000fd00040074a098200a0d70012480000109000cb07b370362e0e3c5835d36500c810c0611043130200083010b2bf78fef22400000841090108002106100c108000052c1008c6c5561ec29c28848939a78039a1b08290cd06bc0260021141062e029fb00c8371641b97bbe027e0197581481400000002800008211006e752b9e06ed7012f248872c88a49c5e21001444a4a801ec1408a3480053400600d2100824d4e100c088a12b83a0603000801dc00032a22104d858025d192eb1936af6ff81e46a2431a5dbb57902174dc7049cd069622238ed07575b6c72fa56c7e111b401e44eb9c61528839d7f83ea41886010851a860900749bf92551a5609ba53c360024007901e0088a6f090882d02a023ee199449fade2b3825e3f94d1702e114ae1faf1a13b61e0303311460e027c9f46843dcc04002479acfc649895f100073913fcb163395c7feb63a9002315cb5eec118f400bf0078e1370521805bd02104e3fe020002134be7313237bf9aba01586d93e002fc0040384200183870c01fc20012078100000000200009000001000000040000080000150001081400004000030004640000000000002c230529151013c0e00c0348200000000000004022500080006000804400a000808000200001040001100101003800023420ce0010080000000210300010020040442442000008000000080000000000000000000000000000202300000804020002804001240000330004041040800800000300000282050062000200000402040024040000c020800101380020834f704148080a8e6c00b812110060c5820040100041157410a61c00000000000060180411a0022300e80400000000000008304d78294b500010000203b00a0e004288410206c006658000000000189030160611b0020bb214429a80110000000048001c0000320002000000000000000000000000000020000000000020001680180000701e0000000000000000008000007000000000000000000000080000001000100000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100004000002000040000006000200000000000000000000000000008c0000014000000000000000000000001421000000000000c011,0x40000400800000000000000000000080081000040200008000f401004600217800000014e8228042000000000000c80000080000000090008000280000104000000100000000012000000016c64000000040000100100200000100000010108008002004002000000000000100402000000000000080060040000000000001000000080000000000000000401000001000000000040003800800000000004800000000000069a000000ed4f6206e3fe54fd00040812e8000000000000002000399fcb6f060070488b0890d0c000000000000100040000000000000000004000800100000000000000000000000000000c0236380000110000808004000000044000000000000002000000010000c0000000080000020000000048000000000600000000000000000000000000300005440381281410000004000000000000000000000000040000800000000000000000008000002000400000000000000000000000000000000000000200000000000000000010000000048000000100000600000000003000008000084000020000e00000000000000000002000c0000009fe730000800040000000002000c000003c0bfdbbf82fe1fc00000000000000000000000000000000c1da1c068040200001010000042000000c000000000000200000000001800000601001b676800bbf846ec030c8000000000100400000200000000508030000070000020000000000000000040000001400c00400000000000000041004000000000d000000000000000000000000000000010014a0100000000000000012a006c8400020400000808004512193290344001428101030804004000300000000000000000000041b900000022300040800000000065094000820600000008404c48015188192304a0a240208305001000c8140c0181100a000000000000000030000000000995526842148444080000000100004122c3000000000200080899008110000000004000000008004001000400208500204020200010000180000000100200000002004800100000000000202204080198f000040000010820000000000008040488801a9807800601486a41963f80001228010302e40000409a00141c0f089008001a00001820000000000074148601068004880482100000000000000000000000000000000000e00000000000000000008000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000200000000000000000021000000000000000000000000000000000000000000000010000000021c0000,0x80000000000000000000000000000000000000000000000000000800120000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000c000000000000000000000000000000000000000000000000000000102393a11080000000000000000000000000000000040400000000000000000100000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000004000000000000040000000000000020000018000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000400000000000000000000000080000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000c0000000000000000000000040000000000000000000000000000000000000020000000000000000000000000000018000000000000000000000000000000000800000000000000000000000000000000000000000000100080002000000000020040a0000000000001880a18082e90000000000081000000800000020040001c0000000000000000640000000000000090101020000000000000010001008000000000000000000000000000018000400100000600000006000000000000010017210010c000000000400018011000000000000000000110000000000000b00000046001040000000000000000001008000000000008200001800008000000000000000020000000000000000000000000000030000000038000000c00000200000000032d8602040000000000000000002000000000001100000200000000001080000000000c0000021800100008000000000000040000000000000000002804000000000000000000000000000000000000000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000018000000,0x52844c1168830018535286c326888909527870009121a631bb7f48a0060002a1004002239d00084880400c2a0c42049592f804311c40b1f42e091d0080172045360008144895b0035458541a00e55da28022b000240984020862801c92a2441385012a34010901b3b03e6dae854e2568200600b45341c44262088034008101e82042501208fa1220014402475040040182042da0a80020240000a0048040000251d458385823e39102c00c4000cd4d4282e3fa2ca00004640e2014767def1b28fded3006bb8f48d530080000c1412102a3ca2418fa31212f9e8ba0acbd89314ac4400000000108965d538094de05e3dc2987a285420da000a0162012a0e0000097204486481b84024d3909327140c98739a60e0101896040b1008a1a6040400a400024823037a177937a6d09ba87500b110828021800008ac01023090615b612054f6c0901115ec00801650b6ed8c0ee89c286d97912a1cac23710a04081a1741a1148004200c55400204024da0c6d14e6c9509000e0214d9065a2448823de8b238ba432b960dddc2003880a0938c00a9380e284b0601910600c8d11c628028150a670cc42ae511f6fb8b64025aa45a83645ac3084d50a082b40513259086973d2795fdc11e26b960521d48188100412a8dd16ea50e010a5cc0860b8bcceca8b0bd8260a029020240020002400192454000a81044c8020804c6a180148c42a4dce014a0126c6031e00b2841200a0006e000a040004004024200490008040000000014c8790440cfc032f1f44887542c2011000004600500100046280040122528fff0000d0b00027055c090237389623f5e1375148aada0846dc28fdebd641ccca10aa2bec000273fcb7d840280619800a844c2fff054c8feb17bb1511c7592d6889d6de1875e68b7afa3b476a654a4d00b5e4536d37ceac8ac1f36ebd29a7aad91e4c6b32c140de97ec1fff7b97d926aac00ac697bbbf5ed8691ce4e089edd1439ffed00fdfcc2b126ae3ae2ae57fdf4896b4106d607b9deffdbff5d3adf87bd1f1f8062ac4200844449cd354b08fbe97f3757090cf47ede28d9d1a353c262029a2aa8bad4941cf7ed0d2780d1324b1664e505c87179848794be69c0124c29001c68401a5406a645c44b4310334730484590f780010719c9540402a8488698646b57400429460000000000000107c00000000001c003b3ff1dffffefff87ffff77ffd1fffffe21e7fdffde000000000006000001f717f800fef9ff8001dff8ffffefecf3ffd3ef37ff99797bff18be77ffffffbfff0ddffffffd97bbfdfc9dffff7f92f9dffffeffd3f7fffe7fffc27edeffffffff83eefffff173ffe7ffff083c67bfdffffe10591effffff032dffffbfc45c9efffdf7efffbdffa8fe2f7fdefffa7e5cbffd1f0bfffdfbffb17f0cffdefbcbf03fffffee7cdffe0c1c0011,0x52844c116a830010535286c32688890952fc70001021a6319b7f40a000000200000000239d0008000040080a0d42049590e004311c40b1f42e001d0280152045360008144885b0035458441a00e55c838022b000200984020862801c92a2441384002234010901b3b43e6dae854e2568200400b45341c44262088030008101e82042401208fa1220014402475040000082042ca0a8002024000080040040000251d058305823e39104400cc62000308c00000068000000640c0014767def1b28fdcd3022200400d130080000c1412102a3ca2418fa30212b9e8ba0acbd89314ac4004000000308965d538094de05e3fc2987a28948098010a00620122060000097204086481b84024d3909327140c88739260e0101816040b1008a1a6000400a400020823037a177937a6d0dba87700b210828021800008ac01023090615b612054f6c0901115ec00801650b6ed8c0ee89c286d97912a1cac23710a04081a1741a1148004200c55400204024da0c6d14e6c9509000e0214d9065a2400823de8a238ba032b960dddc0003880a0930800a9180e204b0601910600c8d11c608020150a7700000ae511f6fb8b64125aa45a83645ac00000000000000013259886973d2795fdc11e26b960521d40400000012a8dd16ea50e010a1cc0860b0bcceca8b0bd8060a02902024002004400000000000600000000000004c6a180148c42a4dce094a0126c20b1c02b2801200a8006e000a140004004024201480000080000000014c8790401cf80b2f1f44807542c20110000046005000000462800401a7f28ffe0000d0b00027a5fc0bfff7389623f5e13f7fd8fafe7f46dc2dfdfffeddffdf90aa2bec00027ffffff84028063d800adffc2fff85fdffffb7ff1511c7dbbd7ef9d6ff3c75e79b7ffbfbff6f6ffe7ffebffe7f6f37febe9af1f3ffffe9e7fffdfc4c6b3ac140de97fcdffffb97d926aac08ff7dfffffffff691ce4e599ffdff3dffffe9fffffafb3fefbffaafd7fdf4896b412ffec7fffeffffffff3fffe7ff3f7f8062ae4a009457cbcd3f7ffffffdffffffffccffffff39d9fffbffc67ffa9e6fffffdefffdf7fd0d2780ff724fdffee7bffffff9c48794be69c0135c3fffbffff7fa5507ee5fff4ffff7f3fffc78dffcffff690719c954047fef4fe69fff6bfffbe53dffa000000000000107c00000000001c00353ff1dffffefff87efff77ffd1fffffe21e7fffffe000000000006000001f717f800fef9f78001f8f8ffffefecf3ffd3ef37ff19797bfe18be77fffffb3fff0ddffffffd97bbfffc9dffff7f92f9dffffeffd3f7fffe7fffc27edeffffffff83eefffff173ffe7ffff083c67bfffffff10591eeffffb032dfdffff845c9ef9fffdefffbdffa8fe2f7ffffffa7ffebf711f0bfebffbffb17f0cffffffcbf03febdefe7cdffe1200c000,0xa6bddf7d7fdefffeffcfffbffffff76fead438ffffffefffe7c808ae0fff673ffffffffde63fff64e837ffdfff2fdfbfa73fff45efaff7ffffbfffe0bffebffbaeffff7ebb7ffeffeabf7bffdfffea1efe637fffffff5fffffffdffffed3ffffd7fffddebfffffffc4e7f7fffffbbdebffffbfffffdbe7fbf9ff7ffffff7efe7ffffdbfedf785fffffffbfffceffffffffffbffff57ffffdbffdffffffffffffdffffffc7a7fc1c6107db0cffffffffffeffffbecfc1ff7fffffffa7ffa70f4ffa23fffe6ffffffd7fb7fffffffffffffdf3dffe7eddffffff17c5ffbd2f6ceff3bf3ffff7ffcf6b7a2ad7f7fa9fa1c03d6785d7dca3ffd3fffffffffffffffff6adfadffffff7bfffac6ffef8fbfb77afff9f9f6fe7fbfff5ffbfff59fffbfffbfffffffcdc85e88ec8592fb45788ff4f7ef7fffffefff9ffffffffffffffffdfef69ff6fffef73ff7ffffffd1773f1dfe3f79a687edff353ddfff5fbffe5fdbefeeb7ffbdfffeabffffbfd4ffdffffffffffffffdbffeffffbfdfbfffffffffff7d5fcd7fff7ffffffcf7fffecfffffffff1dfb4ddff7efdff373fffffffdfeafbdceffcbfff9fffffffffeb7ff7ffefffffff7fdffeffcbffffdbaff78f9fbff7bfffffffbffdffffffffdffffffdffffff7ffffffef5ef7ff9fdf6bf93ff6f627fbf7fd6fdfdffffffbfffffffffffffffffffffffffe7fffdffffffff5ba31f6b7fed93ff4ebfd4f7fedf7f7ffb9ffffebfffbffbfdbdfeb7ffffffffffffffeb3786fbfe307f4d0e0bb7f8abd3dfeefffffb9ffaf800004628004013a52bffe0000d0b000671f5c0d023739bffffff9f7d14fabdb886fdfe8fdebd661ccea3bff7fffdfe273fcb7d840280659800e844e7fff0f4e8feb1fbb15b1f75d6de989dfdedafff68bfafe3f477a754bcd00f5e5d36d7fcfec8bc7ff6ebd2fbfaad91c4c6b32c157ff9fef1fff7b97d9fffffe0ac697bbbf5ed8691cfff88fedf1439ffed02fdfcc2b5e6be7ae2ae57fdfffffffd06d617b9dfffdbff5dfadf9fbd5f9f82fffdf7fe844449df354b08fbeb7f3757090cf47ede2affd1a753fbe2029abaa8baf5941cf7ed3fffe0d137cb1664fd05c8717f87cffeffffff92cf29001c68401ffee6a6e5c45b43183f4730496591f78093cffdfffff582b8c887f8646f5744046b464000000000000107c00000000001c00313ff1dffffffff87effff7ffd1fffffe21e7fdffde000000000006000001f717f800fef9f78001d8f8ffffefecf3ffd3ef37ff19797bfe18be77fffffb3fff0ddfffffff97bbfdfc9dffff7f92f9dffffeffd3f7fffe7fffc27edeffffffff83eefffff173ffe7ffff883c67bfdffffe10591eeffffb032dfdffbf845c9ef9fdf5ffffbdffa8fe2f7fdefffa7e5cbf711f0bfebdfbfff17f0cffdefbcbf03febdeee7cdffe1a1cc011,0x58422002800100000000000000000000000000000000000000000351f00098c0000000000000001b17c800200000000000c000b8001000000000000f4000000000000000000000000000000000000021019c8000000020000000000000040000000000000000000000180800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000ef824f300000000001000041303e0080000000180000000000000001900000028048000000000000000000000000000000000000000000000000c00008000014800000000000000000000000235c002c0000000000000000000001200000000000000000000000000000000080000000000040000000000000000000002000000000000000000000008108000001000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00200000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000004001003400060000000000480080010000000802001003400002450007060400840000000400200000000200000020000008000000000000000000000000000000000000000000000000000000000000000000000000018000200000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffb9d7ffbfe400d4001ffff2f4fff984003f00008c64000000600002004000090201202000102000044008000201d80000007bfd7f9827ff120018000700000004000ea4e08200200062000010008640000000080800000010000009080000164080000001000000203b394c53ea800600020000468260000017008200000000096e300026000000c2000014000005000000000550280200000002d001280000000000000000000080007d000000016ba83420c0800000000000000033000000c400000000000005610000000000020802c0001f008830200100400000003830010000006c20c000400008000018110000a00000000003860002000004300200000a0000301800009000001a80001ffffffffffffef83ffffffffffe3ffc0c00e20000000078000008002e000001de18000001fffffffffff9fffffe08e807ff0106007ffe0007000010130c002c10c80066868400e741880000004000f22000000068440003620000806d06200001002c08000180003d8121000000007c1100000e8c0018000077c39840000000efa6e1000000fcd20000003ba361000000000042005701d08000000580014002e0f4000004000e80f3000000340fc0000001832001e5e33fee],
[0x729d64d3f8e30626505ffecf2e8d9be836f3a0141622fef3b83180a000000300004808379dce7c00004e684ea56222d390e00473dc5131f46e021d02804d7bcdf693d58ea1e5e0d75dfac49fbffc30828022b51c3d6d94e75e6281dd94a244f1240619fc113d9ff238be6dae85de3f2e605927b451d05ede823080fb227e7dee2640f6271bed1320d9c1ee7cc04cc04ea603bda07e3c3ef30a40800f31c23cfdddd7d8083ee4c66100400cc00000008ce90c01a8000000640c20347678755428aa0ff7c2602410d178080000c1412103a7082c9aec16ef3f986ebcf9d4f6c6ff2b339b6fbfeef2b722ad3b7faefa5c3ac6685d614009809befe6393a29e13d63f25f2086587f427eda5d6d269903b07affe8b8f1d0f1204f5f788e9ba400441f803fef8a7cc04e88ec84907f44f8a6f44118a802180803eafcdb77893775b6381de6def2b5b5772bf2bf7dfb717acb1dfe32d8b70522b12511d7756d87c67bd8eff6b57fbdfddc8deff3bbd4da0c6d14e6c9509005e1b94dbce5a240286fde8b238fb732f969dffc792f880a4930905b9381eee4bde1bb10639ead77d63807f15bbffffff7ae511f6fb8b64125aa45a83645ac37bdffefff7ff3fd3259886973d2795fdc11e26b960521d4fdffffffd2a8dd16ea50e041c0c449a1d06dcaeb973ec8020a9530031e3ffdb87dfff9fffffffffffffffff5fe4c6a180148c527fc42830a111a4208e8424fc706c0f0defba42ecefb040ff9dbfdecbf18cfcfdfffe7c4be208240130109d0b0e1bd97a7c5873ee0fdbbedff8000046280040122528ffe0000d0b00027055c0922b7389623f5e1375148aada0846dc28fdebd641ccca10aa2bec000273fcb7d840280619800a844c2fff054c8feb17bb1511c7592d6ad9d6de1875e68b7afa3b476a654a4d00b5e4536d37ceac8ac1f36ebd29a7aad91c4c6b32c140de97ec1ffffb97d926aac00ac697bbbf5fdc691ce4e089edd1439ffeda0fdfcc2b126ae3ae2af57fdf4896b4106d607b9deffdbff5d3adf87bd1f1f8062ac4200844449cd354b08fbe97f3757090cf47ede28d9d1a3d7c2660a9a2aa8bed4969df7fd0d2780d1324b1664e505c87179848794be69c0124c29001c68401a5506a645c44b4310334770484590ff81110719c9540402a8488698646b57404429560000000000000107c00000000001c00313ff1dffffefff87efff77ffd1fffffe21e7fdffde000000000006000001f717f800fef9f78001d8f8ffffefecf3ffd3ef37ff19797bfe18be77fffffb3fff0ddffffffd97bbfdfc9dffff7f92f9dffffeffd3f7fffe7fffc27edeffffffff83eefffff173ffe7ffff083c67bfdffffe10591eeffffb032dfdffbf845c9ef9fdf5efffbdffa8fe2f7fdefffa7e5cbf711f0bfebdfbffb17f0cffdefbcbf03febdeee7cdffe1a14c711,0x5802219000010b1d8030000000000000140085400a9010000434e551f0008840100000200002000a0580000200801c40400000180000c8000100d000004100000000c0810480012000000000040014c00100000c000002310000020000200000281d9220008c20001810000010000004013a6000002018000600e1b0400818000000200100012000b0004000314000731000400008002000c04122730800001020000003040032190059b1039dfffff7306f3fe55ffcfd00852cf0200078a0b8055e000249fdbef0e8387b370362e0e3000e2000012a900000681000429093900c44c6490400108005d52c0805005a3c42987a28c8bf67f200000000080000000052040000000bd8005200090604049850006060005004030a00000004000000064c000000037a177137a6f80ba07500b36e757fde7f7ec15000000000000000200092009000008d40c0000000e8000e201c00648781000dae2200080400180241001488042000150000040230000000000000000001002000000001780100000000008000002000082001000008e400000001102001000000000020800000000004000000800000000000000080000000000000000000000800c024500060000008400000004002000000000000000200000000000001c210800562c900400084112040002c238e18000040000000000000000000000000100000000000018018c004000a48ce31700b00011000420041800010461f004240011400200002000000141871017ccfc022f0f044060400200001f004412003eff3b816f889c000000006bdb0f41dd000003f00000460000000000000000000000001000000000000000000000201d80000002bfd7f9807fc0000100000000000040000020000000000600000000086000000000000000000000000080000001600000000010000000000000040e0000000000000068020000017000000000000016620002000000040000000000001000000000000280200000002d001200000000000000000000080007c0002080163a82020000000000000000000320000004000000000000000610000000000000802c0000f000000000000400000000820000000004c000000000008000008010000000000000001840000000000200000000a00000010000000000010800017feeffffffffa783e3ffffcdffe1ffc0c00e00000000078000008002c000001de1800000097fe7ffff8f81ffffe08e80540010600400000070000101308002c00c80066860000e740800000000000f00000000068000003620000806d04000001002c00000180003d8100000000007c0000000e8c0018000077c38000000000efa600000000fcc00000003ba300000000000042005701c00000000500010002e0f0000004000e80f0000000340f80000001830000000b0006,0x4000028000000000000000000000000000003800010000000000240fff7785effb6d5800000025fa511060000800000231ffa0003000000800000fc080200000040000100100000000030600000037d6fc10222c0920000a00000000008000c4000000000000000064000000000000000000000000800000000000000000000000108088000400000021000020000000000000000000000018000000000000000000000010000020000010000000000000000020020040000000080000000000000000100000020040000080000000000000000000000000010000002000000100000000000054880000400000000011000000014000040001000000000000000000e0000000000000000000400000000004008000800000004000003c00000000000040000000000010000010009008000000000001000000000200000000000000000400000000000000000010400000000000200000000000012000000030000000000000002100c000800000000000000000200000000000000000000000000000000000000000004000000000000000000020000080000000000000000040000000000020000000000000000000000000042000000000000000001060400000000000000000000000200000000000008000000000400000000000000000001e10100000000000003020006000000000000000002008000200000000000011800000000000000000008280000000381000000000000000000002030000008000050002000000000000202080000680100000000000100001410000000014001000020000008000000000000000000020000000000008000000000000000004000000000000000000000000000002140000000700000000000eacc0800000000000000000004000000000000000000000000000000000000000000000000020280804030a000200000000400240000000008200000000000010000200000000000014000004000000000140000000000000000008000000000000000000000000000000000008000400c08000000000000000000000008000000000000005000000000000000000000000000830200000000000002000000000002000c000000000000000000000200000000002000000000000000000000000002000000010000008000000000000000000000000000000000000000002000000000000000000000000000000000000000100000401e00000000002bf0000003ffe000000000000040000100000000084000000080000004000022000000000440000000000000002200000000008000000000000210000000000110000000000000000000018400000000000e1000000001200000000006100000000000000000010800000008000400000040000000000000300000000004000000000200104200000,0x842844c116a830010535282c326880009404c50001421a6301b4ec0a00000022000000002210000000240080a0a40049410e004101840b1f42a001c02a0112010260008104885b0020050041800e54c828032b000200184020860801c8322441384002220010901b00e7e6dae850a0468200400b45301c40262088030008100682042001000921220014402475040000082042ca080002004000080040040000251d058304023219100400c4000000000100000a8000000640c0018767dea3b28f5cd3002200400d138080000c141210283da2400fa30212b948900aeb989314ac40000000fe108965d538194d805a3c42987ae8160098008a00620122060000007a04086481b84024c20097a6140c88739260e0003016040b1008a104000000a40002082003fb177937a6d09ba07501b010828021808038afc1023090615b610044f2d0901105ec04801650b4ed000eea9c207c87910a1cac2371080c08185741a01480c4200c550002041a4da0c6d14e6c9509000a0204d902582000823de8a2309000039605ddc0000800a0800800a918000000040110040000111c608000000a4400000ae511f6fb8b64025aa45a83645ac00000000000000013259086973d2795fdc11e26b960521d40000000012a8dd16ea50e01221cc0840b0b8cc0a8a0310060202802024002004000000000000000000000008004c6a180148c428098c0042002482031c00b2001000a8012c000a10000006002400100000d1c617bf9281408710000cf8022f0f0400604002000000004400000000046280040122528ffe0000d0b00027055c090237389623f5e1375148aada0846dc28fdebd641ccca10aa2bec000273fcb7d840280619800a844c2fff054c8feb17bb1531c7592d6889d6de1875e68b7afa3b476a654a4d00b5e4536d37ceac8ac1f36ebd29a7aad91c4c6b32c140de97ec1fff7b97d926aac00ac697bbbf5ed8691ce4e089edd1439ffed00fdfcc2b126ae3ae2ae57fdf4896b4106d607b9deffdbff5d3adf87bd1f1f8062ae4a00844449cd354b08fbe97f3757090cf47ede28d9d1a353c262029a2aa8bad4941cf7ed0d2780d1324b1664e505c87179848794be69c0124c29001c68401a5406a645c44b4310334730484590f780010719c9540402a8488698646b57400429460000000000000107c00000000001c00313ff1dffffefff87efff77ffd1fffffe21e7fdffde000000000006000001f717f800fef9f78001d8f8ffffefecf3ffd3ef37ff19797bfe18be77fffffb3fff0ddffffffd97bbfdfc9dffff7f92f9dffffeffd3f7fffe7fffc27edeffffffff83eefffff173ffe7ffff083c67bfdffffe10591eeffffb032dfdffbf845c9ef9fdf5efffbdffa8fe2f7fdefffa7e5cbf711f0bfebdfbffb17f0cffdefbcbf03febdeee7cdffe00480020,0x540800004000000840000000000000000000802000000002000080000000080000000000010010000001101501019000c00000c202000000000000003a004000040200000000028000001600000037d6fc10222c0904008000902200004a2000000000062002009800000000001c0010000400000000100008000004500800000001200040004802010018000120000084800080001c10011800000040881000000008200400000020001862000000c000001000020000000000008800000000000001800001020447040000000000418001020000000002200020000000000000000483000000080000000000800000000000210000050000040801402860000000028820000000100120000000040000000080000890000044060000509400100001000000000000000000008000036e757fde7f7ec150000000000000002001000000a4a0008814000008000000040000000004848000c000800003800000000011000000000004000080000000000000000020e40004200000002900000082007000000000038100000a00004a0001400e8020e400004400008000090f2000180000000000000000000000000000000000800001000000c0000000000040000000000000000000000000000002000000800000001001120000100000460200000a0600084000002407cdfd9ffffdf7fbff7fffff1df8000200000004000000420c4000004001100004018030000000000008000000000000000000000000002000028a00000440040080d0010380041004000020380000011008010000140000000000c2200000000000880000000000000000000008000000000000000004000000000000000000000001000008000000000000000000000eacc0000000020000000000000000000000000000000000000000000000000000000000000020000004800a000000000000000240000000000200000000300010000000000000000050000004000000000000a802000000000000000000000000000000000000000000010000080000000080000000000000000000000080000000000000050000004000008000004000000000002000000000000020000000000020000000000000000000010000200000000003000000000018000000000200002000000010000018002000010000000000000000000320002000000000000000000000000000020000000000000001000080000100000000000000000000003ffe000000000000000000100000000004000001080000004000002000000000040000000000000000200000000008000000000000010000000000010000000000000000000000400000000000010000000002000000000001000000000000000000008000000100000000002400000000000040000000000100000000010000c0001048,0x200000000008000000000800000000000000011000c00000000000000100000002000000000000000020000000000000000000004000000100fc0800008000040180020005000080000000180000000000000400001000002001000000000001080000020040000000010000000000020000000020080000000400000000020100088000000000021000000000010000010000400010000000008000020000058000000000000000000000001080e90c0000000000000220000000000000002040000000000000000000000000000000000000010004000001110000000000329b200000200800080401010000001210000c8bf67f2000000000008000042004000000000020100000040000002000c1010200000000060030000000000000200700014004000001000001000800881080000000006000000000000000006000004000000002040000b000001000000100000000000020004000380202000000004000000800000084000000000000000000000000000000000080000001000000000000002000000000000040000200000000000000000000000030000000180000000000000000000000000000000000000000000000000000000006000004000000000000000000fdffffffc000000000000080000000000c00000000000000010000000180000000000000000000000000000000000000000002000000000000000000030000070807000080000100000008040000001f0000000000000800000000000400000002000808000800008000000400000004006262000c0000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000100000000000000400000000000008000000000006620000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000030000000400000000000000000000000c0000000000001000000000000000000000000000000000000000000000000000000000000000000080010000000048000c0000000000000000002000000000000000000000000000000000000280000000200000000000002bf0000000000000000000000040000000000000080000000000000000000020000000000400000000000000002000000000000000000000000200000000000100000000000000000000018000000000000e000000000100000000000600000000000000000001000000000800040000000000000000000030000000000400000000020001a14c711,0xdb03b80c2926007e6000d7c0800059be03637a4140a0240038031351f00088400000808359cce3ca058866040b6226203a31ffbe3e41d000044060100004c5b4dd09bd40ea16040dd5d2ac087bf0030001008051c116c13e5560201c014c000e0201e01dc10f49e023100800000d43b0641f9270000d01bd4803003cb227e7d840400e4271b6d0100d801ec38800cc07e240380007e3c1fe30a60003b31823cfd880200003e84c66cf824e20020000000100000000000080000002500001544000a0087c04020000000804000000000012410089a040ece100866bc424476ce852b4d6497400cd22122a43a6226f25c1ac0685160000000034fe0192809013963d05b3000106443dc025d640898033018c408b0f1d0f0000f4078048ba400441580dfc0087e805a886c84907244f086e4400000000000000000cb54803160002819b0d3b2b4a5212532be1040312acb111630d8370422102511c0256d074c7c88e5f6b4a3bdfc108def923a5300200000000000000541d9002cc02041204c00000086b032c0098000412f0800413010500001ee04bda1ea10239eae66000007015b023000080004000000000048008001000000001000000080000245000600000000000000000020000000000000000000000000000040c00041a1404402e1151cc80008953003da3fddb80120200000208040080000042000000000000107f4428308111a4000e0404d8006c059df53a424defb04f1f9dbfdeca0180e09c8406544be208240030101d0b0c1b097a7cd873eef3dbbedf87efffb806f198c400c0000ffff0f43dd904003f02088864000000400002004000010201202000102000004008000001d80000007bfd7e9827f50200180000000000040000002002002027620000100086000000000808000000100000090800001640800000000000000013314890008004000200080000200000170000000000107808000024000000c20000e0000001000000000411800000000002d001200000000000000000000080000d0001000163a8302000000000000000000033000000440000008400040861000044000203001000001f008000000100000000001830010000004c20000040000000001810000080000000004086000208010c300200000800001018000080000042803017feeffffffffa783e3ffffcdffe1ffc0c00e00000000078000008002c000001de1800000097fe7ffff8f81ffffe08e80540010600400000070000101308002c00c80066860000e740800000000000f00000000068000003620000806d04000001002c00000180003d8100000000007c0000000e8c0018000077c38000000000efa600000000fcc00000003ba300000000000042005701c00000000400010002e0d0000004000e80b0000000340e8000000182000000202880,0x2000010080404b801ac20000400204002000000e1c0cc180c0480000000000020004100006210425fa71981940011994000000000002000009078e2013780001000002021000a08000000090040000000001440c00a004808a0995e20410daa0c1be0d4006200200800800000020000010a00c0000008000005811c00dd0000020010088060006c8720b0000005b21f8059d8101a01800008b40167804c3980000400018e0100000200000000000020000000000200100292a11008098200a0d7001208249fdbef0e8307b370362e0e380000d3600140100060100000000000301000000080100040000040080000000004000000200000840008c285d406821800800139a6001800800000c002bc07000210400606029f300803000000171bc01300083400080000000000800000010000000000000010000300000000000001a00000000a4a00000140080080010400000d0100004848100c000812080000000000000000010002100100000000000000000000180002224200000e57800000186000000092220386c01141a08f2fa1003c101a000000030c4000801001b0060040000000000000000000000000000000000037edffefff7ff3fc000080000000000000000400000000000000000000000000000003860213a00e0301001000400209e06049dc0040024302000000000000000000000a0000000000003a1000005ca1ec803cf400bd0040c12100200010502104130002000001400620000000183801186d9fe002f40040384200000010c0000200000000000008100262000000000000200000000000000000000000000000000000000000000000000000000000000000200000000000000000000020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000008080002000000000000000680000000000000000000000100000000000000000000000000000000000000400000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000008028000000008000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000008000000000000800100000000002000000000000000000000000000020000000000000000480000000301e00000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1c01026,0x20001000000000000000000000000000000000000000000000000000000002d580002000000000060000000000000000000100000000000000000200000000000000100000000010000000000000000000000200000000000000000000000000000000000000000000000000001000000000000000000200000000000000000000000000080000000000000000000000000000000000020000000000000000000000000000000000000000000000000055ffcfd40850cf008000000000000000010000000000000000000000000000000000800000000000000000000000800000000001000000000000000000000000100400000000100000000000000000060000002000000000000000000000000000000800000000000000400000040000000000000000000004000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000ffff7000200000000010000000000000000020000000000000000010000008000000000000000000102000000000000000000000004000010000000000000002000000200000000008000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110100000000000000000000000000000000000000000000000000000000000006000000000000000000c22080000000000000000000200000000000000000000000000000000000000000000000000000000000001000000000000000000000000080000000000000000000400000000000000000000000000000000000000000000000000000000040e0000200000000000000000000000000000000000000000200000000000004000000000000000100000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000032000000000000000000000000000000000000000000000000000008000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000,0x209400304010c480128a00130d17264168980096b60cc010c44802800003778deffb520484201800000a08091410c00284400000402820e0b01f0e2005000842209200260140a0b00a2052a0000028000000c48010200080001945c02685119001a20c40384004004400192507a20c0908c00984bac2620211d41640098000211d9bc01c02400a8540628008029a1388051b0425700c2c000e02d58c04a3540002228274580181804fa24e2020000000006f3fe0000002b93a110c30100008057001008100000000000300c8f0890d0cc4825c345014010c0410043000000000000000000001204000000000000000020000000020000000010098645421c408c08009951258000012082920102bc060000100004280616800081512419bab2a01a001061830000000000000000002000000000000000000001248876c88a49c4820000044000800000008204000420000004200082850600000882001010000100080200000222200004000025f392eb1936af6fe81604b2011a5da855002174d45048cd06942003045067f516412b046c6a0111401604ef9821508029c7680ca40000000051ace0904749bed255ba57c9ba53c80000100000000088a67090882d02a023ee199449fade2a000000000d5722e115af1d281a22960802023104208024d854080d4000400000000004000000000000000000003395c7feb718c0023160952a41311800ae0038a01206000049d020009a000200020200e4002020000032004845083002b800001000001810308000020000004000c000001100dda030009424000200d0faa006dd400169dc0a1cc8aeb75525f73923c7021429be3335af55d413dfe00c0348250000006600143bb2d0008ab37014a844000230a6d295002921e78a11108505c4b8959ab5b2ff4a1bac12c83152153e0c9142c6585524e1231481001f214813e000000000d9553e8531484440a02080801b1d56122eb8600120b0203384ed951c51c1000000b7694bc2928d04621002400a2c520784260e0039d50b5fe101392120a34f7041680c8a8f6c10b812117262e5c283d99f004d557012b6962000032d8702ec584c99b1aba378e8653586b41963f81b316ffe397b7e5aaf158ba3b94bcefccb88c33ba6f007ee6d8e636abf1fd579769679b84a8bfa35689e00010000000000001c0000000000000e0000000001000001000800000000000000002002060010000000000000000000000000008000027000000000000000000000080000001000000000004800000000000020000020000000000000000000000000000000000000000000000000000000000000000000080000000200001000000100004000002004040000006020a100000000000000021000001a2008c000001420000400000002104000000142110000000018328c8,0x80002040308400000800130d1522414898402080000010000000240ffc00001000020480001810000201000018c00284800000800824e0b01800001402080220920024016000420a20502000002800000000801000020000104000228101100400000038c00400440011250782100908400184bac2600211844600000000211d9ac014040008050060801002a0120000020424501010000401c1840020442002228264980181808059b103ddfffcf7300000000001021010000c00000000000000000080000000000400c870890d0c050050005000000c001004000020000000080000000020000000000000100002100100010000000041001044002184090080080400180000120828001040000000001010028040080008221441a28a02028001041800000000000020400002000080000000000000002248856c88a49c5420000040000800000008204000430000008200080850600000882002020000200080200000222200008040025d392eb1936af6ff0080490011a5da000002174c41040cd06040000008062b4164000046c420001400804e49021500029c64808a00000000051a8e0904749bf92553a56c9ba53c00000000000000088a6f090882d02a023ee199449fade2b000000000d5722e115af1e201820160000023110408025101408040000000000800000000000000000000000003395c7feb7208002302814024101080002003820040800004200100068000000020200e1000000000000000000001000080000000000002040001000001000010000080000009da03001000000000040baa006fdc00129dc0a18c8ae975125f72903c5001428bc3335ab555413dfe00c0348200000006400045bb250008ab37014a84400003086d097500921e68a11108505c4b8151ab5b2fe4a1bac0248315211360c9142c6585524e20000000017210813c000800000d9553e8531484440a12400001b1d16122eb040012ab0203384ed951c5180100000b7694bc2928d04621002400a2c520784260e0029d50b5fe101382120a34f7041680c8a8f6c00b812113262e5cac3d9df804d557052b6b61001032d8602e4584c99a1aba378e8643486a41963f819316ffa397b7e5aae148ba3b14bcefccb8cc31ba6d087fe2c8e436abf1fd578761679b04a8bfe15699e0010000000000000000000000000000e0000000001000001000800000000000000002002100000000000000000000000000000008000027000000000000000000000080000001000000000004800000000000020000020000000000000000000000000000000000000000000000000000000000000000000080000000200001000000100004000002004040000006020a100000000000000021000001a2008c00000142000040000000210400000014211000000024000000,0x238591bc6956c7e37afad7d38d177fff7ff3bfbfd62df410fc7ff4000ffc0005fffbdfdfddeffbc000137e1d0acbfbf2fc0000063c6b3ce0bd5f2e3015fdcdb6fd9f3fe7ffd6a5bd5ff2febe7ff03fc0000054fffd3fc78edf79f5fe27e9dbbeefae6e7dff634fe0ff00112517af47bd7de5dff4baeffbaf5fdff7ccbffff7f95ddbfedffff7feddffe3ffc3bbfbffbce7dffc25ffffe5eefffdf5fcb7fbffeffaa2a27f7ff9ffff000000039dfffcf7300000000001ff39bf1dfe609879fcfd75fd08fc0402000000317bfff3ebedef96ce7dbff17e6ded06ff7fd446f7ff785ff810007001dde21fff6fee277f7ffdff9fff3f0000000075fe9dfed5f1ffbffdd7be979b7e4fe5d27ffe691feff7e9dc41ff7f7fdf6dfbfe0fb15afffbffff5ff1fd07dfdb7ebff7ffffff2fff7dfefc00000000000100003efdcf6f9ea49efbba9f2bffeefa9f13bfe9244bfaffff317fdfe7ffeff5effdfe8afff5f45f8aff5fffe23fffe33ffff9e7e7025d392eb1936af6ffd539fb26fda7dfa77cc2174dcf6f8ffc69fa003c7ff7ff5f7f73ff46c7fff1ffdb3aeffbffffce629c7ff0fff0230000051a8e0904749be92553a56c9ba53c05000000000000088a67090882d02a023ee199449fade2b000000000d5722e115af1ffcfb3bf7ff63d637f13dddffddfdffffff3a7fdfff83202600002080400800000e203395c7feb73bdff7fff7fdfffff9f7f4fdfdb8ffe356fe57fff5efff7f01fbffffffe0ff3e39e8407d7ffffffffbeffbf7ffffdff2ffefc7fffff03ffffdf8000000000000009da03000000000000040baa006dd400129dc0a18c8ae975125f72903c5001428bc3335ab555413dfe00c0348200000006400041bb250008ab37014a84400003086d095200921e68a11108505c4b8151ab5b2fe4a1bac0248315211360c9142c6585524e00000080017210813c000000000d9553e8531484440a02300001b1d16122eb0400124b0203384ed951c5180080000b7694bc2928d04621002400a2c520784260e0029d53bdfe101382120a34f7041680c8a8f6c00b812113262e5c283d99f004d557412b69e0000032d8602e4584c99a1aba378e8643486a41963f819316ffa397b7e5abe148ba3b14bcefccb88c31ba6d007eeac8e436abf1fd578761679b04a8bfa156a9e0000000000000000000000000000000e0000000001000001000800000000000000002002000000000000000000000000000000008000027000000000000000000000080000001000000000004800000000000020000020000000000000000000000000000000000000000000000000000000000000000000080000000200001000000100004000002004040000006020a100000000000000021000001a2008c00000142000040000000210400000014211000000000000000,0xdc7a6e439689381c8505282c72e880008004004029d20bef03800bfff003fffa000420202210043fffec81e2f524040d03fffff9c394c31f42a0d1cfea0232490260c01800295a42a00d0141800fc03fffffab0002c0387120860a01d816244110519182009cb01f00ffeedae850b842821a200b45100450a020083340000806a224012000080122001c003c44040043182003da00001a1100020a0348040010055d5d8000060000fffffffc62000308cffffffffffe00c640e2019f678603028a02f703fbfdffffffce84000c141210693182400e819212f900802bb9080087a007efff8ffe021de0009011d8808000006000c0ffffffff8a0162012a0e0040022841686481b01a2d800196e010081623be00808020920401f04ea500040000a00e02f820248140080000009000800103fffffffffffeffffc1023090615b61044560d400110560ec4016dbb4050000ce80201800100a10020175000a0ba07500a0001dc0001cc000061818fda2c6d14e6c9509002ac604d902582058833de8b2309070039605ffc3800800a0808c00b938000e0024c510040000319d63800f000fdcfffffae571f6fb8b6406daac5a93645ac3fafffffffffffff77590f6f77d2fd5fdc11e66bb60521d4fffffffff2a8dd1eea50e00304c408009c29c80ec222002202000000c58020007cdfd9ffffdf7fbff7fffff1dfcc6a380148c42008000002000006000b000247001ca101a8000a000080fe040000001f00c1c617bf8280000000040004000000200d00103800000fc0000207ffffffffffffff625fcfffffffffffffbf455ff9023ffed623f5e7375168aeda08d6fc3affebd743ccca54aaabec201ff3fcb7dfffffff9bfffba44dafff754c8feb57bbffffcf792f688ff6de1975eeef7afa3b47eae54a4d01b5e453fdb7ceadeec9f36ebd39a7aadb1ffffff7ffe8def7ec3fff7fffff26aac17aceb7bbbf5ed8ffffe4e2e9edd14fbffed14fdfcc7b126ae3ae7fe7ffff4896b43d6d72fb9deffdbff5d3adf87bd9f1ffd62ac4201efec7dedf5cb08fbe97f3757093ff47edeecd9d1a353c26207fb2aa8bad4941effefcd279fd1ba7b3665e545c87179bcb795be69c07e6ce9005c68481a541eb745c4eb4310334733ce4592f78015371bc9540e02a8789e9864fb57401ea9461fffffffffffffffffffffffffffffff1fffffffffefffffefff7ffffffffffffffffdffdffffffffffffffffffffffffffffffff7ffffd8ffffffffffffffffffffff7ffffffefffffffffffb7ffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffeffffffeffffbfffffdffbfbffffff9fdf5efffffffffffffffdefffffe5dff73fffffebdffffbfffffffdefbffffffebdeefffffffffffffff],
[0x8000b840328443003853938d15224f5c98fd00820134100434e400000000000001020480041a00000210000090c042c4000000000828e0bc18000004810882249700a515c001140a20702608003cc0000010a23d1f00001a10400022a10110e8000230394205005c0411251782000d0840c384bae3fb021f858600800870215ddaf0d5980128050060ed003380120420025424596560006498c18410204440aaa2a2679c39b39f0000000000000000000000000000021010000c200058a4f0057c081400000000000000c870890d0c040e70005162000d007b15d44696b7104f70000000003c801fff2b4a251f5bfe4799fb2800000010010010440021840850d31c04001c0c60125a2e411e042789d0407f7f069144086a0981184dc28a031c80810458937e1f713fbfd76bb777feb800110002020400000248856c88a49c61289221d000088e0383692440e873fe217f0664af89506cac2a8a29f5241882c108bde02f6de3372ff02662025d392eb1936af6fe0100490011a5da000002174c41048cd06040000000062b4164000046c420101401004e49021500029c64808a00000000851a8e0904749bf92553a56c9ba53c050000000800c0088a6f090882d02a023ee199449fade2b000000000d5722e115af1c38392817412092352008813414151a84232005c11783202600002080400800000e203395c7feb7008803bc28540265810b1402b03838221c0004cc011201080028241e1200f93e39e8407d41408710201cf80a2f0f0602e8490208090008440c00000000000000009da03000000000000040baa006fdc00129dc0a18c8ae975125f72903c5001428bc3335ab555413dfe00c0348200000006400041bb250008ab37014a84400003086d095100921e68a11108505c4b8151ab5b2fe4a1bac0248315211360c9142c6585524e00000000017210813c000000000d9553e8531484440a12000001b1d16122eb0400124b0203384ed951c5180080000b7694bc2928d04621002400a2c520784260e0029d50bdfe101382120a34f7041680c8a8f6c00b812113262e5c283d99f004d557052b6961000032d8602e4584c99a1aba378e8643486a41963f819316ffa397b7e5aae148ba3b14bcefccb88c31ba6d087feac8e436abf1fd578761679b04a8bfa15689e0000000000000000000000000000000e0000000001000001000800000000000000002002000000000000000000000000000000008000027000000000000000000000080000001000000000004800000000000020000020000000000000000000000000000000000000000000000000000000000000000000080000000200001000000100004000002004040000006020a100000000000000021000001a2008c00000142000040000000210400000014211000000000080000,0x84200000068800000400082410e090008044000021420a63018118000008000000000000201000000004008000000000000000010084071702a001de4800000000000000000818002001080180024020009201000000090800840000000004001040000a000010120003a0caa810a040820400214100004020000000000000020020000000080022080000244400040008000a480000028000020000000000200014150000020000ffa64efc000000000f90c01aa000000040c00102678201008a0096002602410f17808000041412100a3082400e806012b900800a08080040a00b39b6f3fe01000000c0105000a40080000003150098058200020102060000002082002001b006248000922080080601120080000000041150002100000000a00202082000000000000000000088014410828021808138afc1021010615b61004460c028110560bc001651b40100009e00000800400210100151000808000500a00017c0000440000100004ca006504a2c1408000a000409025820008234c8a2201000038400998000080080800000881000000006011004000001142080000000010010004400e6eb0b64004a004a930402800000010000000011059082557d25106dc11e060920420d40000020010084506a040000000000800c0204800820200000000000000002000000000000000100030010001004c6a30000800200800000000000200600000000000200008200a0000800e00000000000001001606028000000000030000000000000000c0000000c00000000000000000040100000ffe0000000000230040010000809623f5a0375100ac920042fc287e039002c048102aa2cc000273fcb7d800000011000a00002fff504009cb0799cac842402460a9c652101562883aea3b020a800248003564416596022888c913200c0187884b17fffffaf1c05a87ec1bffff97f902aac00aceb7b8bf1e5f891d84a0814dd1438fded2019dcc0b026ae3ae01057fdf4096b4004d60fb9deff59f75c1adf87b51f000002a5420004004001f5cb08dbe17e25170908746cda0801d1a142c26008920aa870949480028400250051006a3665a5044861608480959e61c01040e9004c2840025404a005c4ab4100014310480592778011011ac1540002a848800864f943400429660000000000000107c00000000001c00313ff1fffffefff87efff77ffd1fffffe21e7fdffde000000000006000001f717fabffef9f7bfffd8f8ffffefecf7ffd3ff37ff1979fffe18be7ffffffb7fff0ffffffffd97fffdfc9dffff7f92fbfffffeffd3fffffe7fffc27effffffffff83fffffff173ffe7ffff083c7fffdffffe1059ffeffffb033ffdffbf845cfff9fdf5efffbdffa8fe3fffdefffafe5cff711f0ffebdfbffb17f0fffdefbcbf07febdeee7cfffe08000008,0x80040000000000010000200040000200000000000000000003dbf0008870000080800000e14a0588600000000000010e0040200010084000000020001600022001400800020100040040004400082800880000000000450000000006000a020000000000000000004a000000000000000000001004000000000000220000000000020000100001840200000000000000008000000100100000000000210240080000000040000000000000000000000000000000008200000010000100000000004800000000000000000800000020000000000000e000004000000000081080000000004020000000240200000000000000000800000800200000000000000001000000000000200000000000000c00800000000000000000800000000000000c008408000080000000040000000000000000000000000000208000000000000000030000000008800001040000000000000010080000042040000000100c00000000020808100800000102400000000000000000004000000000000000000080000000000000000000000000000000000000000000000000000040000000000000000000400000000000000c00000000000000000000000002000060000000008000000010400000000000000000000004000000000400000000080021000000000000000000200a00000000000000000000000000000000000000000000080000000000000000000000080002000000000000000020000000000000000000000200000000000102000000000000000000001000000000000003100600400000000000600904008000208004000000400002800000014000200000140000004800100000180000007ffffff8affd0200d80000504040050021532802803000030000120000140000044a0000001018000121000000406000000000000008008000001000884400000000000002400000000000000000000a02000400000002000000202000010000000000280000800000000120000000800001200000088000012000000000003864000000000000020000030000000448000200000200012000000000020000050000009200000000000000010033000000000024000000000008000013400000000012000006000000000032000000020000001a900002000000800000000000000004000000000020000000000000000000000000000000020000000018000001fffefffffbf81ffffe080800000006000000000000001000080000000800000600000001800000000000000000000000000000020000000004000000000000000000000001000000000000000000000c000000000003800000000000060000000000c0000000000300000000000002000001c0000000010000000000f0000004000000f0000000000f8000000003000000000000,0x23941b304954c78afaca97530d172ff169b33ad6de1ce494de4a00240ff77785fef26f7fd9eb18b4f812075b0f43f992bef1ffa6de6b60e0bd5f9e20157ee97ef99a7e3ef377a4cadffad7b877b1ab16d76044dc5066c6918279f7fe37c95bb441be9cd5fee42ee4e700112507af5fb97de8bdc4bace60bfd1de77c0ffd46ff91d9bcf3c77f6caddf66390db8adbfbf937df9435f6fabc7f8f65f7fd0febde5d9a62ca7c7bc58de60059b103fffffffff06f3fe44fd9ff79bf3ffe609820500d70830086d9fdbef0e8377ffff3ebedef15c25dbfd01c9d0c46942fc1104048010030c0090000020000000482006001c1200001008863678275ff9dfeddf9ffff2f8468579b784389d309fe28512bc070000d001f1bcee9fb842a2256f38ffffe43f471771b8400e0024000280008007e03ef6c7fdc7c7ac7503efdcf6f9ea49edcb30d0e40eefa110174282a4a02cff10021cb83582ef5e343d08ca6f253e7280257c2200190e2a2cff40020025d392eb1936af6ffd5fdfb26fda7dfff7dc2175dcf6ffffc69fa223ffff7ff5f7ff7ff56e7ffffffd9feeffbffffeee39f7ffffff1ba6fec751a8e0904749be92553a56c9ba53d3aeffeff97ff3fc88a67090882d02a023ee199449fade2a3bfffc3fcd5722e115af1e6dde33f6be0f4733f165fcee78fced7fdc41f8de417cdfd9ffffdf6fbfc7fefff0de3395c7feb729d7f67367bdffdb7df483fd4dffe7e447fed35cf4edfe7f204f886fefffff3e39e8407d56bf48efdfe007f5c0d0f9fd17a63d97f2f2031a33f7800000000000009da03000000000000040baa006dd400129dc0a18c8ae975125f72903c5001428bc3335ab555413dfe00c0348200000006400041bb250008ab37014a84400003086d095000921e68a11108505c4b8151ab5b2fe4a1bac0248315211360c9142c6585524e00000000017210813c000000000d9553e8531484440a02000001b1d16122eb0400120b0203384ed951c5180000000b7694bc2928d04621002400a2c520784260e0029d50b5fe101382120a34f7041680c8a8f6c00b812113262e5c283d99f004d557012b6960000032d8602e4584c99a1aba378e8643486a41963f819316ffa397b7e5aae148ba3b14bcefccb88c31ba6d007ee2c8e436abf1fd578761679b04a8bfa15689e0000000000000000000000000000000e0000000001000001000800000000000000002002000000000000000000000000000000008000027000000000000000000000080000001000000000004800000000000020000020000000000000000000000000000000000000000000000000000000000000000000080000000200001000000100004000002004040000006020a100000000000000021000001a2008c0000014200004000000021040000001421100000002184e890,0xb240020000874000148806000000e0000002900a001082000080000080002010d100006000400002198044028062400000000010087084000600082000201020080000000020000040000000400082801000180900026180000000010800084016100010b410000fc40000000000000130220011184000000003c00018000200000c000000400000c0c0000200006c00029800100000000000002b01000a00008000000380000000000000000000000000001000000000000008000000a0000002030000000000008000000000000a00100002000000080030000202100a2030406400c01884200020210c01f00001c6784d642800048080000000000000080080080000200100c0400048040100100201f00602000004085908000300000000900804000810004804007004700000410828021808138afc0002000000000020000100400000242014080001430000142101000000000000020110080005030000848324518002000fbdd3100000000000000000002000000000000000000800080000000000000000000000000000000000000000000000000000040000000000090030000000000000000800000000000024010000060000002700000000000008c000000124000000c40001c00000000040000182000001010000800200000181001000039a05211283202600002080400800000e200000000000120000001000000000000000000000018001200300000000d1905180000000c0c601b98028001000000000000000000280000060040d34a0c4000000000000000000000001fffffff1dd00004ff922b77e0000200000004000000000001000000200000000000100001c0000100000000000800040000000010004200002153000402002da00000000006000000345000000410000001280000024600000000000000080080000000000040000000800000200008030000000100100080000000000110400004c0002841000008080001d7fdf00000000200000000008000000000000800000c0002080003ec0000000000100104020400300000406000000284000600680000040082010294000003800000000000000000010800000001800e0000000000000001020000000000000000408000000f0108000000000000000000000002020042001000000000000000803ffffffcdffe1ffc0c00e00000000018000008000c0000001e0000000000010000000060000000200140000000000000030000000300000c004001068000000740000000000000100000000008000000600000000d00000000000c0000018000018000000000000c00000000800018000007c000000000000fa0000002003c0000000003a000000001800040000700000000000000000000e0000000000000000000000000000000000000000012700027,0x1840000800020000000000000000000000000000000000000000000000000000000000000004020000000000000000000000000800000000000000002000008004010000000000340000200008000000008000000000000000000000000000000000000000001000000000000000000000000010000003000801000000000000004000000000000000000000000000000800000000054000208000000000000000002000000000000000000000000000000000000000000200000000000004400020080000000000000000000800000000000000004000000000001404062400400000000000040012280100200000000000000115009805800000000000000050011000000404200000004008002300800000000401000020000108084000011800800000100408000809000000000000001100020204000000000000000000010800210000000000020004000000000000040020000800000802000124008080082100080801000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000800000000000000000000000000000000000000002100000800002010000200010000000000000000000000000000000000000000000090000080008000808000000007f889c000380000000000000000000000000000000000000000000000000040000000000000000000040000000000000000000000000000000000000000000000040000000000400400000000000000000000000000000200000020001000000200000000000000000000000800000000000000004020140000000000000011d8002000000000000000000000000000000000080000000000d0000000000000000020008000000000000000006800000000000000000000000000000000000000004000000100000000000000000001000c0000000000000000000000010000200060000000000000000008000000000000020100000000000000000000000800000000100000400008000000000000007ffa78000000010000200000000000000000200000000020000000c000000000000000000001800000004000000100004000000400000000000020000000200000006000000000000000600000000060000003000000802000000001002000000000001c0000000000003000000006000000000030000000000000600000000000400000000018000000000000000000500000000000040001000200000000000006800000000014000000000080000000080000,0x46044c396a930010534202c12688000940cc50001431a6301b4e400000000080000000020100001024400a0b0940049410e00410194081702a001cf48810000004400810488590020090007800a54e1001e33222e09384820860801c8202441384002220010801b1803a4daf810a0468204400b44201841e6208803000810068204300188096122081061247d0400000020424a08000200401808004004000025150583840232190000000000000000000000001024000440c0010f67dea1b28f5cd301000000000000800004141210483ca2400fa362123968902adb989354ac4b39b6f3fe329dedd538490d805a3e63987a282014002002004201220600000072c6286481b84620d2019366940c8e739260e0001016041b100c2104000000a402020820037af77937b6d0dbb07780b8000800000100000001021010615b612044f2cc981105ecbc801650b4e9000ffe9c206c87c1021cbc2351080408182741a01497c420045500020402cca086d14e6c9509002a0204d902582000823de822301000039605ddc0000800a0800800a918000000240110040000111c208000000e4400000ae531f6f38b64125aa05a83645ac08000000000000011059896f77d2fd571c11e66a920521d40000020032a89d1eaa50e010218c0840f0b84c0c8a031006030280202400000400000000000000003000000001cc6a080148c428198c08420024800b7c02b200181828008c000b1000000e002400100000010006020081428710201ff80a2f0f0600685002880100c04400000000000f80066302538ffe00000008222f0510000037789623d5e3365140aada0842c828fdebd641ccca102a2aac200273fca7d800000011002bc44c2fff70488beb07b9ea8d4f110c6a61c69e1855e28e7af238034a654a0c0035c4416d25ce8888c1e34ebd39a7aa5b140000000e005ab7e01ff780680102a8400aceb7bbaf5edf724244e0a9ed80439ffe9a4ddd482b026a632e3ef000204096b4006d60fb9dcff5bff5c1adb07b51f1ff042af42000c04458df5cb08ebe87b3553090cf47e9e2899d1a197c2640b9a2aa8fad4169cfd7bc82780d12a7b3664c545c87178848494a64840324ce9001c6848125506a445c44b4310214671484590f0801105194954040288488488644115405c29760000000000000107c00000000001c00313ff1fffffefff87efff77ffd1fffffe21e7fdffde000000000006000001f717fabffef9f7bfffd8f8ffffefecf7ffd3ff37fe1979fffe18be7ffffffb7fff0ffffff9fd97fffdfc9dffff7f92fbfffffeffd3fffffe7fffc27effffffffff83fffffff173ffe7ffff083c7fffdffffe1059ffeffdfb033ffdffbf845cfff9fdf46fffbdffa8fe3fffdefffafe5cff711f0ffebdfbffb17f0fffdefbcbf07febdeee7cfffe00031740,0xc000a00000000000000000008080500002400040000000000000000000000000000000000000e14a058060000000000000000018200010000000000000001400002001400800000100000040004000000000080001000000450000000002000a000000080000000020000200004000000000000000000000000000000022000040200002000000000180020000000000000000000000018000000000000021024080100000004000000000000000000000000000000200000000000000010000000004482602410f17c000000000000000000000000000e100804000000000081080400000004000000000241200a00000000000000800100000200000000000000000000000000000200000000000000c40800080000000004040000000000000000c008428000000000000240088014000000000000000000000008000000000000000000000000008810103000000000000000010000000040040080000000000000000020008100c0000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000400040000000000050000000800c004000000000000000000000000000000000000000000040000000000100400000000000001020000000000000000200a00000000000000000000100010000003000000000000000000000020000000000000000000000000000000000020000000000000004020000000000000000102000000000000000000001000001fffff000409c200c40000000000000000007f80008800000000001000800000084100000000000000040800000000000000000000000087fc00000000004040000100000008008010000100000200c210008000020000000008000000010000002001000000000000000000004002000000c20007f97fc2000004000000000000004202002000040080000010200004010000000400200000800003100020000200000001000400000000002000000180080060000000000000000000000000008040000000000004000000000000000000040015001000000020000000003002001800000000000000000008001003000020000010000200000000000402008000020020300200003800000000000001ffffff8000780000000200001ffc0000200000000048000000000400000102080000000000000004001ffffe00c80440000200000000000000001108000000c800408000008040000000000000a000000600200000012200008061040000010000000000000024810000000000540000000a040000000040408000000000802200000000844000000020210000000000000000100040000000040001000000000000000008801000000024018000000100000016200000,0x300000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000002000000000000000000001000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000007e0000000008000000000000000001dd00000000000000000000000000000000000000000000000000000000000000040000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000002f1c000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000004400000000000000000800000000000000000000000000000000000000080000000000000000000000001ffe00000000020000000000dffe00000000400000000010000000000000000004000000000000000003f800000000000000000000000000010000000000000400000002000000010000000000000010000000000000000000000000040000000000040000000000010000000000000000000000000000000000800000000000018000000000080000000000800000000000000000010000000000000000000020000000000000000000000000000000000000000040000000,0x58084247b001383401042008420800000000002900a001082001100000008872010c90000600040102618824e02c062d0000001000108000000060118200000900408000000040000000080000080001000d22018280306620020801c810a041060161000019c00900f80410404000020013000a040000000020083f00018004a2040000000015000018000000240402c02021020000000110000802e0140080050100800000000000000000000000000f90c019102400040000008d00040a0200006120000000000000000000000000820100002001020000000001a12100a6000486400c01017fe000d00188800400986604d4429400680000400020000000820800a844820010080400048050100022a0000060201200008410000030000000090080000481008c8040009040000000010000000100000000000000000000020000102600000040000080001000004080101000000000000000100080204038000008100010000003d99d00008081044081010000000090000000000009200010000000120544400000002000080021080000000200000000001008000000000e45901302a131101080000010a010006058424010000060000020600074a2000ac510000060800010100c40001c022a098000a10e182008400001008000000000183020000009e000000000000000000000000000000010000080140d20000009002000000000800020000010001002300000000d1905180000000c0c601b9802800300000000000000000000000c060040d34a0c0001e0007f39f8262025000000000fff8220c0510000000000000004300000002480800000081e844010c8200000820200000000000007ff80000218440000020088200002020050d11080804008c08408c060010000040654804000080000821cc810000e04eb138202210000000180e000030000400006800000001000000030040807242404028a000001020004c400020000000003ee000200000003c0000000000002080000000000001ff040080001e0c00d880000002008011040000480120400900000110000020000008a40001cfd6bc80280002811000040418010180004002008000008000010400810000004000040021020042100400080000004010800040000000400000014001000000ffe0001ff9ff800000001ff000020000000800000000060000000002a000001c0000000000002fffffc0180000000800400010000400000040000001000002800800060020000e201800000000000c000000000400000024000000040000000000028000000000038000000000000600000000c000000000071010000000000e20000000000d0800000003900000000000000000042018000000001000000024070000000000e00e000000030060000000181000188501727,0x20000000000000dbf00000080000000000000000000800001000000000000000000000000000000000000000000000000000002000000000000000000000800000000000000000000004000000000000000000000000080000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000264efc00000000000000000002008000000010000000000000000100000000004800000000000040000000000000000000002000000000000000000000000000000000000000000000000020000000000000000000000000000100000000000000010000000000000000008000000000004c000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000b0020000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000008004000000000068008001000000080000100000000000000000000000000000000220000000000000000000001800000000000000000000000c00000000000000000000000800000000000000000000000000000000000004000000000000000000000000000018000000000000008000000000000000000000000000000000000000000000000000100000000000000008603ff8002071004008400007ff000600904000000000064000000400002004000090201202000102000044008000001980000001ff8000020010200180000000000040000002002002000220000100004000000000808000000100000090800000440800000000000000001fffe50028004000200000000600000020000000000000848000004000000c20000100000050000000004100000000000000001000000000000000000000080000d000000000300300000000000000000000033000000c4000000000000046100000000000200000000120080000001000000000038300100000008200000400000000010100000800000000002860002000004300200000000003018000080000002800010001ffe0020048001fffe00200000000c00000000000000000008000000000018100000007ffd00000000600000082001000004000000000200001002000000000000040400000400000000000000000000000008000000000000000800000000000000000180000000000000000008000000008800180000060200000000000c0400000000200000000002020000000000004200040000000000000000000080800000040000000000000000080000000002000000032048,0x2315998409644389faf2844000024db0372bc7965c1dd084da7ff7240ff77785fef2edfb59ebe1f4f810675b0fd339d07af1ffa6fe63580001479e3011ffe574d90c7fdbeeb7a5ebd5d28f9e77f197d6d760547e6c69c691c569b7fe15685aae2bbe9ee5c6a42ae4bb000000102d5fb475a87c50002c18bc065af1c07ffe1fd800013f2beff7b2d8f78373dbb15be9f917ddc011ae9a9d7edb7d36790fcbbb1f7040481be7c47e79ffd9b103fffffffff06f3fe44fd9fd69af3ff2409879f0bd75df00cad9fdbef0e8377f378362e0e313cc2dbf813e9de046ec7a0042d0db191cc000090000f1a00dd52cec07605e3fc3987a288863678274ff8dbaddd87bf72d5624539b604bc9c173d029072fc4f85c0de060195eadf38e222246b60d75fc47747c73874b7a17f377b6f84fb87780bbee647fdc7c7ac7503cb54a03160002bc939f02b3eef29d00fc800a0bea8c0e201cc9e7d7a7a58feff604ce0653df0a4f57568004b2009dd0090402000000000000000001d4fdb226ec0205ff7dc000118e6b732c09ba223ffff1d41e1bf7ff1023dfefebdafea1b2fdeaeee1031b7f75f1bb6fec7000000000000010000000000000013aeffeff97ff3fc000080000000000000000000000000003bfffc3fc000000000000254e71be0fe2fd506d17d5dda6ce9e7fbfc61fa1eec7cdfd9ffffdf6fbfc7fefff0de0000000000295fe5cfcfe9fdbefcff97fffdc7dfc44bfe5730f5fdfe772047ae61fdff06000000000017fdeffffffcfffffffffffd7fe6ff1ff3f2035f33ff81c0000c40000000000001f80000000000000000208000000000000000000000000000000000000000000000000000000000000600000000000040000000000000000000000000000002500000000000000000000000000000000000000000000000000000000000000003e000080000000000000080000000000000000000000104000000000000000000000a0000000000000000001000000000000000000000000000000000000000000000002080000000000000000000000000000000000000000000084000408000000040002810010000000000000000000000000000000000000000000000000000000010000000000000000004000000008010000000000000000000000000000004000100001e000004000003e00000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e584c890,0xfffe7f7bffdffffeffcfffffffffbfffe9f73afffffeefffffca0bffffffffffffff7f7fffff1ebfffff9fffff6fffbfbfffffffdfffe7ffffffffefff7efbfffffbfe3ef37ffedefffff7f9ffbfeb3fffffefddd3f6ffffbaffffffffdffff5d5fffddfffffffffc7ffffffeffffffbffffbfefffdfe7fff9ff7fffffd5efffffffcffc77fecffffe7f9cffceffffffffffbffff7fffeffafe7ffffffffdefd9ffffffc7bff8de6ffffffffffffffffffffffffffffffffffffffffffa65f4ffaa3ffb7ffffffffffffffdffffffffffdf3dffffeddff1fff17afffbd6f6ce7e33fffffffff0e5ff22ad793f8ffa1c13c6785d7fffffffffff7ffffffffffffffadfbfffffff7bfff8dfffef9fbfb77a3ff1f9fffeffbfff5fffffffbfffffffbfff3ff7bb485e80ec8492fb04f887f47ffffffffffffffffffdfffffffffffdfff6dff4cffff73ff777ffffc17fff1dfe3ff9b787efff353d9ffb7fbffe7fdb2ffeb7ffbddffe2eff6fbfdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffeffffffffffffffffffeffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffefdef7ffbfdf6ffbffe7feeffbfefd7fdfdffdff53fffffffffffffffffffffffffffffffffffffff7fe7377bfffdb7ff4ebfd4fffe7fff7fffbdffeefffffffffd9ffeffffffffffffffffebf58efdfe307f5c0d0f9ff97bf3df7feffffbafff7ffffffffffffffffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffdaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffff7ffffffffffffffffffffffefbfffffffffffffffffffff5ffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffff7bfffbf7fffffffbfffd7effeffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbffffffff7feffffffffffffffffffffffffffffffbfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
]

def colorPlanes : List (List Nat) := [
[0xa3bd2f001de06fe808500a24b1412ab49064104038b0066631c0016305079044a0110200a958c02c8e96059a0d024a022a57b449d6a35899016342e46424a547bfc84cbc83085424c807d8098026cd128c0677830fd331e5690458000619ec6124df3e9a27f845864407c10ec90e8060ceb22f6b44882b7a80038e2c030890c34c109000084e3e6272a101ee0208d16f604ad9f404748e1b80829b1a2021702252aa142e9b808814a3e2ca276305a10c48240042ec12860990c0381f77dbad046a8086606053132e116d56a5155cebf004782c5533a873f458e63054216635a4500287964d25d50bbecda11495b61c2caec404c4a5325c0d195c2bb66e130ac8b82040810883391021658a3101580100a04240204f1584ee51420e4f1c601083ac60819c20046a00a80002062902880260418f12000605c800e00aad004ec2d18109e847b300096a089fd3b1e08015500080401c1538ca70605a49580034d0397cb87d414aa92164427c181db98250705e6b9709517ab510a7c029a09606c6563a1baa28010e0081a2098daefc882005255c5f24002401514d02102012f0c664090b40cf6622466918c5f7662a7d2604b8151fa05686da38f0dbb4681ff6997c2ed518414917ae77b158697f4fe12c60861259495e149043040962f80d0ed08192ac20070183362808165b1130bc080c6f40731880170c6442fa00001080356ebca516162e448538502d451f5502022c2220e010827d1a4140020152dd06414f6850b433c0933b0f848e206c122c094be2783184102b4512334f9169605e64c3085e6ed5f655ea8736086c610c15cacbdfaed176ddb72ac51d89478fb8cc876c4dd718c47b0a9dfb33eafdddf528c9ad76249c25b7f388adf1af4b527e35ed0d72663dca720c968a35620bc796289ccb9c2edd71f3bcff56ede4e25c32761e5fd1a5d8f8ff237c4d4b92bc223e0f9fe8886033fd218b9fbb979252c2160a09ab4038c949eb0e0339b25ba4f5d2152a26640006a085d0b04f687d5a3c444756057925f5fde3d25cb116a8d5ba0a74b027efc83ab3311eb0d7fadfd03834d2a7d08e65334903541d33434a7f236767072fc36fd07a8759bfadff1246a0464c4631b8ed00fc93cba4f71d9eca1c1d9fcf98d22d76eba171ee6548142e0a9cc8fbbbae8808128480c41e573def99e06f8fffdfffc75a1ff58694fffebffce9f9ebc7ba5f9cef3fcc0b2ad2f995fff3d3fee76bbc7dedbb7fea9fdfee87fffffdf086d7f677df6eeeff7ffab37ffbc63f0060015f1bd2bdffa6430e686dbd7f37bd2aff5fc9c5d1a7e1fdda9fff6d6dfc2df3e7bfbdaffeffcf99bbdff8fd25dfb8ffdd2c3676847baca5775dfb7dbfbfdbbebe379e6f55b8fdf85fbf6bfd77fe9f4fe1bbfffed9b7d3f7cfbdf367abafdebbefdd2f7d1efbe1b43fbe752673dea6a5,0x845f3f76ece158e5e0001ea4e046d13699dd1aff1c1cc908e64c80fd5bfb4e02b49a21222ae000cec9e240ccbd6a9c21fb577566ecee130180a12b2c93a7d96dcfcceb59cdf3ed6be6bfe8b602d0bef8b4f13a33ac9507fe5db910100233ba142f763ae88372232cfa4540ed899b2929c6c74af613891fbec5d2c4ed8da4b16a308911b8a9ea204d454b05dac316cd5e5979271be407cc5bc480139aac7f520438c04a8718806a02e509f281ab6b7c6d99003491ac36d360d030268a91797041a6801111e9d55b2120130022180100aa755f3b3814107b0ac84e10f30124b180440284b4252d8d41afcf60700d372cbc3f84059c1b53c718594ca7d7ec201b839a88e18ee8189ca5c0d4b824143781010150a0a42863adebc72626dd54815f9023a07c9ca644ea19f100524459228b24f0090f5620914000c4a003ad3a9548029659a8ded7bd000a488040900628efa3695da50a403df442e1242052021dbc29fd96cec166571141982e80564175cb2c3028a140425eb76a9fdd3602be86cc037246aa8c51d7526602fb90117d787895c8000eb550f8d64127f1848f100eab2011152eb0b6683be7eb88092a395825b544ab600b787dfaf6dd9886b7400050205b34a4320434a614113c629737b14242398d8479e16e6ab3931826931220ef50e7a09a981f513e29b2b7118b14f70db8a77e329024538bc1513e8ac3f0c25e0b9ce6fdce1bfe12a808c7f699cd9e021e20258962d88518359a13611ccdcef11420c4b8313fd2a08bcd3623bdf82f41e3cbfb579429285d01598e8a14888912fc21ec10704b58304d0dd717869ce6390010466ec524d805386bf12449120714539309cf134ef5b204c800132a024730d2498f4316080c608e2e02b28101894c741c238508226da46959925f7f57d2699d012dbcf8606cbf953110638715587090000b086f6ba2d010b248c3c0c0014c11a00ca582cfc141550c90aa0ac83d7640b78600140034002db8b8cc487d74f7e784bbc0a380810f890a002211015c6402420704833c31b2a6c8579807b683415850054e047840c0000394128b406451acd4149d157e29eab420108712e44148c40811c091b7225f605e88e9b11501b5cb0ef26e0369a2c95f32bac00c1916894d100a929885024b05988107b82582e961998024177a731969014db5166b0692c0015048c140025001b019a001b00a142c7ea80022c1202c2596118906342c0748288c5a194048d02200277080ad702bca36620f9b2a3f20322561ec137f8054e7d1cf6115208482001b039a9b94d7a3083e1876c5716d51058085e9af3a12401344cbf5b803f74d606b91a40266204220650947ce960402800003380a8440bc7227d3c09cfbaf40f390002b3dc015601a3a4100012e02814220d7fca09e452040049c14b2fa5c0e0980a78ea4d3ac3a58,0x90c5e27d249240c717a661ab4fd8047e375c66bd874df1888e7eea42000b21b34d4cdedcc40f278c30a8fb0db2a905f110a8002a08848000803cb414be5c049800011002f85529921b81264005400aa451198a001c2142c2c46285ebd9c024a8e05bdb2d91935918b8f51911ecd9000a22c509320466f884945101c28981210ea2cf4758a00805146a98c0009d0603a006840081980054a150055304c0a40486ec51700264416380e510050a9c00429ab05a49f73949b8806b8fa8e02c5d70a8117f70ba3028a6d19fd028e880ac01a2b90ae80a800635004a571521d011205f0bbdbac403f68a76ca831481254f493f0119f023761640eefea7400d7dde7da5170d5c285e70cee28fc85188d2445e7b41ac1d17f8091215ca9fe3bcdc9686add2b7637308bfffe5a6c2c26dcfd6dfd847b7f8a8f769be37bb5afe86d10231065afa9b3f9b41bc2b3c60400e1a27d8a2232d9ae9abc301a03c8a222ffd4e39e74fc831a7f0cd7a0b2f8944e1020e90200130c8922c8b48e405208d79f57f272044a041502c66d5761df4604022808f2a74238048d94128bc94086001e9019e9b72c090208f18b051422860181c20eb50097ca0548010252c8224c0c120240422c00a45b82aa0a1184e41b088101193084364024400e168be182201bd41f97b3a0a724410c136f273877cf5ab05827243225fe9934cba63eaeb3b2b3de6efe91183fda8e1d32dce55a6f378400ae1c9b88dd395b81948e4ac34e19a8c63f326a587eb1bac304e40fb37f7feb08bdfee901800f86e68d0e2cc8420408913308d00f009880807a94660008040961e280c28321324c0a480e01ad01c582039144000022719ad072168110431124e08800584300022ac400a03122084061aa870aaa1b200050c34d0a00b901b0200ba500b93445da11a1c33a13a43096380047b662c2239098000a221a04814141d03e61108420059b414180058202116de04c888954fd124a2e88168e4420505c25c063e0ad03200c8120430883c82220284080a0886acbf30e004167000108f2012012c9400100c403020062c27305100c058000481cc4040218012cc18940c085801909008802433800018d3200d024a89228210d38180809cb01a030201218a2020b120320adb8f06041e160404d3b1021069040244570c610028a128c310e05490510124000060c0100165101800030004043c01912a101586cdd2687653204b601010144180020400024020000a0042420504025110a3f90a00a0200b00000041fbbdcd3234118ab8008090070042030820d100a0c89a2610028a7de0811580098024068042400440200185110108200001000ad000152000411a0400180000000381021121006044a00e90000502800000001400000024c0ac038143641c465831000002809010401902404101514a52cd08,0x4600008281010000000918041001e201c020890022a20020010010000030184801840080048408500d40000140400806040e00d044002e2e32025c00406170004031404002020021040000002014001002000494404408008000100020000010100000800000042006004200000008420010000400800000400400000001020005000a0000014100011030921880001002c762724c2000202018004004800020022a809c180480020000000000100400210023000204000200700002000000000170450004020000600294030141300c82100004000008410480000008080600a000002840000030000048241200a20050200000000021e0004121d2000002184152a2521340401c4012804204000e00348082400304400a0140100001500040090192008060001a00000028800020018800220100020008400401000800c8a001040000000200000203ac610140200080401400085808000205908000210440800502001c3204008000000000114400000a20081000021010000000080018a41102020208000a8000000081010e00500280509001800002480200380400000080200040108000002410058002c7142a404082400300000100200f0a8a00830810900040804c00e480a004012000005200690000000b850160a08400340480003000b2430288000000020000424c01d0082010001941101004000004091100c441080200048201021800000a00003040001062008082010a0900002120000000500040000000a2040808000300000040240000010204002084200880440000804410010a20000400d2132009400d0220019080020020c6032c050003008102c0280040382800860000010c00000200000000001140008271014000404402000041c10000800217008008003020000000000000830e004020020b0010200018300010000080411648008448000c41400042480842001040000004200001000014000000001020020200000800008800240c008500682840105200014022a00ca008000201000101004000104000000c08401600000040000000040140a0040801040012014680003004a500001044011000a494406932001000070000208004002900b9000418b000010000000000000000210020d80400128048080320200410000000508a0280082000004408000020300e6020004d210800221c000e000000400001230013101104852a462010000002520020008000002010000000080000000060400005209600100188b00001401404810024002080804490010848402280000002009000022610000002101008000002400000100204200200942000003004000210c004008004408000409011d00880a404080280000000000c0481000484000008480088040001180000010800010000010800000000000800800252],
[0x250fb706a0050157ca290480d91211b6269123db4a513fe5503378e683f37fa55be76d78be6b2515f14282d6ea35755718a8e64232d5329901e28ae109b891d72586bd9ec79428f613bafb9e739e5b434328f67767f13775a86fbdf6db3cfacdefe1b39597d2d1e1418d05eca7355394f76cf65cfe890b83ee29fe3275264c31cc1410a35236eee3942a270123798c86513d943f208d55658b3e25d31f27317981cb11db808c147d02df394bdc3ed6434877e7f69b76bdeb333eba7ea9f1a28f768771ba99faf7d7f1747e4e904de9e19f29237bc4ba2eba0e66321cd177595a5183d7a5bd75bbb19da3924985764c2b2ff5f57abc6dad5117e2adffb1d72ba6fd2478fb4963bfc9abc72bdcd16a416da57f14900cebedfbc7b21c3a5c90164131c03d18042c6bd9f8797b278f029cbc7daeb165dbf8feb74050bd0703c94a922e82687a0cefba61a474123a4830e55306b05192785f24b605f2684a169a40073285c01c9098606cd211db0bc2394b2e77f7eb872edcbf92bafd31154365e8661d8c2813058b0008220dfdcd7f63f7f7ad7d7fbd82c228e1a7c3efa5e25f656560b3ff9ec932c43afbe5f25628080ea57c9c9520c486531428fbd73dfff4d9bc2fefda314d030e9c817c213f68ce8f7b83995a52004b991365327952fd42d4597785a24637822c2532940051f0f28dde5ee4908c2310ece55af8034026a182b15558513ae2836841af0fc9c882662b9c81769ecd2db3e9b5b2d483d032da048fb95147a4cfdee94b371fbd43a248a6203ccb9e2d12d7fa5dadbdf3b8a09e7c01dc5e086c5815d4c8080a1c50229499a9d67d23345d0fe8e2712698473d2ca18054d8c76bdce1645e07c7726ff2507e7cf494ba7649f7080e6e593b8e3ab2d60ca42956af73215ef2e58e55fbb88e94e05bd74ce8cd0e82ea9000182c6a900a800b32c1835494a980a76e74db602ed75823289039ee79bb5be7b2442452b8967b4fedeff90ff914de7337eaf0f6d541022498c82583d23f719679be1c89196b440abcee4219775c360845c5efbc8a20aebc7434a23ba44c3bbbf9839f813f57befbdeaf34fdffef4fb8dcb8027532de7f77d155b3124bc5d730adaf744076d5ea00a482037d1adb39f2a1e0089bda099b2a02ad468306ff779930a60d345d7269b536f49370fb64619165a19978161a8025a092a1d002c910be18e10c41d9fbc3aff20c90c5b0f5e7d21888dc1030251bc4c99a1dd448c3122ce63a37a5e22ee877730fbb2a998000dfe9e43347a8aa3a186b1c0c03a68281740696a895d491591f1fc1cff13dcd7de00f7f786e100e107e8df7c702f3c6002bcca10265004779cd8947dd941e0a8a00033b08a4bf686c2c261018fbe23ff41fff8322fb7bfeffeb3a1f945d41514605ddf4180e07ceb7f7d02da7e316661f90e68e24baf670a0,0xaf60a10021440b2f5aea14800915327b77786f4b6879308678f37bc49af3b7824ee8bf5a42f32d97f036a0d4faed25bd5420424176d12120b0dca022bf1a51d575a2fb1be11b9cf21bb0d2d9d38c060141231569b0a63418144dfff715e855fcc960d547900fe44b3b88a2eea72752907b4ed790fb2523c12a283a1b70134c3108a460035211c8ef92aa2511a0c31e990426a481909ce30cebe2a49133141d5b49a08d701826646b445b3d0f9c2a8316f955c32529f0bb20390ea0bccaa7d56b7d83e68b1dbcf5d0cc583ce48d50e2b77b31036fee810c1096bc223c8107ea0b0fbb17316edb1a4e953e9801c33102100d4d155b6292115772a5e46893e62db30c4ca55a40f016014e0c5beca22659e1302c3d771f2269da84dad4e29807cbbe409e00731b2b91dd5dfd6da087b866be191650ec7ef9fab7bc1af412e3a939675ae25b3b0dfcbfe57671800abc0fcf002af2dee3ff9f57ce1c8a2326965a0503b2eab626901048620855dccbbaedcf5e2bbcdcd62ed5d98a0a7fd00d6b7f606ac5a2d31127a18509b36cfd48de61cfaf3465036cdaa328a7efc3fe9cec0da991f090bf92599800220b3811180a2815a51428a0a2c29757102bccd1c1802412e0100004aebee0029f00f408d740deadb8850601021e70746065bb59456be8a5fa8ede4c992108a4508809a40e86b8a07cd98cc005ad48f93e6304dc7de9dac9302cb07acbf179df76a6d8b8441ad6dbf405f7fcd76731efdaa2f49adf3378ba6bff1f479c7e8d62b03775dd024141ee243d0b4e192a94baea02408148186081426c02fe9587e1091220c98036bc0048422a0c05b42b82684059019fc29114086d11454901c631f7a0343d81cb052a808900200211b60a094e302d4a12001629bb130139411242480e54622001022a8200b54f540a9006220b2ee48024a3020ac390cdd812899200155323a026502c04e10800938b3003c0a98600060e008681088805180060aa914a1258040608853642803332601505908620862093144e1409f3051b3c26a5152267a9a0014942029100080b190018314100510317506750be54e4979f4621e0b02896dd23062030d4c903700c6530e5ca913889668888850308a80043336e04931e5fc9fb15174a00d4860ac82061a44bc400c7b0cc208183001d5a046d552afe1651525688e9455eea818f1a2faa175041c402ff51dfefff87379e5ceef8d71b680a0005a087f9af416037d70b373aadf35af3781041dd08e1950fa7ac5c5f49decf18600997050224c45286d34306c3e12f6127e1b28c8452c041a088088700610480b511e7e1c4a7740800fd020378500259c760fffbe62ab2f9b92525f7357b5a80771eff604e28201a93ca0302834000c0c2088060100e01e16a20f5263c6e280a4363e03140002a1249e5ad90a8ef58fad3b5780060,0x460207104b0000820450a2d0a58133080955024070cc81bc6898120e203864280084001d19008080af4430530480c21109710050020cd21201834158242606dcd0a4138c863114804010001a0c00000120ba18a00544124090200090011801006007402100550023a00c40348901008e0420000be6a1344605180c08ba02188a0091d98a98060100c12f01004244011482420030002320050418844c08040240671b6841c440800a004064300000001280240813206c080564025c1630603000a088320a000000922480020049042b00002c0042200000e98048431002720010002008002001446c200249010400001a3a00084328ca4a01c0342010000199402ca81203703a088c18080341044900002830000ec09120102060a5450c024413208ad10040080010482c0084110000004b02081050204080cc24280f810b163c160094220020d2002830005b2018203290d020808601a000100011a0020244400010220286c080c1000003438a30450480014204001647041918c88008687426622ec28a0e4d577119300a0000a200034005d00082300044c0010291c008020020001003000321002406d223255c24000d500c02011240112200225000402230a1e410ebad4c4035f89094a601002020269021de50f05a0180000009481140021a022731a20200083800008028409ea80160000004332004302563c1008340ab001842408002508002604114c04c0008680830806420021c02019008d0463011000e001300012008594000f0020090fc2300180290005a6134a22042748000400e47691d2b12a27244b08071ca94042280040400090001c808203a890d4460e02210808080005a03818108005a8808100280081b60800849020400c44444c3411066965138c240351310a508e702999c018391880c9a1152ea401831459f851b88408686b4212852000022019c104e0c8206b81000204a050014a1a0607200701aec110b0017aac0016a5000552208c118116c99485928f0886822241025449b189000c628055f086a8020200400231500d0a118418b14026802d0873d000000040400a2088020000024629ba444904309a94a213028638ce1943848d18080142480040075e14ce14862be62b37722ad064038c201510004806400888b0018008e80128050c00960f0b6e08a16faedecf31751a0fa0cec3e1c4a2f2a0040014500cd16e2a49023b1203e003900bc8a4a1686dc8eb7f6ceddb0d81cc35e995129caca00f9e427f7b00217c5746160140010903aa346504426e286f9c74250f086c5c764551655204c04abe4f4de7b3d7d97ba970f90c889c32025ce506dfbc8684303662a261e1257379a0771b008830000a800d11cc123440107afd4094008a0005e06b133c4e324e2030e3f9a5010c14b1444c0cbbf0962f9e742e42284858,0xca9208838911100010980809d209a0001160000000020130004010024438180cb09210240900c0f00a0005018502524a22593172cc227e1e0200160220219000983800c008582c26c080a000004083208c140c20000a08408400120026012a000000004002a02204c0402300084328200400017400c024b80106443204050042452208240042101001d198480210c28a1d100aa0200148108000080200cd0202508a42200082680004208320ab51686090000462041810408401052900005c00010204406042092800339400094d300271501018110088050020400c28080224a0000a0240004500000061212280a400d00204004412017c005023d290184200c190208ad2c005260232380324008802e28082202154c02a9c6426850120328004804200a070040008000020a04100058000c41a800101000020081808240880841500012500000040082760028068a0c00200050039a020402c20500011c1083058740014920020004300400056400000022040010e0220100a2132084039ac001412245014020804000220004c58000206800274c00011000000000002200010002ae0a2a001a0448008190892c42a4068a0635b68aad7011800880a209109401002300008c08cee20440417201011b532250418d0888c8480e4010038aa90100018200c8a08023c200a86840d04103c480084150301110400000020025c0a01a02e843828020a80402495448002020231400000c10d000a02644c2000800040b8080200c03100000002800a0140884060000000000000101608c5060000e224a108000408231d040010a0000d000800041000021021067190002904a104820044440200c000000800024400120308431816f0000207d2c0d100021012108100050200000e009400052320440422680280000040c4008400001823eac10018400000e822e512084f00560602455109c108283615a8650810010c248429a804081312001cc04d21a3490ac41180028c0510282400020028ea002400080001000e100a005811a28c2902a1005180614c0022010442c088000012504028ad0985a0060020d400100480100b06c8002000c400611d603003615f2040a005000c000020020058004054ca404015a04005040842001200104409810184042585001689838e1560022320004894c60200a001005000616000000f00000000b620100858084200000120040000084401380000080240022080050000000000000402120808a000000300000000000430000050052005406000000091049801004280840080b0320e10040000414080120000200000400800000804000000000020000002038880114014108802008044000001400840042000c08030003819000080000400000102080000000002001458000808068000090004014000005005009207],
[0x882372e010e22bf9bdcc63058086d381d84d0e2408100c1a00809b8b808ac71c63244ac417d44a722b000c875849a46c2b1eb9a34704c0a029021e133024fd04d92f0076098902fafdb5c67987d9229e72c649b0070207016619f7c1001f832bd21b2c7a856a8a8f3ab7b70a404883059424276501b16040e2ca09940047d34e22609a55296df2543f9f15a67d8b0af98ec1705c0c6c39dca4f87cc3395acff519c1ead0e4a99dcb56a00a3018246d45902878228480779b0f311e41691a4c84caf6ce2142534308018562a26a85004283ad28d2da4e7397f019f5ec505126d900048215912484ff188e422840c43edf6e92e032cc716675d8ca7baabe1b500799d04185367d31443515233065482f9c49b2c28003ee92f24a1129ca8c5000941be9e000004b905617fd7d95772deb5bd0098a007285855808240818077500719218c205a6117136ca023804e3813c50444fa203c4401093212f8c188197f7b94c5f3021249b9d04e5ebc7c2f8e7e0525e0016208020224ce02f6a7e2202c2287a501c6409889a193f8b0214ca174811ce04048445ccfeb0ca79d20fb470eafb23a5001ca262fe0880240381f57d1f40c96efdfc362952898cf3f5b8abebcd4d2df01f70a816cbd7b8008860198200e30040b1516fa46653006606090c37190835e9b16dc64ccc68bce91b8871709a599632431ec2105601cb463e90c849768b10c3ad5658e200b84988073f00b02a00820141f0e000c1402fa0122201008b00110aeb13b2ef9000c829c7ce16f04c482513247b537b809bdffea261bacf1072aa14dffb93307f1f247589e86d044767977a329f789bbddf02266393ae302acfe25e626d822c13f63408cd673de953b539fbc5f2fe6206f041f9c416fcb794ba293bfbc34147de3471246c3f26e4f49c28049e05333240ca51195a27daf00cac444809ba220e64ef8de53eb3c32bb01fa3053bbde69e348ee4a6fff6e6e5943111fbb387bcd0c19411ba282dab2aae14db1eea25ac6afed7802c573c2b09c22a8d24488c66f05188bfb86b60f3c00741c16d499f5b78fe2b020a2ea8eba81d7bc16046032182a91180964ee59bceef2cfa2cdf0149482ea527ecd7007e7d4bb109ead6621bf1948efcc11e0586408c601ce85ab1fc3527f861821876daac01624a8fe624ca8cde1f153bfe7a66e7eb9ec921af9b09a8f871f1d426cdd49f7eaffa6dd36e2348022c300124039003f8e418607dc3e8ff7fcdda81f7643575b7c1c396270f9e447f5a200793e808c4042a43b9c4789065820261300ece64224515629c14f9bf7726036316165885e5b1d18133e800c48a096420200efdb3dfb8e60460bde62c25843dfb7ba0e04050200ef000efd31f81b43079003b386a89e20b2f85e15e19d0e081a0c07ac365a53460761b9226080003114087142c1a9949fd,0x35b0e9891c547bb2ffde94aa8ada6fc960aff926d8d132cf798723cf1a4aa0af2c59a7a381b26c7804adbd6e6fd204ddd9e8c361afc2b130297fe9d5d786ddd1dcb0b5ff7685b2024cc208805804838e97efe1529f347abd3a56401ed9dcb0afc3e395bd6f84d8d9473ecfff3eafd4bfc7dcbfe7fb7aa7f93bc33924f07e6d60e29ef4859795ffb2d4834a4163dee703fd1d357732901a102f1813e222f9120c945427b080cd9826fbbdb4bfe71f4f99cef1a41fd1538e3fee3f0082f3be0a7d9a09e2f73ea8e5bab9f848c1e631075173ac2dd40baf25fb5099759c81a7ea5e5f7f35dab8db069d58b0133e88a84b1ce3e90ccc866e284e7834fc5045dbd509a53d07a58c116335ac3b483c0abe6064684fff1f7f95730f5aa8f8aa3467eb79d3f7acf39fdf7e77bdbfbc3776e1db1ff35697f62afc796ef39afe42781362df1aa35ea068ecc7c3f7e2f3aaf58ef01e3e2df9f3eec6670c9fae5bee941c783e5d13052e91c772a7400c185e3ae9f3d16ff25f9f50ab2e8ee190c8236f998706dc3f191dd7bfa9912e8f2d5cf18e97fa83f856da2047014d318638a94fb33664cc7c912eff02cdd108610ae40535fc34408a5b8aa2b9b9b1d864bf2cbfd7ad5faedf478bc78236efa2612a6b5e3d2de7fd32df185e75fe5f8e28bb8c979e19a319db648f0aa8b07e859befb9daf0681ed0f3a435a038b68a28c1a0e8f86416ddd3401f35bc87703c7bb6955c2120ec86478da12145f7d8416bbd04268e6f76ef8607948f8c42d1363eefc87a47265f1fb704abb197d0f747cefaab00e98891368a1766adb739dc3cf2e3add415044f7f0f7ab7fe820b9939c626edaebdb7727c8b7c327dfe2979fe37d9493ff578d3b5b1f2e6ffffe0877391010a74ae66b610f1d042b7cd537f1b71050634eab49b3bdab26bb8529a411a0e951d89ccab65ecebc52b91860efc5f5c673cbd57a217ee3f262bfff13af9a9e46a4b726704143b63feefc1ad51ac741e263063bda5bc5e003f0b05c453bc7dacae70b759e3d1cb739ae08da6eec19896aa50a8a07cd16394ec81b3d7fc5cbc04cecad8ed0e9861621321e5f48221c1942347f05385eaa8f6a405d03ced1a4ba0f491029a7d6fa4583ec7f6827974abc7871bd2e5736f04dd970f84a1b5f3f1677c4be68c9f0d57c33a90c82182d6b6f7186a2dae6e1fbedbbf971a9efdae90efe66bfffbedeff3df1df5cd3a68c22a34a68699f345fae7cb783de59bb7babfdf084ff835a591ad02085b5fcfe6cf6ddaa6f5ffff45a3381a328ed610efa0cbee696dfe6c2ddd33a77f17c991a5ee7d7fea165085f66fda9df1fb77f50e53ba378e79f51dffbbffdc343564cebfe9ad777ddff525fff79ccfb14465001eefc05ff77efdf7eaffef8a6efffff3b75fb46a698167a1b7fef7ffa149763958773606410051dc692da7,0x1a5cac010eb8400c54c31e380248093f008834cf0918064548420ec4564e240b1336b320a624347bd0b2a5584fb6301cccc640a2e0121951582420f69b26abdfbd63e529ac70cc5d80738d880081808995a12003829bc1befa50221effd0df2fe72487072060470e84d862c0bc1924e548ce092892611bbb2ae54ba526265da001307a211970a872516531c33a10ff141fd2c70a7f7929dea0e22d8b197aaf55949aa80041708d5db85ff889e7ab219d0814c60167fa4b34d60d609580a03703a1786460498010365e3109d4106289adff41972800b102880dc6e4118666a48b1f3b49e368d03e91727c035ebc02125276d9e6ee320810175b6895d1c1c84ec3670e84548106c08189cc51c4a1270e818e207d33ca00250a21bd9493521d152b5e840fde753b147e193d2dd0ce6a531a1d4645fe8b7afc3e38f8969ff826f70c3d8331795cfc82cd7674809b045e04a04b2db8fb72c7c54ddcda027d7c92020330200dd6c2005812085623148020228330b948b4c0202cabc599009e94919749e74419bd2e81844466430102008540029202a44009b00001258d13c1504e6120025b4053058d0000222964280a25d900b4989112a3969f3562a4e00614180092813fcc4305100894121a769a56236e8200440c096125650c7a4916842a1aeb75011549903075539ac58ee45a844ca402a05620c5a008c14a20873455d8271ebcbd200d852e4002af41ad84938908089c6035a321b871c94533b408109e0e7dfeaea4bb61371104b3a4a5ef8479694758369f9e052bf0b20020020c271100010a08fbd04402d201300008559380a5080062020161c5004220b811cc3742035af1092d091699d0d008cf653708c080018805083800011818546c4b0c6006629b00e76a3d408042880410cb2a06120ec8092203c2011d2b9c2f9142b878cac7088a23733a0396b2ec284c02920a27a21b001050ec040c0581060288027280490908a0145c42c66e9269b9d003c011c42880239134f81117010894c1c84118444d104c460040201e2ae02980a2004e3d9f30119161446801030254135a644949f515c116c787b8e1fa42d76b1418c42ea01240d532be5460470200226a8c9180a3048db5280600a240034141a549902ca15208a92d669928c20b0096320100b612d9a700882280040000c04401052b90010120c09064b01809860e884500914001404d8b659894b0f510cd10d09e00081613c9c600041400913224613090009e2166c98f8893290a8820dfa200040028f295ab52a805418204810a0008108011120c3923f7224842bdfb0011c13220120e273ac696bf07b52101a931a40202000719430a8880235e188008221b88ac50378c53d990b58e2a448986ee0c1c11667ce4f3b61e81c6d999421097c238941adb9f814469020b028e61900101880027a600,0xc6a601fc20421e260011e8c2bd1416401744c8108447f032b6bcf12328118214bcc81c8249da0b858b065a31800450820421081d1071a4ae378014212480002062001282113a2d244000110184700031001a9108190c0a418122000002094c001009784012098021400294264220aa402d2010dd0000b4441536e0401d900258c643016ae2834000a2b8003485261029802f80e181048000001800442004000262215098829a120246e20046100040000682110eba08a08210001d1e4002082268009a0e20401008030aa0068c59d61400b200193b104c64b0000a6008080204a08434380203102c820010203019e10008201a104595f728a49400202026002888b133aa5341232e440202320ad091024482820895354004180040208822e8c2811220214a046b80a6800040119424c424b0a00984030080870649a4000080c14564400201020d2000144d65b060231190c003081021b8324051d0016a21a40c003d3290287c2448821000033bc78d504d0a94000edad1410e40c781120840e50001e0407154546f007ce0785c1039dd5807d985ca08d6081030004a0100180a90024441aa423192360015c00692208a506020e4110404081e030143a00126a47200008cf028c74364801951000091107d8fc3069e1091809425a16305600012488ea463fa9a2000087000845b0e17e120050b0245a41804c538c281079081002a1440680120b941045038201ac5250398401e04540824908441888050b100100029009c08701200515a104a8696a80049682000380340162348818c2636e4ad56a00691c0418800e218102940884252418dc00219220cc4399901c88040040ef003750b00f281a0388ca0860d3a800984341820b69008248120400000846588029100001008040000f00038c82834e0d5980d34e2115f50001843802408e200400000d8106902c513898464604888294820465800e21ca0981770800224234681a881200822538404050106022280a2488096882d284022004783aa2210063080b815fcda80c456063a484108406084000c2659019c34057049259882e04020102000200142109a2048932b3a2108410c2804408b14a9a9db18000e20880811220850406e50b4d00c184aa8690d4a3e0240f013444510406e202c12cc09e4a0003820d20649fc560e00cec21470a45eea1101db4ca0230a414412ef6091fea380149244624822cc20000061883de9f42423e7e22dff6a8dd2428a24104b9898000084040404474d001c13e80157508dc420344111410002112361076022cc804084601186000000b2a0008291ec21c0a1304800e0087421c0cd0308903ff8868870712100418235f358c4700baf400088240a02118410125101d0c1008402001409e16e2024000181422c4323e02000600b82b0f04a880a01def626c59892d3],
[0x7103a30802405be88cd1897211c3d43e05891549adb070245d784562c326b20ea50602a4ef1890989da61b9a400080048801915072234adec2e229d4aa8233faaaeec2a2936355244e4895eff8009522215369ae2e1d80d07100480820035b000884122236905802050412065d47308028dd6e050245bc38910241470609a2894ba288ac84e0162f79e9047402b0e88c351909887391824944c089240ca3b16656026c24189368874066c1a6c4c4158817ba384fa2618b4b56bc619ae6fff9c47d06c644221c1b081698dd1e5e9fbfbaf92f3acd41d6f2f5490779c85e381250f203ec6447f58f19afd82071018e1da64904e410be681a441e2528535e160a9a902340812a43a9e060b09a804858c0182c4140284d360842f72039081608020926480814c0e47a21e80281c5c0518ea0a20db9010420048803c40b801c4d9749820a600f3100006a2c145b00810008e3c9b04b72d67d3b1bb80c23ac099410a04c2b2b5350af417727fc0011e841c45400a0b06881000809acd323808cc2246154301622d398100cce10183d0038185c88c02052f80700073182e9184b1d330e5a0826dc34cd05a0ac19de388c0545267112c9b74cd4ec6685ca9150d13c546149319000318148146536111408a1d2e0f0a60fcc9a1128548e4c429081088e85d2004004c4fa5b2878328716ed3529b103096af412f023855a3003af2192fd0a8ebe98c68b388f38c54e7d954516c00a24f4930800853da0a4c20d16fa072485124364844c194a78d355981fd103ee24646b1677426788523ee77f9e82d254c2d88b6e7c7e967cd73ec90cd102815960785a2774178661e614ac17c6b9ae06407d07cea0a9468e0b4a22a1ec0778b9e904343823ff1f994cbcb8540af4b5911a14f4fdef7d6308e0b6ea16c9708e8e8a97aee5fe3f8920157fa65a09cdbc765500e2199037320835ed5eee2c378e8f792ef82ffefb79c670f91016be401a99da64556ca868af3d284d54f75a77eb71281cb8c5c03bbf4d31b6918c88501ad153cd458c8a2281b3b20ae60d07bdc468e52cb021080c012492d1607fb39a9898453b36e9c1b5bb436dde231fe0ca2441d685c1416c60432399e197e2bc253214fe96a11a02ff4aeb49d82cb01e89ffc2bed1bd529be4db8f569a60b30d5407972a7991b22eed4b8af607846b39a84f3f5dafe1c5fbefdcc58df4cf23bfcbf9b7e5a637ff591db739a5d9d8214e907bf9a750f31bccdb878052adccc1cc3fa18182dec50bb821ce88e1dbe6f617ef510368244b1b18397799f594ad695fef16acd1f5f9cb0a8083e95ec06abd65db4e51766231e331bd44aabc720318e514b5580ccecb54749b477772808d309753afe87039ba6f4f71acb013d00c42fe909561128846ed2bf33e3735db2388011d6af8191d9e0f4dcfa9648c699ee7fe3f0232d9,0xfbab3702968f115a2e32c321dd72d1f8b2d51440cf53bd261d825c812bbb5df2dae94cfeea03cb5c85e24914f809d3afa23e37db52c784a0005c00c7f61fa02dadfe701680f391b29da1f27bab22f9b07a111eeeb35ec564b04d87b31417ffb0ede9531b387d15c63db2b72157fc7b58b36296acef4644c2f38dbe44d4f6d252165806774fc61bafff6ac27822f9e28215125050733d7b149f68342f9f7aadd932035c2847f0828f42e687ee50c0a93750491935aa7f2542694f9bb3aaa448b8240f097942741905574321dee9af84ea6413904ba2e95c4f1ebc8e685c7c480ca282da6f9727c0424550030453849c8380267607828a4b49f180004d9a2b68ef1802410a567246c2d6350f5bfb55a9f8ac0f443c4a130840be670b95f817ff957efa297cf5cb927ed1fd7ffa30fe0d7ab6b15889772282d10c2661d9cf74fa38f76c270483013964899809517d002b5145b68e7ec2dcfbcffe55fbfdef52c28bb2934cbb1400fe1ab7d2dcbd92b995225d51ae2bbfcbf21917f5a9bba9be8e29efb8e060d832118cc662deae806cb63c66e2f0c9050428b2864c027db24c46d1078bdcd05852cb80ce83b0c78a000826538bda3f5df4da5235cd185195dc4e06ec4114fd7b12497fb4359dec21fed3b9fb527153de7f423c67dd5e60e71c1b920966eebc22a6ca487dff962c6509ffbcde92d462516a4ebd954b4707c1d9536e8c0ad47e0603ed797aa540c37255c9124df61f2cb9cdfdb4e1e2e0f2a834af104a12eb6b332405848c98752e206dcd3fe273a5fa79130d982011301a7a1445401822b1c7d7bca3c9c4502c3fce31068b3da000b011b54cc60c931844209d01edfc525948ab565bfe7abaed82f0964c867694940506f508e1dffc59c84a20b03f576eb97f17ceada7d1b8618365fe9dd34f9bed840f177d0c46c7999ceecc8a43b4a01868e7b22d60c4a3260e30084f11847030602e2b9ed2c1b67aaa9764382aed2add7a4aaa6ff3f602f611576326c87c02fec06ffb71e19c5f1def7af773abb160aa44a9425c22259a6ea85e857fab3c582ef3b7e5a7bad2642693e3133801334a68aaabdf081e99ce350dac60d2060cf114939a691cb64f0344aeed5e44fad56ddb42e9b2aeeddf5dabbf835287f0e9f5e8633a404a6e4b2a5bb4fe1db92e2ab0aee5cfefdd9714945b4bace9253edaaf8fbf4bb5b6fb45f51fdc5ed778c5e1b7fc6d3b6eee0f81c02d69c37ffce7cbf227e59bb7bedfdfccd35792819080d5a678d4d74bff1edaf0e59ed73f071001c6eaa19f73bd7715ecf125eb74e4ffd5c50f334882c77dce3b7f472be4b1c9a5769f99deb9dfde3feefaeda5ffff8ef92df932a2c7e3aa0c0c4b8ff2bf68eeb867b4393da4bd3be90dd0c016896311e4faed5f7a09fff7fafcb5c775f0146863d2bde10fa569a4699ee6272cd6957f,0x65c0cf47f8c911e3a6d0ac309348ff122353074e26770898e02ca5008940382ca790e5a404b4d00222380809d1b8be0ba76322086c200a0c01c95c8c278a24515167a86c818ad1688c39930025aef00f2499af26118354104dbddbb141e92e3de572c98c1e686f5c5a840697ba0ca3c7b429699280244073fd8b781ff574df5f819873776ccd081ae62fd48b6c5c1e2ac0f49849f311d369f5f9adf924823df0bb1da5804fe1111e6848de2185072278945c4f1d4083680a9039da019000228271b203ad8e3ad558b03342a8088e0e06610d61e3c680c03a29ca61e0344490a008412a14c0a31c615532ca880809492806414920a9f95f821dd017eb01d7bb221da112a602012181b01217cd30088e5b4be0040af2d12298c0244e211e2ca035abab0b4440b81c4117d2de210a8161a30581412510583518c23618d0f1dc21a623083a283023404000b04145ae1c61164294019148088e64422401a8662a14d32d8b82a2bc8c80a5800fff9060e8322176183238fc1b04003b7ce81c128a2802afb3082da727b7a008051208070e620003281090182086b484915b5b07eccd10ba5b641c992f398922701747aaa0208036a365798508b522169f5b011f558053cdb49ad433a008035158032973c013d71405835e1440ebd0b317a21413b301e89634cd9fdf1ebc1f789d80c000f8844d4f280008d056e89034a698a080820009c0a763830c760d02a4401c5d2c4d90397e77c0e6fb1ebffbae2909b9df4e91008a9a7ad3f586030db6ddfa8ef6ca6afe8e3c7fa59184c0c0118816f516c80a02a909000442080320028a2273810a895a62900596811711ad08882402d50c9029af0244901649c4108b1400af084472c32c4864030e010130a9821a0c0400060b02a01028480b63924448240c953398a5f390808f2612344c2200da28e400b292d0e100109bd819ac92062414a342dd6818d44240388390b0e020180b80503206af8a2d1afd2a1141a4b008e280100349104cc8fc05022c90a4ab017090c020a028ce0e0516419778002c2ea1300484200c159aaa70448052e95642b070c0dbe1c88c5351c2de5d14b94200014024f05419d5c0c0418c1444040d0820c444c9260c5ea89e1b3d069320080e61332344326227d15666c98a68922d24512c8a1001df321bb11cadec81918a4a40a9682a0011e300420094863b02328032024042a1b08000240016020310904007e8004003a08588964008030201040abed626050011a5348c00400002061806418e8010017144022620460000245005b0481003b02385408c01026a5040402828200021b5c0374e802b3650006cc050043000400150404400d0053600088140885000040404050002267efe089012a25061902916b7800140002044a34dd3104020024246a4064220004072000a684a5582d3002,0x8042f0810112200051066428464d420054ea65820088035090792224904144391000f12110e02238c691264522e0301b448844082008f5063820142531004920c828004934a370e915342241adbd029808a4201100844a0903003004cac8210631a0c1c71801e32b42420744201211010020410010a50378000000260000820c04617040a01b6c2601082231052e0a10c800a411000a46802002624001b44e2091b827616305676e10197a08482ac01060080500032210704080464916801051c0001c0002101208106080a04a005005000001d0ca800108912040012000a0210d380d82220044206220c1152050600176890348f000e037c40ad40101c214054fb48c041586941fe09a74000c6720004391bf9f008856c003310c10e27d05540144dd409b70063ace801210a8575165810223658c587d2670dc9442208000841c8014510cee83c15363382e259e3040021a80812102062003d4094170a944120044034488170324482320004060320ca00660d4100e42b7044870461a5155170045cd552401ac11357d2edc5605098732c07d109e6420888700000004208320a45401829200042421104a0900104a0180d44840462650811284280c2e02830a1000230284c00630ca4205048080ac000420a002008190401008a0018a2325a0001420070006001e003428622a00565101600703620991022080187006a482d133d1034740e4090514bb8000802100e15a0862e114461000011c7b200308106bb49e004080658500208020161092101014042801228732201cac400082823a250102282c10885624134018800446872808d08a260860029d886700200040c0a262ad02b00008000a074480f108421002000800864102e3c050634a1b315b021481c07e51400f130a0831c001842126312046f121c0c41ca284c7a043113305ce99cc046e4c002c4020d6090614138281224011c3f412c1882000440d4569e499018148011015000e002421a586dc00c70c4811012828de1661040008c5a3bc85251144005c04a280c0910950a00a0591120a5205501ab2936de8191c10438041460010402280060024238b08b8109800c00800f2f3209eb02faf0765608008252b001100140d14862c0f131024843300c104040001342510045d008a09700cd4c20800001430010880430049c208618032a0840002468d900480c1109448025060114e090806081202c2312829c8101a80100014920001420d1dbd7002044078e08c801020509f48ff8008418114a812182b0e9f88129b778c8a08001b202080c1c1191320c88858684214500009100000480a011c00029a1822b8f710a00308c8410298102224057356a4671abf440e59a90501c0500000204480181000812084030c40d481db35cb2080800c12d81111228943e6a39a89b91978524388cb74],
[0xbf7cfe5ee40b9e183548d923646fed985254a8dd3e3e0b47739495d1514b581c140f82104547371e878f0175d2a0173e46e88475188d4f07c9ca0aef119416002044420194d05222008a610fac377c480ef82bb4f6cf886cc3421012142c6051e4d6ead64d5501b2865366cfe18e97690be4485d051ea8c41127082081251140c4d086400016266a54a61005080a57460004ac98a04243233007923f0c3260224218872a4461050436c04e512a941cc9af10f0184108769851a0c30cefd1ae37a5697d1ca701737326a635de4ed3a07101dd24c93ea369ee98e5a9758ac8b5fd34faeb71f7875d0a3cafb8479728992e801500650973136ddb187b45c86f00c10a6bde28e293be28aa652b1a49153c1125274888b8f8800de67307bf6f18040095b71508248ceac8b6204200110e2edcccc94de822eb03a8820102f5d828deb032459631a34345511b11c560738935b0029154983cbb4e1384cc6113fd8008c5b1a47accd321a37837fa20e635d3767514472261204b42364910d09100a611b52a6e00e50114a8bb7180550509b20042f806012561580209041003a10500974a9170ba381ede2234dee9b80055bf077cc9ea904a21a430ac2e1806197e555b9523aed430860a87ac8ab956a2e051788d289c90df426554eb8085c41a980a745d853c2bb6c52525b14b9008315ace6c109a2427cb86928074d4fc2380dac32c20ed2190d51a6a3a06896d6c10de1324699a1121024a32c24b424164530ec6d2fdf4f45358d066954f418652840a918dd80ba0522c10684002000b79711c0ced053761c65405e409c8352b82b9629ca4d52f2115a9bb4980b428898809ec79b43c239060c80814c5b5bc1c880a2026cfa1414080d1bfd11985fb9079e4de84559c34243dc9e30a04be3ec86ba436a7a28e2b0b4be40159a366d8ee8c083231166fd872d151eb6d931fb91a91d50bf878975905b18733caa7fb70638900382a9bec2d7fac30acdba21fb37e4f803210d7d0d0b664e757a4824e877748a64d5a29043efb24a047e22319c6b894d918c344c8ba1a74ece8ad50e94ae135d3b2124ba051b81aaf73544c8400205428bd255e794b8e5ccb36186092485979c4842385c8524204bd0a551a9a474043f999014015ce64e831c60c88ec256041a4e1c8d1ab3eba08d130b5a11786915ab271715daeda8588058422181251a79aecc9e3ebc580129f4ca04e0e4c23744b238c8329becd28a7d72d7f78ad527e0437ca5ed80eff66440006bd57c826a934325707149c6da406d8fedb5d3f81b6f971f3fcaf9d18a45f9ec734a44bd1ebefa927a521c3d5f88958efd9e79fa2d67112897bff8688e1723ddaa5a69948bb8848a93a2f7d03e0fb0a15b746a0521240d80c1564901e54637a8c25577e5698b563bff0000cb80b92a9b562e15c9e009a58eca03cca,0xaba7b0c3f5f199f80b400b020c359fab54fbd09b22a937f0506173a7d7019e45fffe211406b3d46dd505bff780e473585881fda9d63d580bd6cbcbf724b1e622bc6e5210420648915f09ea4c59736a0f05f0ef1f4c630901ca89fdec00694d2d161450105acf6e2805b9a01b46e6a00929b86b09946a0b02b0514cd8080c32056e4ed5f408eed400172960740226c255c82fa2ce429ae069d0f3ae5021148f6418e419b02463e975f2c94c4a091a89c1413aabea8100b43357b0a40d6c5dbfa1fa8de6e5abc107530c0c9606cd10f084c92a6b20a13732a94830f00982e2b0750c7442ec8a98c11cab82c063a96de170b7a8190c24e0b8070f449424a6460d40057c9579e9072e37698f6121e5a46c7636e8f9437a79c0994102420cb7ce82ff1659be130e14fd082202c5c41609d085a13082848f4c3e86791fde17d09c5706cc685bd511038e2ba4ba789510def41f3483420498e314722191d89a01ad0da17d660a315b18ef207da220867e7ab07b5f8969df1c8f00a83543258d5f676818346a19b6a49a2210780db5f0f630118fc91f8aa1c3af22ccca10e9e11b31254af2064d06391e2129f35f1e9205081b919de210688507331cc0b073139060ac34656488ec7a52815067c502092852cccde890907804400968840ac53811c40065d7b403d3d4100d32a3a621583a76ae5b8d3d0bbc42d21227fa521c91295eb43ede919306ccc431880411a51ffc10f68804f0f6c80c3230e372fe6247408b129fbdf734962808034c57f5b04f8a0039cc73785a7694cbb372014111602922a16722136e1012cd0b9072e9cec8f0c2bc5c9d06c85e8d660afb5140d825e40c0b814d95fc8680c4444a87522ec522246b7d15567279811f9ff22e742ddb119c65af70e3010272200a70ae751de81a527d639a48ae6c8f386363d6221c1aa4b8043443b02e97443ec8077a197df51c28b81f19e9187c1e68621aa09ac77f3c9607c780065102864d9638325721861318281549d41866fd8e7f2037faf7dd2a051a6d977462a2fb98e71137bdedfcfdc8ae1daa40d1efedd58dbf393990231842423f5e3862a52bcc4d9f247b98260d30b6abb718780c682b61c71072b43ba8c51b2a7ae23cbd164c104ef34e2dfff6008a0f1e8b6e6fde1aaec79061cc764b4885608de745a3f5344fa98269944ac8a8c10342fa94a5b667e4671b8a44702578db581d69258d3cb1d18e45bec83323cc1203c31964bcc23029ad5bfcc03788c0770ce956104065515f69deb611e8885314fc5360d740c5aa248b0758003008a95826c2469713ee92261b72de96ed84b12caaff864cd67bfbd7ffdbb6faef91eaa09380a720083518bfb7f7d6d86a80ff474e9fe85fa7440b866136f22d0129761d751bd412f03834d3f46ebdfae6a08812c20a65aa4997e361dd2f18f84a2bd28998,0x254087290fe46019c2b43654818846180d315f990048fcd0c43df8a0032c0462b00a318500b81cd8db20cb1d1060200038475ea8316787494052ab14a20152c188089ed8662a27a1f10392485d13e300914198f2aa2660b691a96fc100f1c95c04411140160022a4099807d8a0440d50860241530172303f1a09303452d3e19a40957e8bf841801414df48dac134901a93dd12cc008aac98142d2402c1b48f64d4654200df411975237b30592a2f49e43ef382810ca211298280011804264848148a00854aae0582084982456bc0163248844195bc018014218c00b05434420110002c500830806dc50052624035a78073000984d28020230400cf92f0319390040d0a543fc611c74204d58cb488c06833fdc0c42058d61a14b63002808002f437495a030a009109081a91a9f709408100a2311f071078ce52e8960820864153864c00d47c13c0b866b0a081c542cc4370ce871189409000231c5c580001d508f8d0540010b6a68c400230f430180a08e4703e02502604a0a940d00c6bc16061da060bb8a651d82a19f5a2423244a9888b0b8a23b623f5ccda22a9831a1329206367424fa70d1e6781995113dc450693b614018296178921185c58c4042000762d2a7b4335751200324c5738df2b063545e6a0c940246178980b098980e51944260001f11c1e1580c9643382283009da05a2300c358511a46622d4d27080d1da13142a60c1d0e9aa1490d12928b0d09404f854db0e0024ae72d7620e5c1ce3022909a08d48dc42801645f04d0000e507d2504a8008e3b371cfb53e0aebf712e48a2609ebe04ed6e280b46124355343bf52fe5f1901014458c56603b61289501c472826e2b2d00402080445735d519800ecb2ca06402b14022488062fe5f80c09821002920ad179810316c1c40c0b74166694ab950de8c110191113956df86d6d3b60d61454082c4086dca20481bae06736b50ba1c8f4166461c4e4254722ccf61c865deb41025fd8061099429cd7d11b06695b1001939ff71870e63c90a940d0c0267b5d184b532802a98421a4728e40e92008003e8683d6641ad02025292024aa57738cb180492f80dc7cd743ad057a8623ab30008440c8b0a411214101a22a1392adb510204b3080a0520237edd1a6155a1e9c01c925716a5ba801a41d02310120aab5431d45a9b180381662076a8025014000c01409b8a0303c0f523c04364201622100010033188a6040117a110150520a0a00c8540000020483001021211680c62b8ba020960011a49ee6014929a2d00030c1040200d901948a88568188b29000e019a6851882302804100152102002a5b002a61800284082180c0040608453cc06b6640140842310824400b832e444302879d3026700409222c000e1290d90010182888408100550100a4510440a6b68100b02010300000b08320c8a99,0x2830026a00902c214baa1c10005b0e022822000c083030009c2004eacb4db220101dc4b1704e9062c3820826a15d489838000040180c01085b540e0ce2e28bc2561a08029408900002004b022600902749326091048d4002010802d03823682c929241128c40850c6008921508a402e5417b68a7a08c301acd0c8c82f081ee5ba0a01301224188da0508b24a8d14aa11d102c21d14411446bd008601280409b04123904a318e4884c2000a290e004161000401fe260c506384926802009c6442362115a00020a01009405100022048f9331060600700cba02001b0f7c592c00688142a2476d3993105a2908abd8044504ca94dade03895c3385004d1006e866a08261a2106860509d3132e3033e26828c003533c1052986194c8ad558014d08c080257cf573043441c52c66a0f09622b808927150098511040428410f30362801004d0904503c0601080f000a200abc4871b9642204218d1e2386a495de20a20605a20304084082bddccf09884081a018210041a310d50b82350cb2041c008020d8c00101e241900600068b80d7467076e0754a0d54083321c9545ce4a28cf100882191408291006402e1c5008a2148209c00217958244232e00a8070145400c254061048a87050081321143014093080286f341e1a1c8407903644501821835863de0808c08a47344b9e1fd30304256a1e4040832ec91b10c5222802306844a4ab718924091245b3070a6602c80901110f890421011e100c08998810a02d19c2a044123680203480100d0045411aa024238401b61c088c000002100200469a804000004e0000004e03040ac9a5180025008002529e9a233280241109000d632058d800460522ddb7e8120c0a82215a024915b509d0eafd410c9a000200e8e64d4a0001c1ba81460088be38a1d88b5998400403100000440708420b92041000200d09c22b82048219210e91040004880042205c1005401a10000302b1d53000a0d1221421bd49c1c1ae2010cc46222e0f842070e82c40882481080036b012a118410803a110ac104854588c0a090128001466a001606a2801000080dc33218104400d100058b26010010000948a288470145623209403054942c69c372058c068601100018b114d2076080d089224b82080a1227e7212881c880018028010cea21c660688808000504100240a801000040a16c1004900c1001140020800100004b00900102688140c641984628402000a0c1021000003402040121cc200467209aa3040500108050062890001021a845000000e0cb87bfc20d600110308207308203a0860181a41508942420400c20a088040400411e54791946000e140041038940110488000980888289dfe10130d438044100e008400820205048061048410400211025859c208b8823cd0000108b0004422305df6348620115019030227],
[0x625efee2dfcde7229ff31372ff64258c1aefb1d014accfe1bccc163cf91d5ee38194b7a226d87b33d271c10a7d8946ee55c66591f094b1bb75af3ff982009d21ae37043dcd9abc4faadf293780cfdae9b791bc3d4d5708c1f8b44a3d7efaa0df2ed95a99cc7b2c9442de7a218a929f0a8e82236ce82e4b328c9076fa0a2373a39dde2052a5241e64e8fa74f8591a37f2c01ae6b429f3bdd144c674a6fced31e2675bcb47d8226a02dc278c1debe776a8882a5c75969556df92935eba142da09c3afe18ae7245da2d8955b7eb706fb804df3317ae56f55654d69cb5d676bc2725a242d234cb3c4544413f07b32991f04c102c39b98a8c2b2a2d403c04fe03d019e9f8573f1e7098ea24a7b086748dae3f0080abcb07b414fcb530e82a23fae2c2ad39220425b73216f3bb3b30fe60c56b32692ed7858d38445cec01c9309993f1cdfd0d8c5d8204ade729b62413f1f92c3d6cc518f91802c438086c00c0fdd1fbfee8547b714019c55cf801724c2d2bfeeff7d641df87ce6c242c4439157976f4d494c710546af3d8c572238c2b8451c09f0d2237861fc5045824018948ece004026340ffb703762ab9e4c73d1bc8b42254bfb0bffa7f8dea838324f5e58a583ee72bf3af477a383031a66487ef214456dc47f9f83cfae99327e5a1e71d99c1ca527d124d189710c47cdd02cf82f1098a1a2abd1d57f49f01255924d265fd45ea9d86634018d313f6c98d4f3ca0ad7198063260385ef30da5fd9991756d2feb3239aa9863f1b39e37441b92726e2e59d78e1c98d6b957e424100007e80e4001a9614fe9d3c91aa01880ac544ec7d7508ba7267c84680011480552c0023d8403a09d31c55d76df78414c0e2e8282822168a264989506fa0d4e72e769e311aa4000401544fa0c22706d476bf57800209200d0a718d433cb023a322526e3a981c98dd1f48604c8d022829a29926ce0035d1090a2020686c4610461fc055d32891e3ec496dc29304f4fd45746b776e7d04f0f8346e21408069326a002074f8547d65cf905c3cf595d90b6ad4122425ae902715d0916d510c41c6090b3ee09154c3a0aa61ed1e8b4bf9710a088498a509cda1724d61ea072ff603a1163242b8a02090e274093427507f249a5c710062357754a295516908082bca36f87c3fc302de175cc27cfc20d6a38fb23e4255b9f8ece6f19b7160ac2dac6b0e6c035361916930a63dcb69eec3cf4129c6d8f9cc1bc07eb82ee45d6f377e8921d8d79e08b34de4d698d8eb4a193f9cbdfc551650195fe9ec261f6ff5afea64b55d9f29c66e81d042d67eff1fe99d9845cfd57fe679da42f58067860383b2161d711ece74898b919b6ee24cb0cc076743fd897f611b773c84e71a101a0222b4258addde7337b505c1c416febfb3fa28c5b2f4f23f78ecff3100d84ddf5fdc8eb7dfeeede014c4ae6,0x4d072030426c96f6c64a040ce3d4ea6cee14ec9280e80d5415446914cd84e1bbff6686daf4d8ff2ea1bf2f03d87cd43e9024825a0f050b51af724d4ffabaaf00f000c551b69536d526c606ab244b51fc6abb0770912c0011929479c1c1033952f12a83f89ee670d03e7255011ce466e4517cfa8c9376f8493cb3e58ee1a91d8d5a3f6c3816083577ad24fb026d81f2ac82e09a9930cd36005f3e6f296ced3436ad54714e5f786e1c7d723a934484960b06f1e19d2b48ca9d513c9a3f3209889b5ced6caf3600915134e4fb0efe5db7149c48e59e60732f15ab97fe26c2932b82a34db9fbf0c2ae98a84b85ebaa2b6ee845e30a529aa1e014e93d39fea9dba328714316167367a0d80f06a1f0a667d08c4424fddf24006df4cefb912213db8183d08e0e28fc6027f3a442821401950bd0c4cf3b405a7dc7fb034913433d43867b0de2e6f9ee141de7937bc97eb75529af668d7a79162647a043255627fb0e0244000c835c84ab9deffb66ff487d1910f3cc5176cba50f135b44028179900287ee100017420cb32d88800cb841afa36975459d06418a03330fe0ce76338dcde2bf858ad53da8909be804274c60c3f013411a126cc82594000017433f456d957df6745530adfd9a90a33b6c3889f84eb9ec7ab55ce0abcb089332110372f2885449aa4666c0256520eb41709c0e2d88b1e985e8564a7044e4b6044675be389d95b004b6015c2a9f8b719b07c63446d4d592e414983d74f6e064174469e62231aacdc60510166616aa83ca16087559d6c6a40d7ce56ad94748c843108dee4647030e39d9b90a2c4b801d8b32e331217a7289e6a61c004ec27247024310021a2114d06ce380c8b1cc1cc340ab531e8e9720624b6bfde800c27f1d5dd0c37f498893475e3813dcfc20a88c180a6077232c84a03e0e46d15d0634dab03f7df228116b371d7ac49e106408c2a7a8c56bf85cc348c41a4573356d180c25ac55a5b8b0eaf2ec5182caade6709595c95cf362a1c20134c4fdaa23ac921157330e9f090a8b5c8b5ec45f05519ef16d12a9125f792e1deb3c391932e63a3ba993801647922b1a22b70312b0d483b0a0a95bceceae1553894bd36925d6249703412557fa54e2378755004bb0a181326d31f2b3ae4945510fb4a682e4bee4eb32943406675502435265d9c32737e3be88bed9cdc41a7f7cf827975ad2ede76fde1c121b443a7c97f8cad8030a1f201d8aca881dc061f7f1abf6216bd7c69417cd52108fc9da86e223e9324400a56807f97101c8817f011b2e20049079f059740eafec13bb1370409143ca060818ae220e4993c3c5ed9e1df9374208143598021d69eaedd8fe1ad9922aaa37203045243b6c5b3d9795408cbd559aa32405694f6be52dd4b33917e0c4cbfe8ed893440bac7f53e5d21afcf7c92c4340a8871c9567387a8b69d005e5,0x801408484006c80a2242e000297640952304282fe047220a12b10960a382a1225a7f0eddc1848cf329246429550ac8348e7c8a079992449002083480e61f206f7520a37c20442d1084d280c0e2228c05d42d0048943597be2c685140283d9001cde4a5200d1e9acfb8017020044a40004c8ac6fb3a4126361a4248204e0518e2210081a1a445e74949316c08085d658a25009c0da4d048363b62d933828372191281de0844848c1e8292ba3337816823785180110543aa00854cbbf753d258d50485aa61c602117e35230900e430cbba40444871092c00b10008e40d46171052410b518366ca0a422b820075d00733a068c307c743e0140014b6520903c22ca31e293c01b2dd7404be133b2c0dff40080fa796b0c00039e7238404194c211d10822e8534a448c4c94006c001c10004b4062605137872c23baca4d626170d200c700bf62aa22c56521956531b404ccb701ac07869532e85098004ab96124aa78230f5ca248e4200449441dc1ffa19955078a99cde2e352492b28002710044a8200801252087091c67449918171ca9108521845f602848003878fe660484411231049b9d10081f6f117458a3b6231502acd800d82803108805208002edde89414006c2080348b67ecaa132925a073e2b8841a004814400042400d812c06d022e21a04521f7135e5000b302dd921004a018a0d614802001430350b882780006293554499f9c05b4948002eea902565119f55bfd6911aa39e81612627cc9be14755c86eeb001e644004c8ba8190c1f618ffb9e3404980e07185e71415d7d23116e10b6884644311668ce71e1cb68d235c4d4132dc5ebfc68b8426311ba31e62bbf3c9594754030c04335b75a900688bdcc171c6b7369bf05e8280c3b93ac52051a7428d8ef97688653628cfc958d51dfcde5a84121008097cb43acbb1c31b71a9124ac9153a9800d870f33329d96442c300f19c5011a2b2aa6f00f23a11039d0e9c9592d235e86d09121ace8103c30aa95108e3600b76d50fc4601ccf2a87ef929b62212020c9bcc400186a957b8ac949403eed8b093a7194249e25525c79800824b01c609124254000007c2e2a3a7ec33bf3348c30a29cdc44b075a3618902930d4855b6c7f8a402c9043007d48c0801aa1dfa3212219d0a0e79f6e8d82c9524d0b2a06516bba141504564102512263c281600109b5293211a4853acde41b119100053423ccb535ee0223500a050b8a80090507e632387129ad76464008c904791916604b83cbb93022050bf41378400431102d6439881104003081130916d608511d382e5d77a5600081002829081255c140c80117e47981062a2000029c18671e4121320ed30b8a188004050001000873308a4008542c981e101e4204337030160520082021ee0c000010103a89380008149cd00c0008d44d108787e51a690340,0x814834000020181c203010708000bc00051ac544122214d4200666c040274608040931243b633380ca1b911408a13bc1521068a0424a4a0120754200084547c0008758000241000f13005c5419a02102220064046982e9670109a2981500403c00011458c160410187988fde709d370900300d10413e00c42659881c95f0021c428f9c9f492100a60682104431220010c5e140c0cb23d2e22089004421008806c840012003ce9061406501888862090481081020628a154004806548e5822620c01a0054a0420001085232b5194224a539a023cba7c1860a12a0000020c04871004086188810050100acb20802a40c0283346820684b2ab318434404100899da80c4ab0a09208f9d50ac4e9183109f857a40002c95f606089c323431ef8846ad5a01291303a0e1283c600481209838484819680c210139809002005500709f631db0005008910101ee210045b6b00043641c01028881d025458bd08044200804870919101339c52048b721c0010486210240010100c028040eecd1043b3f061984d1e0b3521600903962803020080068dc0280872080c490060088834020a0046a202aa3a12800b4c0086c880848881b03a302c2d0a625891463b01801143c15a1b19d708304404d9040ac24001016212b141000a34b06fc090ecc09824d383c401803380e2861410883033482f44bf01115412d58450404e0e5020424324c04082458c1df08006a5510049208a2a006a00296c8040a04e0c018871641090022285040d808383cc8544442c00001200021081220308020118ea06001c4961019045101b38281d70108122084040201221059220000820408042648490000084040000a250820004248a4eda9044216880190800240b01545c180245021204c895644100012550409120400420a013040445ac0c142202c20010000004000081a4326082000635928404440583a2082512718d60150105d0a82850a4a46601402221034316a01c83e13154081ca053a0920280349109041012082850023002020088850c02410ab4810469007000320241001c60c084405165484807049a844158b00400d3a884dfc7808a4190001404088802886d2223880148409614066840802042a0044180163987907144300a0400018954c5e084314c01142451408980415102610c021e009b19d1920510401321048982000053a180005420942a26cb9d003081303821024e0b7808074407400cad0080800889410a08000a034c121642811907c0006c0840030028cb00151e4c006994645a85bbc8a1688e6c9094615a004d0a8004000807ec4008023e1e038b3335000010610018551a208060600a130d850312025954a8480520008403382861971e42002a3c00ce1b31a448b09601388810204408809b40745586287bfb308201490904008224020000071a110ad],
[0x21d53a60080051d9ac3812464d17c6c5dc209ad0b34a09057a2089ce07faf74e5d5b63f91f488c4cfaa486ec5f5ee044b701802cc54659b6f7d9b505ecba8b0515a6bfce68910c0f0af8d477a4b9a688790d2c065c4d6bd10552341a23632a36e88ea3513fa09bf1f8cc16d970d35123e4ae8df0a5f97f9ad2a4041348088071051897140de1430d6f19ef1a068d89bc520d6c2eca035ef3211c50ddc84a2680bd3185a56708a397f7ad26c9857f39a3f156e713397a03f0776eb2d4155ca666a354714188a836d266125e82a3e864cedf179b7aec3d2fa923324698b8bd30c3f15b474c3ff6a2e59e54627be04660d334439787be8f4560423314499064f466357ef067e11c956dcec365c5520d04c0cbecd7d507264884c8b0622e00b6cc50a26e7cf48e449d628a0794e7d21bca314d98e64e61f9b233ece89da8c9d79110804e8ad60e979c023ce4ee6850460708c8c23d17d6c49532d7768e0e06ac9e6ebc14ceedc69398149a0f9a3dd04caf24a08943e4e73e31e0bac9d45cfa80bae7c903c5aba77c4b541d6b800755e1bed5d822d1db38d8104f4f7b01020f12cb568ae41c535f783f14c408199ab33e73fb647165599bdb077b6407cbf200470aa099029e8eb68d5eb214248632a281f98dc3dd8c03ebcb9af553f0f0f9caf2ca32468cbe1737d45c3afc3eb58d0af920f6c956f9698ede05c8012fa879fbb3509b7faef5bc27dc72d9e1cbf96cffccb1eee5208f03ab87f606ce177dbff23a3ffcbeecb8799bd370500908eba9b56c57a1b6c2deefebfc5b84411ec34277398284c79c1050669042014d2a73249af809b8d4a9cac1b6554912471c8850426279df9209a17e57e9ac023bd152190095444089dac68741e8744e8042821d921001e009aa462b27868d606e02450ed9582b193f912628300c4188225ae16906042c081a12cd2e4c725bc234dc510500600786849dc0884c5799f04e4003edb9dae4e2ab9111905790603d09b04035e4fdb91073250e4bd29002d66500ee10000da00840a2a6145fe16bdd9047439d19169a680287c9028d440be0639200421f6164857092644ef288784890c4e139bc9a5a44319902ff27a482b2d6518b1d9c903e07889cc63ff1a27131f2e0ec814a061ece141240d8a344e467d82bbe7c5bbe20e55dd8bc22421c6188501bb4c6638379c1155e72e4c01f23c2a03ac30f4820101c75594a31dae8a331b67694f872700109c2541a3a210855b8003bb7736db001b237a998af7b6da07d1248ef97fc8e194707b8ac852418aa10fa169019a4ed5b2e7120b7460e6e98f61dc0fc571e6ffdfe08d7407b03849888a48d0779676f3eff1e062561a8fe09800d1be11773018dfc085f0468134dcfbd50503edf646eeef5f63a0314697dd18b0a6a96e6fc8d7e00e7f0bb84f9252ddde6be4d3421f3f591,0x8060b34ee49798036421ddb45ce19f0a9f0c0a9d738b29860b81127fbaf47b795fc9bf4d8757bb317f459c75dad8c20cc14e0c8d7a1de2cfdb8bf13864602fb4200344355d81373ea21907387bf10d05ed0229c899e64c291394863d220a621e008058578c8390a6475dec03c0a05791355513d6fbd68463fbc9ff337457de0391f8a7d353347aa694aea091ce480e02a4c4eacc0f7e61c78e606c62d386adfb620c9005cabb12cec7ade188b6aa22b22fc41a1e06872f29fcd35097faa287ace97cceef7cafa7a0e2fbefbda38ed445a7eae3c287ea46e8334193f27e395eb9bee478c6cb3d294390e7eb050e411d8f10080318dc406be1f5b151bf55f16e73e02d4dcd5379e67b84a1aa1b6acc27dfca03682a163748983a449fd22d3c5c4758d13e01449ef98c0cf8a96234e0d0e3bfaef33cff113d01d2452a701ef80cf9b4d55e9cf2fb3b490954a5c2e99901e1c1faeddecec502bf2dd8198be9aa40a2c90a658b6528754037fa67a32c94fcf1c8239628b10f8e20ad3a3bc3c06936ba2bc230ae483c2a554b024dcd03478f8a9ac17b068333292dcc033f54f59da7462a518de2558d2dcfcffe18335e56036a623a078dcfc68f6e22a3039100460a60830ce862b2fde8b12023abe4e5a10196d5f68b38b7f46d72c386edc7541b9389677bf21fd3d6d6434c835bf1b25bc9de7b11e98e9ff53db0472faaa9f111387f8a77d9d5628a4c4fe416879854ddcbef3edb83844bfe1390ead983d56dcf400159aa1b4e9169d46f18691623d204a8f60c0a66576264ac7602484a836810128ea57817d7b8084802f90eec642798f49c50574ad33f7521a83fc0618127aaa1206019c03cb20097a20fe1d00b0728e7e94165bd0d21e0e82a201a8440921555ee0888a483f0f008e86e549c7f515ddd6716a1b10ec172c14d47193b1e6e8eb8b15553f10209094727a1a08d02cfd17466574f529100883a0d86b0a149f63fc4e451a112165bda9dc62fe10eb9fec8d1306cec0e996d23d066a30c60c81c09840204743f3b679d65c2d2fc93dd039ffdee43e30b447a9f03de63cd18212048ccea8ac5f1bf506bf0614f5e29239ee25e500486e8fe4a31a3d85149f9780e895034d1a5bcb5812f77300a494099b2de980ac89a5335644768089ec3a84126a30e1044445b080844765a36534a2a8569e4de0aafecae0fcfb7c110faebf218b47bf238546bbe110708082e83fca6cec679ef5431d7fcab802fd0bbeb448bd201d1a4584b58471d04ae78efb308e0c06b5d41e1f1a90dbe20757b9d199a544a53d2ba67a74e92b09009fa12ea4534f3edffcae9b0ed67fc46331f80ac0f9c99773b9f30f51424758a157576d4938363fcdb1691c821fd3c3cbd82dfafd00224ee4e65c47e19144caed7bd63c08dbdcf22fef7f365fbd105f814330361200106b63189,0x30d8ac13ca6d8723c864060e261d1f688ee35200fc35f6f6c54b6512cc04988115eb9e2436d3611a84dc66a21d8e046860800223e0ae0c1000392cfd174145b16238413385c7180673062a01f30f58420acad146c234052d7da0c824c89884492650029f587c221b8311920b88b04cb0fb027608895f13590a3971f8b6feedc0d805581afe554872800b304970623642040058589a09ab1c94236d0697688bfd1b40b562456048f064661a03d901a624f12300d6b21eb2c6520008c9cbfb2d3a2a4892bb1300d00f913420a471004d038530004002b292b2d83c280e0622d99c0ea6dcc100086443c0e911100d809c2ca3ac648cc57d089c6885c86889ccbd6001aa0620c4a57ac0341e105c01508400241268629d391213011a8843935026077310818d382b901c71488b0004a02086b8c7cf2bb88568cc908120ad0a84c06301c07601517923ed420b3216a8d9ef1310b510e08200fac848a059788003c01b309304020c4444aa080405950d2200d15c4c548141612808c0a400e304ebc310149d0a2e91a25a01c11164ca3a5e630a8b4d0522c0032bf4c806ae45e2d16ca03212eb01104a5c82b12bf25c1a19806018029ab401a01218df60301635db88b73d69f94143069e07c129895aaade0566a5d67766161000f918a34f461500e4c819534079640529408b83000ec818090a11bc4174320500065fd5d7ac344322a00011b481513006044c76531311964e6404e200fe1e7518b631c38331b10001020112a7c5110809ef91d7144e4821a121c31501b01943a0c1bdef14b6f4eeed3b116667abd3a7bce586dd88a96285a3218d723ec4710716635666700926dbc1f00cc73669080201d9400f2eb0f56a9b2ff401f110061d08c99f356d88386aef9b665190fb090c329a4c2d1a012c20c306987751e12fd8c02d8965e42cc8e19bd1d0a0e86967c28880c24e2168f20c8386611335c0a0441b0df503f2018e41322815c0cc6d0a6da715e907778804513c38d4125100d4daabee987537c5ba47b87f7792825082c26c804ca88e309cc84111ff3a32f9c4b2b4c098b1481467c6ee6a210b52b88d141642e32786e19d5f0ca35d623249bcca1930ac33010a2b7f00c8753601c002511a050fb4767010c944512b550a80989c1028c5a243f7d45f72c5d0889cecb7a8d02e2eecc5bdd0f8b1bed431855e1e2885100ec13701b63a6c0192992b0f690001da01180381ad0beeb623a665cc9fb7a87fdf84b36212c6088e10650033ed7ddca1d847100c7b14eaba981a2ba34147d2b4e9b40210400d74402627098d110b4145911d41a80298422ca16016eb03c4ccf1c2de18a741873a86fb0f7404049ba4efa3c024f008dd7b102ba0409990b940a140102cfdfb4e16e5d47efeea5853ba60c401d0e2a4ce81bb000606b86fd4e4071969e833c618e32e,0x5206136521500a3c34c51098020a80a210584ce00340043902641ec4412266ce0000009340005c05032a211340602e240a91a0900ff1106291000800c202c24c008abc80aa142600cc8a6c48046433e112d170111098d046c864100aec71e832ce484de8860750c8386408340f07190e0620a150400028a2c1000c0281202030219c8fa420a2351436744c521007a0a95a08b1100080c469511f80406c8060042414684a1a485f0e82c24c460c1454410030bd018940980605adb1383401500000002010a11502580602484200a480cc5240103cb809801d2104669511002322f159033eb7e74f8c401ef689d119c0a089613a521ba0b73d0164080446094108a64042803f528daa8bf46b23c00090172de11591480c928791834600140032c0814aac10073409d07681423aa245a315040020c1046a82b440489501011a00128722091eac06d010be3f89050102d0b6164447040c4145401352821602a02121c1e0401dc880206d10119a2a4248c9063136a97a2a00c4d10400c60c84002162d1000b810e44805c9200110080885800609452443458d400167c409a0106105204e5264c8225a2446050098264a1e11410f46060121950000158fce4700cc043c044050004c840606440648118506af11820081400a05d0a8858102908710816c600a5621a19259c5768ae8104062480802a04010d1019871012214607b8524b4c08020c18602128882828046e6004182300ee29f402e8481d0474cc02f23e68be0418020ac53b102cae8bb19d0652085d4c884c14b71231ecb1125582876d8064001838247c94ca304033c1181a0ec620087518828888d4018214a65824300e5214d4816d277e7fb3f0406af85558943dfa00cfe9e7018060c71066afa2881030a04304c41b6813908161c606823410400c02c808863cc0120800112120020005701043082d921a0eb2309d007ce001a4840c0eb7a2c4a030c24db670020090282625f094215200c0040905030806c381aeaf6703442c102748582c81f003c0084c0041a129821f800354aaa02102120044800e014dc433202cd289d0a011100a5cab410869801f3cd81116010172b862981da0d22558043968f68640c66fe0000800080240ac36601908c048200a8f6640086800100c8128005c80a9205d38ad07600118c207c511a7215320064821e14e63b1d1e7621c412308fe458393ea4a2400309491540790000a195379870015d3aa337048d707646240082d7c5610c208ff5010802296069c65e285c001e0760500680bff250c0448004cbee00d2f0140b0438ea01e030e6608109875bdd0488da900fc087762447103089800046045e000c948202a005c254500240080c1b05761602d420c1ca00083201fb1d10a0081e491038804d484c34e1c58014f0cf7d2b965020219e87082000058441827],
[0x4f4e9032cf894446169182b68852cbcca3c5753e8c7df0bbc70a1c24bb8a7e04d1cb8d5d5eb3bdbe88dc20a9f27bd1eda81e9ff120a868e9ac581c061bfd789c4104f7d387f790b24ea7afb6255433fc943f850c89e8169a513f9a23340c15f8e3e8db1e918505be07bacd2f37add9bdf7acc8e1bacf09c919d8f4cc8cdae866b3ab61be5ab77ebfe2508e65027b03348bb41d41b21be5e29f586f65149acff410284b5f03f559c5f3d49572ddd0ca248f99d5fdfc27baabe6d167edebffefdd3e85e6dae500582b38153db31ff66fa19b6d73cbc6b2ae131652da89d572b3de078dd511a2ca3b5710e188809556debddbdde47f7a2cf29326fabd9b41dc3f7d3b8a8f3f73b5eec64fd985dbd3bb40aed6b3ff74393e2593cbfac279749969d463171199badbebc4e94c5ba7cd23389af9bf5ab83b83edb0b8126b4eb4c524ed7e6adb39fba7fdfff4a06283be4d4bb616139ffc33f373f9fc923370968f314d4dd3c856d6a3eed64008d8cd4a1ded5e6f90fd9e2faf8a72a920bf7b27ed8432678d2a527aefe92783ec5bdc025e5bea26913d107d25ec1cfcc22c9198e138e9705dbe8081cd10f6631e6139d8f50fc1aa756fd4c1049b1644c073210029b6014809e0de3e750381204188cdd53ebf324524248a1c442baea736577f37a6cf18e9a7e6bd4f4b287791be350a9f40176b18be01e5ed65f8f7bb027c41206ccf2092524e69f273a845075322959bd2575d87cd5ca65c38f32e33ebff8d9b38b8efdf4f462e87a885fbff7f658fea98e8280b91a53f6f58e9e9bda19ad3cea7ff06bd07993a67ec17f483a4b49234cd021ce0a8cc5bcaf1503ac94858223664adf192081c029c1452180005057af8ca5c84f701f368000f27bae013800b28e994c73801c13303287e851d141e4f8f06519e50b89b8449bc7c85723039f6ca9e12b2086fdd456fe793c252a09b00c83daa88c5d4a923b32870058ac2bed3cd276821716cc3569049cdcff295d20f10b0be2ac0e29c8dd40fa8618086e0cebfc9654a8abf33b23d66fab6e9032633c236dd0055a08408a6a48057659010257d15c9eb0586e3f9e5898856eb8433240d58a0e4759fbd411a9a42407f28f2808d3104d15811e88082f0c8579aa2b356d590b14d3a589107082312c237ae9fcb10b1f0e1913e26a530811924a82210470b8052e0e44e15d5204700bca022bc0e5e1010081ba04113d490d5f44b8ba0670a41930eaf17823a10c087022447342802882d091c316758d3a2283685710b1943c0e25abb3d95766f24f220f1470e80988642e285ba001f17cf72fda2516008f811822d5e08e1080031d4072220070af20665f23257cf8aa28407da84a66b08a9403a73918ed4fcfed870be6000a839d604719a0fd4e481264a0cc82100343dc031014c0496e092605ef30ed0058e6c048e9818,0x63138fe832b4e652e0b61d44101ee85e8d343de042cc119bd99eef17ee128c140f45dda0064de5f8eda2ecb2f31ecfb8421834319d323f03406140d51ce117b0047ceca0a57cc929ba033efad59a28f9dec8c0945f5e6b7cb09b7ee17bc90a2c76cb9ddc1bca5fd44a209d12abb8b8e32aaee0345a702b4077953fc8bf93e9426e9025946f4d9d96bd303a93be12137306856728fff4ad49bd9c59f0090a89f412387b87bdd55eefbb895059d5d2d318439e5e15c0d1a80aea3062604000a2b55f32df469e8fdaba8573c8050692515534552c98d656cf20c022ffd004324c3510f0151c6cade9698581f9ee23e9746504190d1d03d617a34b6a64bc184e0e73bb3ab323b7cd4aedba5176b99b3ff26bbe096fcb1872d0df7b1e858eba5277d9c0673c3c3f015f0c0f1740fa25e6c500c662533b8c56d6494b409420c010ca89a9b8d5af36eaa3aa52862200de271b31c1395848915e464a01b300c4247f1c27fc9bd54830bb55446f1f819c0c7e20485a2014dc5f0ed721a6471c66fdf0a3693ab0009d0c58eae6ced73f9dcc3ff6c36e2d29836a62882ffcee4b1a0223840e8642b9c628d1ac7619e6139fd7d3ed12f7a6a4cc3248d144aace7f88e2535a902da56500865f7a0b18b829e6f30bed6076d2103140ea3c4a4b668f1b274a7d7f08114a3e38491a58d5635448f3009e4dc4ed6e5914d38cadac0280729f0ca4662548888c051581227762cc48fe305105b354fee51bbc24f5109f63d3b0001efb95bafd50eaf610433c81783043134740e85125bfa2a6aedbca93f9a86effdb4da02797a018e76c2faf358d15555344e8b01057cc3261e79f68b26d4b087832f1a12709a2fd80839f72c0cfaf0ca186435213b38b70f0e939125cc0bb4ad861968d358ca9e34a59b203293358820207289135dc55b94508219cfe7d1a26b15f688ab150d055194fd6092d8241e5dffc6ec7b704bb287c1aa924f4c08597f218d6268c902830d4bf05c17690410881cfea2b793119451a8080b4c9561c76236d13781d3b38bd61a389c039c3198f7fd8d548c40b1c02b38802415651d7cb72089114594546f83ebe60421d44111f781f401368e6bd81a1c71a673980260a10cc0fdaa27f5493b1dc4173c3e0c07874bc7f37577a080a658c4d67a8583ff367cc4930c2e49b493b12060b8ae79d6e16501311076200bf88e3151261ff1b9d3cfebddafd761eefefec221e72b2607c41056b2003803bb3794aa06caf37c02f5fc09c98468f7d96d5bef96ff136839d7f787fa86e393fb5bdd7f05fff966aaea6c40c042498a86c898011ff216509477e1c500d00a07fd086fefd433506bdae1db15c16460ab1ac5eeca55bec4751f87f7dc9a79a504a61922898082a8db5ac4f1d03b8506ea38bd647c4e2a4a4663c87e08e100115b796d9ab8fe59db1a14b6799a,0x33a847c39f9d25a8e5148a29b24e8230190c9501c32006430a9461b84152998c00046022a05800846a462a720816683831464109d24006000960b1d91c000104273041a443181d603bcb8801d7224b1679832bf222400144a1863004cd2a4201000b04e728143a5a3c2c4306095502244000b108442511cab205c21f730414d880b015052800a82234604210e62404210083a196009612a5f03912e0ab4c422d3e3156e8a4c42e3a4c8d6bc06bbe965293ae73280bdd55507d2cf40062825b60a808d73238bf24d5d128435d26328ac63c33880d63880d0e98ac800221a54801084482f6832d0882e414646818212092a2a21e14d1c0462873b44025a4ab188101f07840845ba00a218200b70404000604020044c213de82806010e5800c000110e90cbc253410130233a4781288c70104202245457a170740010aa01010dbe31280618624580f60caf51199f0030849248cf40c950c466543674d1e00e00f3f0254029918100209980004263da0907092691321a0005005111529846a824d423a022c65008620d50460ab18e1698dd1373a6e9c66c0c5c81f02e35c325cd7281c46447e41f2ec1018b59e470160e01425a7158baf6b678345112d8235f2181634430921493369834ed63ae05890d04b5e09fa3c3daf740458080a21484a1d1c322d2903d831c38891000a53b18512c5721600604452251282fe2b83d652422089a0212031a8671074887d64013826018208c248453e09141e001540c40e20015002158078846f80d030107e0c96450c281041c0090d0f16024e42246850001bccf3ee85b8018a0374f93cf65a3be9ee6dd5a7ac3aaf9ca04e34ef80b01a600e6cab1a6e3903ede6fbdb6ac00720e39981a8aaa3fffa41ca3ea679d689856010d7a03b4cd08b2471b1fb01b422b1b5c8e0aa6f170740a271fec6c24d00126a6bb3d5316a33a04f2588e766fb3c4451209f5aaa8c4a939ef133fc35da2a09373924bcede9313359caa926a8f6c64b41096aa817f56f7455d757ff3d2e45775a8df36c394e6aa009009efc488c3cf5ba4faadc3c5bab9e7dbf996a909c90b65e1c0e89280200f4042d34ffb0affe87669b4b6e2c00c57119fe80950f3d57cf4028460eb474065096ae251e5bea28297ab2440f90adc60fa351f45d89b8a84f067c24a00ad465244cfaceaccdc80201243f0abfe00e15bde2035fc583f00de5ebd3a05efcfc2a4f0ac8cf66dfb8c48e7ca040b825e6e1372fd8982a8f57944997d7c99f90870c6bd7c95aa190e4803fba846f123a9190fb2d5f04b8f5857368bc3b4945b122e61086f87ccf56406dec3dc995b85e87fab91a9c9d9ffbf529d99c6d9afa23301a1bac2573788ffdf2bfc58f4e7f103108401f56ffaf55c0a5eace4fd13bfa7f5a3f519cbffea5fbb5abcffbe7f029eb1fb10b926f38718347c14c67,0x3400f4203010b15319c93897310129bfd221ead43c9ffe68f50e1306b2acc108ef8bb1786c0371396091c010720c1545145954caa7b5d45f92a3ebd402f6b4b8365c0051c46e60076040107e202e4089600032138292094976a040012003652912c4303081ca8f81b9531418800aedd2ab15040b000004016c7024c04ca6c1057b0134aa503e535492324453419c901c19318ac8a00091484086a11c947711c02dd8b004072933d53603243ea202400b0c4600d7c3c0a25b011e8ab69d25941646881009d242835e271d84ecd80cd530e1c407121c352014828e28abbacca2ccaef05ca034116464134ef3a26117b440350e8a080fca845048022800006041469a489583890453b46601a044430c90c1828ceb236d4400754706549a7052d042a6188f24c4cb84af8fce91d5c5f2298b595890c4c63c124b69410060c05a4202055f3aa80b821097105a775c05fc05bae1a069f126fb09989c847602943d6a508d830ce26a474c095a0a07e3b565640004488048005e8b746ed15661906410c1c04842822858c92aeb8844a42f9600168989912299781b120030096a0ca2880084025803b8175521be03fb7ef61f574e1a5032540002301908080267d190c6953f2034fdc10e841a2f18c50800000299288056e080e05d710501d19442bd9060c588083c35687e740e9c5904463aac0a8d40c10483001a6104008080db89194d3eec5d5300de904c09c60229f000992e00531c97aa001ea964cd8a5924e4989426ec122ab0409034010d40f0704ea183c6c08697f200c0a243502c61372e934d22fc07d7d23b091c8204c30c0962cd30147632d03518a1da20b4814306f81991c790a7b5c4ee018f0cd6761ff5bd873b0ade504348f08a14ced1b39d5118768e0f14e43369055b08c08c8ecb709dc6342b0530ba54ddccf084081d32dac1f9180b1a2684dc4d501a5d5c0dc7a389a2bc722157275d786f560d33882453a69ed41c93028f04d4b411076816f9e7f082031d1a480a81039738f83188d01a1c0d764813467c5402a64902a841d924020282fd7338a6455141009a5bcac28249a3c0f2168da6d056f712cb4a0d5ae2604a4b9e50c1813d4d018e07c414258018f73f02d54a0bf8292028c08160a0a454011089d22c1a13a80d15018204171368029b240e843a01f46497161743b7f1ea5adeeae1979a2e404d06aefa3c02b23c200c7af02a8f05903528949014dbda43edbff7279fdc1ac8e857dfa51083fd8420d8366ac778e7108c26ec586d1b4768053b106d8d4223848000f1460a48cd96d3889e9ff8d471bd4105c33ca9bd81981c30c321b58802c2e4122bacac9ed13840180c8c445da49e03b5a64560020d380830b580e10955a84de81f2dff3b7a2f3f95c6ee1d94e5003b63d0d49184121680b30a4e8c24a684e00c01e6ac7df3703125],
[0xa4d49a5760250806c82c9cce8aadb877d7aaabadd5c7f2189f7f7f7245c8effb3c001202aacee5c90fa0e71537c07a2354604968a75aab87775964f8aa5842fae82b3009e5dc22119d8e08205713d3d5dcc126597a0aaa2aa562601503c5411f364c47e5d063437ce1ce33d47f43fbd30e33947796b98eb5eed0437bbfa6759fce27e50bf672d510a9afc9adabc0722b64e5823314e50dfdf47cc9f0fbd2456fe88261a3bc4d27fb82f9662e7238c05196d7ef40de24731054810a83145cb0a0402e395d60141b06758bc3d2b36b394d5e1ba49cb1021c0c61de9e11dfbadebaecfd1938bad35a2246b30c33a5922a7ec05afb7a32c0f394b7ac53b70097d7924c6e7584965688d129ec7fe3fed43b8d946c717b68605685b0ded335ff62d202cb8adfb01f0fffe737ffaff96ffb47af1e716d9ba51c9176a7bef555d3a8318669e7bf2d9d585ebcd7bb957e161fe040af214be4ab8dc16dbe0a02669d79bd7763c865feab7cca3f9a51dfa9364e8eab17fbca5f0d407c89521627cc02046a8e546711c9266277c62891e43275b92595215ec0411ac63aa7033cfa1eec7b849a83bec11c10006e115e33f24e1e67ba3ecfb48034e6a4610ca8d91609ded46f0a14aa0b9df24a2716f0a2e0017e2e6fe8ab796217eb8b98a3022dfc071ce0703ee8524902cebe4998d72fca163f4bba5103000ee044a023768d84d5060d1ecc11629b2d212ba839068449f8c169b089eb77631ecdeead84b734fd9abb01fbbffabe2473da79f42ffbd93ff9b147d7f70dd82cca988cd1dec6100668ad7420997f39410e0471088a24519038b67e33ed2825541e8439dce51ec6b7fd4568df60a60eef0ba579217b4cc033bc4efdac83ba4381178748121f500e8ab7aa8d9346e85db923018d4336a39ad823b54b53895b618d37ff870a7fbc8573c1be156bf51575ddf0a044a12e089f4c60df6626dfb1b30abc875fd10e5325b734df5c64db50071534fa518379e8abcd08c738de0a69767b71542355859e1f7b3f57007488dcc60d5bcc256cb8a65aa40b352db6b65cfad5733f1a134de9dc6143cbb214322e79b9cf0e163ef70704391ece6a60d84bd3fbd0bb7f71534e49ac67b6cfefdb3b95c706bffd0e424a1b50e1fd37760478808be71e21a84f1c92505002e8d7063aef58df4569f51af32f221149456cc15cfeaff38bde6be9430ed8cd0116267c3c656121bbc436dc1c66e7fe9ae40eedbeb1678038d480b07385037e8b804e6fb8200bb832f1b7aca2044f888839e01886418669256e38799c8b529033dacb92bfa8830c964cda3afb1f7d8092900bde021e6a56bf07b17172cdeda712cb184760e387528b71f457b508a65e8ad3fcf5d1d1ddafe6865fe1c4b5ccd504f7473b75ebbf1c84c48ab7e2c597ef004256f0b70822d0a1f65d1d6bc0288ad979aba914,0x5200a876efcd0028549ba6a291c0910373a0b70bc2c8429336071adc854a29fa850690a7608a2dd9b7e0e3c521f636013de6c89c637a0d28d142ccc4631b539575a2310063f080479dc1f4c05b2f5688a4e9d643aa56116fa47628055d5716fb25e053ed80339a4b3d9b44f8bc43eeb7c23213876c24e99d6ca00334f306e7fc82841102fc509f9487b96d3791ba049b5fbc4453698451964ea200a017e001ebf98d96e38682fe70d07b7f9642c44904dfcd1b64c56cd0bf68da21c2255f38b7a35e6328d002120e526347f223476ee4539624386843980cc860900ce4b75afe48d6f0ea38fe3ca0002f70b0f4507a11ec7e7a628a4efc8c2cfab80038ab9b0cc54a336792d61e7a2c74da05143e155b5af3c361151ca58699845112cd3d5928e681414aa138eeaa26cacb70fcc9118b8ad003c44124d2f924e8b648b3c6096004c3203b985ad629566999115257f24f3b0338dd2c3bf9517009b35e925bce1c639b3582f0dc2e718811178a0015cb082444b7015a5afde237944c242292cc21f2276fd1274bf3091fb1c00ea4e0522761ac5d6b18c4ccf23288fa446868513ec493451feb5866117289faee0ea83d70d5d1b2f36c6ab8e3bd078841b494a4c18c2254df458670ec606010cf699050f4a73fccddda3b50ae46e01c0e14e4e472b1318ee6a22fa21e2aaaca1d27c67a0760098b085683a2369885a979cd580901388a2075876bb4277e41189a153a9a15d36e4df73d4d0c7a258d8b0aa1f99f7b8e0473a2bc148cb4193508bd93df63009900c8c366dc9281beedb43dcca35007111d78e9e10fb6e547ba720ed7b78fb4b6d2aecbbd68f70368b6d05568d909c3aecc03a95035b0dd0062276af0c5183fbe94020748109a79ef0f33fc4f92a0e887d1043aaa49f323e99b828311518b896551abbbeda903b7807b86a2045beb2a091c006967083adab1ddbadf399393d4f655bf404e544e50690776f5652cdad7c5c524f974844822109094423d7c9e2b8f6bc0126b7c65597c7bfa0722fc4a74de29b1f040551ba7481c0f473e020cc2b853bc42187344e9da631aaba51532105579cc0d553f6c1c34ef3ac871a9c88f6add5ab3d7e79b546ba764cce5e6d52e2944d3037ec1ba482a80b55c4d04891940c710d6fdfc9550021c09b002c0173925f9071db0fba864912652f59d102103d04e1891301b75a13f032dd1280d14207fc160c71927cbd4097403d944881309da8055ff5a001e3c40014c03bd3e0181065617aac30ac080c80b0084bc2bfea5f3db7a7fca1da91ceabf03530619b2b312e38eb7061721783da0013f20020fa21c4736b716f73104ad9fe60029c0071f30d98145061fea1022212e6d804021e227917ff32d67a547958c29273f422adfd03afd6e78909198ba9eb0209072f0fc0416c40010880c030f408d531f66665a,0x96762f09480b65c214b0863b4c29ca168b34416b404ccc0d789001c04bc101813801201d4770c14305f8a6340b8820c971735411c81102858e78e2599a42e0002474a46c06a504a0019059fa0e4283868fecd041585e6604219856a102e15820da0519265cd1008a62ccc03008c30083046200806628062d0599060cdd93800101f9b3c0d8532fa84525b800d8d080660483115c6760601ab18012204ab9a140cdc20305edf0114990404c189916279c7e3540b140283ed66336c73fa804145cc2ae9075ef8fca9a0900519161201b48d26038327b020a91600ec00304207a3581420305800a4002b403190a254800187c810840538aa06d70a8c6c814a63255990c031336d7184cc370392582e330002f0133d398f29fb73820c7e7afc247d1810e1cf6044042086828026f0c128014bcf8b64f8f96a41d3a002251c115a1b1308445562a6a14321c26984e890a8106080b04a5c420683819c4cca083c00603c0d2f000d0b22c0485b975449cca074da05214ac034414679791e98c8f91e107f9ec09a2879e88040821e158a16f22a1673b09edd1c124f20f9111283b26c40fb01238d1662314c6096682b011058002afa255d09eaaed266445906c166c855603928000a2199015e112e35894100606249991dcc4b23d021560059e02311cda4b4852cc56a6c783c307f0446716dc6ec60dc011fe098311a4004043f314ea15200cc9ad00340522a76232d289e8218252d01028c471508ce00481c1d245b1574c4c842b62bd400e9c0044182001860069bb592502325a15ef19a1686e569265cb21068010c511aba4b054a280812c3c9a9d163c2272bb9350b02838904b50ae35ec05625c80e323bbc4ba00055546f3d6ea80cb7edb6bfb16b487424152015426c1ac25474812c00205c0ba4a234128812c008caf65cc84885225b80258e468a2bc251b25055e5a58a18260401391248645068804a90aa183949349733a46c606fc9114090603770226030ea2028503c84c3692c286a4000048168e78334e12120e20307b3e458a51cf18c82c90661140888a0293eb11640de91300aab4d978b952142534903c52012a939210ae62020b052e75a9e0500b652b84431a03ad4f189f9c098a5c5fd0d2c0eb47789d28924d0673b7f2b9ca640c472431428988012012446dd07e48160554ab6c5011420c04017e521c606cc4025522c69e293d39816dc1432c82114a08204640e788148c49415d50b370e86442989dc6dbdb065c991406400c0135dda9c1368045c0c413400908056c28443ee4268542d21cec0c1a4b7388080840062335652a7f4606e81930870e80826ee50601dfdb427b8e0082421712ae4075af71dd1122c03040c99ac04514910aa084a6328df00a9b53021800391022dcc0d80614957b1c80e0beb66b95a01a292b07171d95118565885,0xd3ba55825359ae1197a0a0046c15235c8d1101b803e00b5648f0ff016b539042ee726df823b9c0e6c6365486164cc06ac0800eb7923da180a43c61db76bc4060da3809b51e9337a566a003598c4b5f6394131383a8ca440394a997fb6e892a24e25d02023a84ad135aa291c77bad8d2d3778227d919a1ace27afb98b02700b8c5718641122686c272bacb42cc63746699d132a2c31093aca15022e57e818eeb24772174b21201008483bf8116145bba028108192c88e0c528b2cd7b4cafeb5ca388592f28deba5d5997a7a23edfd6a1212e9b57bdacb0e17b3577236c531b0510723438f83db53b794858a2b4da3eefc5b97e0edfeb1014a000417db89553cf802beb4c6292bab5740c83c788790c0fedd0e2cc646e18c188e3cab41040280c513db0e311e43eb55393542810b22d490251690a01a40b9b63c5748a2cc40e2dd6e30f2c0f0a569ccac00203abaec51ef0fcd033193ac26bc2ba24d21220314035086c275b65698b6b304283ffb912252cdb2deb4b4cb303d82606103eb29601788f184445306114d2d3da8cb6749855dbd0d03b4a2e30100dd4204090bcdb18b284ad430040a4a8e890d15441ec801a5d102cdaa751544210b98471a2fba25bc6591b68d78638e07a0e75f7aa00e3d0d95b671a23750a12fd33225225e826eb04f4f704932958047c38524fba9b012199ff63377e15e7fcce3f87382308aa1b0295ae24c6360e2f1911f97f0576075e0028040184382e3465a3034c71e1f64ea8931a42c434951cf0672f7c058d9440f63b0412d8b44617e401a6749685c06582703ef97b862a80fe555bf5554f66c4b4e28293049c34c8258d08b94b663929c59116d59de2975a2f78c44c00fb8a3804023ff60b7e2414050b44a03232e98f7b197f9c1d8082cdb78350a0483747f6da8cb7157110401565e963dc5dfce61e8c5e4060e01c4a20d0a22a520920e04e989a022be35aefcad90cea8038a01682b32bacb443a6d86dd8c8f23ca170c5701c0d11ea7c55202a8e8ce36af5923971bbf57158c3ac655b196e34eab507ef9a545eb40db534d3a970089e45920b6a440264260b4acc07018dfad57f55a763750c40c85102109067fc939458bdc19e123063e2c7d277a34a2d61e0b4288df6fc6df2790218095626047912801ddbf67f781daf1132600553e16c21048027d77ff1eafe87acf8df31ccffc8ffd55d1efe7e5769eebeef8d6ebcb01e0bf8b7678b71678402ae57731b9bb6ef777d283df8cf1a610076c76ff5936e398f5f3b6e30283120ab611c32663052965a6f1a61c62655f418fb758dcfdc04ef6c05e762fcc7ef89f8ffeb997991b8ef26b43fffb861870feb88011e06f55fa8bfdffbffa4c4862a1acb68459f17fafc1c0a4ee8e45ce7ffa7f5eb773b76bfca4c727b97e44f3c16dd9e475e19cae1c72ae461115a1],
[0x142965ba969b68ab91f86161185243c94417662019b13a6b6530f201250900460008d00410540e208465fc0e0898042045000c0f4884b0b839b960edc2032581009187151d54751a2251750020464a1a22c7db253108b1a656805809cc948762d6565982c45d7c8218f8c6220e8910460297ea88be70f4c22e04042c8005e222a07c62d1900c146a4a42e30071a63d4e800a65de19006282009a9b3ab82624c0846d1490a4781019180608d8c880518971060ac3229c548052e159c376870b302978af012505130457344778161a4b5435429898300c93a26511c90a0663a4825f3264f40c09e5f7b0381a08d2c94781996f945c6698040c9b0300056e29cc04b81b1ed061872418b82da0350b45b69071623df3a2084084aacdf79e630a985208686d004ca390ad9dbfed8132f474da14403001828405480343426170116a1440781e63220300a400043b81c7ec774d213d067ee280180f0c59da71f51c42c3b8aa3160264c6d02778cfefccea80176f5f5de9b9e214001dd19980894842c413f5840a400a6a9ddef000a12e8a21840e90ab10734010147150514511b5c7786854a50209782d020829362650c10d8401a10128225140131e0a34051c4d0f814b51188e377f290110ed4f06008115c421b89fea8048e15ec708512c0229c0675bbb350111821101a8ccc0a75cbb56888b5017f7e12a32232c1c302b83f3c0b84844c90000404a08101244186331992633a38f1301acf1bc71908053d436b3e9fcfcec84b20f00d8020a0f20040109dd8030ce0d2dc3b80164341790e35668be084b7ef959d73aa0b36082c79f6c48ec90fa98173c62762b954599fe084210f8172540142bcd4c2e20bd448600212652a8a3c9624b7eac3b753c30a5b579d3a24c24338ce42460dec24100b075c661fd1c9574138925f635a5dc66c986eda604391082e0f40ce37f5ed935c265d9ac87a08440a7714887a4a020a4d241d8089e9c63bca41bcc77ff9405fa3862a151e9ed990c5a07c7ace6eeace73edfb831329bfb4fd7c07c5502e04fbc18bb4cb6bbfa059e8e679cd931e6038cb52561a3dafda9c9616e5e3e9f4885a08a4860080c48823442a2800e1ef841aad4e69dec92228043b437f738ea4151ca7ea7c014c06f40525e1fe69d422a97d08963728000201245bdfe4536579d4c74ab574e78e3f33408d7e1ffff7664f6593fc0dc18bd3c0769ddeea482208030248f8343812001a1c5232753fe2d87e9a315b181bb949f5bd40751473df7f77f857ee31ff055b89229ea41efb8f7ff4fff7c893caf5e201db3925a36ddc7a7cfa3ed8de119e0cdc884207c0006801853d09827a07fc3f5de663bb329faa91715adf77241f9fbc22731028ea5e1f176fa703c201fb5ecfefbafafed97f703d3a6962fbcde3cffff7e7ef6eea341679ef7362c2d0514cf7,0xe5c9442914963933dff4266b4a5e07f004d7b56098333f5d39f6f620988bb1776e683f5fe12302244e200ff34205a1ae53b8669c13c1909f8ffd3dddf61f9c12046c75f5ec0dc3c85959023fe7d66cbe729d5c97051dfd738b5bedfb07eb4f467a4cd0bd464938a8407016250f2c32c9370bb4e0bbdb5f02f62bb53f3055c03426f07685dd8ce014301c89402927bce60808bff4531ab00ad102af2fefb6ece4ae6e2144c091276de3f7797e54e20d03284911231b51ef19457cf8939835aa8815070c80b4030a5e3b0cfff692ebf9e8263011a3eb8a44ad1254ea305f7ee3d0bc3260eb1308c176af1529533501e4c2539afaa9e78c9e2fefbd7e0c1245a5a9a52cdca477b6134f905de40a4fc070ea468c6017e8821010385e3fc7b24be946d25df2314a73841717f524d18bf9fd9b7ba03b01221a318083dae7837710e29679629e8e15a630848a378eed4cac82fcd52ceaead6d859cf0ed3dc2a97a85aa305a250f13e44edff4a02e4e1f229f52231bf4bba7f8f08054d3d4a0d99ec1f853eea05aeafb02b8073067163033f5108421511509b393aed927dd7565e5cd5d5278c2ac23a5857340e3b0c6404bfc72e7b4582637df913da4c63916b0fd80f7e748f5be3f73a9e869e3535b4884a916870645d0be14ee0711d97e5685ecc51a71bee5ab982cd224ac98ba45148e180f885f21168203a463c21c30b39d2ed93a99b7ac4694cca88f9ccbccda7f2df1feb290a3dd522ff11d49c16dae01ea4ff01473716ec5b2e9dc152e4ff326166be786de7f4d7da6f00180111cb80f68013208df00687b2ff202d16cf17fc68d84bab07f0a6c2103d8a2fb4ac59584c6847ec34b6d2ee350659cf3fdafb81f528f930c288943649f7c5e14de477d37b5a24914647e087008fb38da4a88384649b02ec2b61ba6277f95e27e44b043ef1f0840772b25908d440f6406dc41c1dec630a28b24026dfdc16ecba25f09dcc5b629535519327ef999e3d55006102fdd4d6002b5aaa8313687bc37efc7919c43bf58f6c4835e80c8140a197ca17630112a4772e05c1c0f7c5d0e560ddc86fee9e0d7322dc40ef1f8f35e5d682004b99e61f2bea4a6a125c2cef62af4eaf4deb6c4c49ef630c93037885a86403190c867336867e846a2d69dd006530497f09bf9fe88028ef584af98af25d4160b4113472e8917fd9ff69645062407e0e82d1038a12042060714a92d4961919fe6c9f980001d444e73a7a32608035138572fc2fc2486efe280bc0600835a084245eef0c09e9d8c66082e825c7a060808041006ff1a05a9be9a7f06646d81cfa4135409091984e393a88024704113d64416ca312523840193f4cda997bfa485680025b0abe608403004460028213ad429fefd502676a5ee5dffb1b94e882b3c9b5d7ca20be0efeffe342ff33fb150ee980c81351ea53bae7,0x8202502ab117649c47198795f50084b3c160140d0c14c1b1ca0a1b8268ae77274a682d5aa82332b349620d8dba35ede355a8c764445409c05d86350aa6f81b101242be01f68488a9117613304b09304f78056400581205904f59a7f3234122340093ca4d2c93a491fc3221105038878515ad18770419000441783fc43add819c0741a5086427db094a880eae9a8f29042ee64aaacc6d146021057cd183908886c583c8abfb06d4e0ae9170025456998a8851884341756c16014c92bd886c505e51511984840402502c447e21e148244e60887d02a05dd506428453e00061d00044063641940128fa00c2449a1a104dfc0d0481831a8bf0c3a0f035bb4c722372640d140d1b608aa903877c4aab497df5e95ca2884b950413282241839c2145d5467c02bda2c0eb0164c0522920591064831870890218b0302cdc8c7607a204e30a0673d8a0a779dc41a483392a888c0201001d83c09023a224f0218261800390c041d04823e4b30847e0c0c00100788d08020000418a08113c2ea9c7b568026f22cd93c8d5081766aaf464cf83490908acd15071d204eca3824dc2e5592c0b1fb5a8100f2c1d16afcb0401b0c248fe9585004d143210003198230c9d9b2385a80194161c081561c0be068c11500b538f96fb00095a10906285d231c255caa802464123dee28651c38205e4ca552e93c100d76a18ec8d6188ae0023040b3f8241655e7a99513412411452988800490b943b038ec7e68a145c501ca2837c07e5840063028e8a1c298a1f7e0d41dff1621809040272580b089a1c002809100052c61bb00245d5083ec5042687938022213cc25432181418d42c30a445455a4d8e9394c8e633ca3db6840823a4040002011c76d45c73481552100cd835a16d8b5102051fa2191c499ea4e28ca186b284604e254082eff46020a6c6601a63080611b0003f719a10b9b03ada651599a1aa04bca691a314cd30041d29b091e064433453f89434aecd51eac4b52d91b8ed20558dc50dec82020031905431480204108a960462b73c9c080e830126026553a5703c41a34f008c8044e1988201e4a734e258015218e82d970671438463560f40846ac64dbd45c1439f8948e4488184a807da98f14289e09188404859f017058a8c949919d881a1e8c19b0622b44404d0027eed1366b3007283564f7b940cd8800004200013df4e28508100400c004c00700860380801c491140cd089a84780b40201888008080000200020a0360080040eda2002a0034091240085618004b180051a02340534240002000100940089c0021500003084284a388143414080706423c11a301c883ab9029a1882f063c3e040808808c098190010038884008acd880000fc44a5d4a600f0c920081000b80401800a4404010e400129319485a08400004c00014082e84e0708900002080ef223c0,0xe29921563488e662007e04a0fbdb8442bb3614fe606e802a7898c3c9165c698a50512000f1821d730043200d0a848548211b9692038d91f821a881151458083bc3e00840b795f5368000887b4fc0a310b7a995d8ea9c8442086100c30b2bd896da824427344c17ba145d7228693611020208284fb84dbc618d700d0ca8a7faa11b94bdebbb30eb6a5e6f549c068c0a8040425449396a3cd9e6143600424255b494ccd7c075d4190112c01d888ac8614d6bca3acba8293af2c126b2442927ba7cc0e963a2beaec8bc09881da17361bb3d533428c56b322e89cfb081eca9c2918b0f0d084802c93093d612fe42c1f1212d4126436496660845d04ca2411870c8190020bf96c5d71c0b66a9a1590be810c1012c25791363d03d3791c586bbeaca83401314af91c15c0820a892e0c06881accbf41ec7960cb37bf077901e051201cf0e8a53253588a23c0c05cd2c4525a01b4af931521665c710327b8fd985e11403e410c385403461628112317feca81f373995ede1e05029ae01131f8401311b28d000415202938b351921eac0022d66244e0600a6c23015c20803d30a6916c805814a35c508008103452fb130922014a2a964a9f0a6b33ce5004ad8440623ac3502aed4ebe08071b204272e950548281cd122d721e316b917a0c88302b047f95481a75467970e3a123781b2abe494934732c95e61e108170523dfc7be0c21cde2200aaf4bda34b887bec575ae624c01144fd030a05000eaaace15d0e23601a00578cc551f5a3f6412d992281bc09512456e39c2106d4f261b25fd133e161a93ba04a69000a960022fbd1c04a776af2c3198b8da769672f51ce1a3aa6b736615cab36019567e96c69f4180dd0f568fe620821e340b60aa967d333c8569254a7fa4be01ee2b7a241504d365409896acbb39a965d10031843111bbf94d824bc6c4caec58ef56f370dcd218aeb6616457f8109e6106a13ebe3e74a0c641d1bbcc2ae0f29c91002849438e9926640113a8a1008731b046fab5ee1a304a5f2fee7752b7b934a8203e8ff247f51ad52ac5a8fc1ba3834fd725a398d47715a13014a9dd7f02fa5b79228eb03c53118a971a35a0534b461b23f0004728212b01abb479e11b5fbfdfe9f6a5788fd260a98a87542296884f4345e171460f5c9d923fb17e49412ce804cfd8d88a939846aeb897bdd60ccb11a8091c202f3519f9efd83ffc7e78087f7612b4f2fd023f523002801c54d61ebf00331b797cb9b4bc37c120fb101cbdc40d6f5ea53ff92965b68885630e479d0f28bd163b443846b63677a3aedc85ac4c931c600810322369765a581d028240c5488c6e2796648a00600b51fb85ff1763b2624c5a3b451fed07512e3245f94204a000c3f4200d010c0c09980a1103581e56a35bfc6168a2b6d437beab0b0081e94ed127388b16e18f85215888425],
[0x0,0x0,0x0,0x0]
]

def permDigitPlanes : List (List Nat) := [
[0xf7d36bf57ff8ffed3ddd02aff749ee07d9f593bd868ec13db74c949a471c0044a0904000d980c8cc0f9a493bcd62c206afdfb9be9b2be8be36c25f0d4485cd4dff1e43e80af62b4fe6fdb52e20f5b6ecaed410bb349d7be74cb05808ee3fef602e974aa8a3337f34c6775d10901f9c2368f76d3300b01fbcb5d687f40ba083cb7d059388adc277195f752b7cc3aafd5f0007a9f1c206d81bc4c2d89e04cd12a0b2eec91f6305eb80bd668af5ab656de898263b82ccbb511fd6f100552459fe848484404061554a2942738006098cd00e73ca3e793406b91f4c4af41379be11f5a0468a6e0124dc20d98ff9722df6ea6ff6b2efa5b56b1b2d081a5841cc0ed04ed252f2dfdeca8df6c4f41667d499111bf2818260e6dad66fdf14269f4ca0369285a07d8ca4746fbaec801275f8539925ee41df1a868501c840e50ba81cdd80a8a21d899cf700481a48986fe007e03daed19f701f5d61a832630794900095ff387d548ec16657b691921a007785643c8980060168f17ef76c6bd9bd620e86d7967313ec2cd2d8dafe0c9b9317d5ae68d576928fb374c4011b590704f914ac1b209f492e6da660bbc76d327dab33d7f2df96fb6a5f39e9cef6cf783dccaa2ea36b42c42360885c77e8ffdec613dfe1d2747060a2ffe1858b9ffa41a69ba23dea5096ac9165d1d5542f0e361b8394cb0840122c789487b639e4063a22821fb65defbfeebe961feaaea9196736bfddac167a6221c13856fd1e63cb036529dcc6c58500e8bc3381d3914fe59222beb82f41abeff757e7e74c4d20500e83ca4701021c6d1809426421222dd71c67b969cb22081382b8570d70665d96da60733a567630ba66119d6f2b3e01c4009f450885002a8a0355a80002efb5c10f8653d55a2ac9cbee840cb6dc85026c438045d50bc27e37448e6f83bbc20f437be25422279eb7380df6ece350166061903d06cdfd1dc9d0c6f872318d450d9ecdbcd58dc8c18553830016d98b6befbad5058c0dff8a2b5ed0959b692850002100815027a006e20822b5b18408a6c790131b131abffdb453818e04c4c2824567872f277fd9b9ebd041c61c21abeac87f21da1838fd594441bfd6eabb94dfb14f23c8c13781a316b773ffbffd9fb04c111984045f32b46e10e9daabfd74e4422cef180605a2eca48bbc5ae78a539148f0db94c41910f021345e7285c057211c103bdc00aa1c100458386b23d5961dc747fdb7666f700319ce53c23b2480074000c33e20424a0e2e2a5070e0f13820b60478838c81c0fbfffa74b5332f3879bcfad00a109b9be2a292a08e1406ca3d827fd5c1b7b009922b3a0a4038004618078471061afa20400018c4439f06a4065084a644824d00b7d0f21d94748e3ae2808040ac1f8404e1b03ec401008c0aa88385020724da48000c0007c490f85c8d09c0618b58f5f6f52f,0x65c884f1021c0102ee3e040f8b1a8dc9e78161f6de5ffecdde3bfae738dd21c55be6ad7ae4a32dd67012ea704ac1719444a0423032c13126b37d82c0251f65b86020f46524768b93178013d877224b26437052e9a9ac4e1b156db5ffd9e855bcd9689555144854d083fa13ec6f3dced0b30895b9fa1050871a597dd47fdecdb82011e32ff61cd4d4bf64ad35a2f304b1511bb505f08d31848b6225051b23fd5982c4db004321056d06ff3d5cdc0a9357f05995a6c9733c623d4e9c1499245a29568360aa3cb8a6d79f56ea4490a0d94f9792054f89398cbb821862218848e88fffbd1dc12ed3122cd5704820c030a200dc6f104ab4084b0a2da9c42d13c734686696bd022426c285dcbd534a173241e0956cbfd3b355ff7196bcd010c897cd2d75562de79f4b10441b7d2d8227a9449b9fb692e45e79fbbf7c5afc83e310e2344ee6326228fcfab5347425da5ece1f538bad4ae0b3c61dac1dd64a2c964b240302a6022ea4764a02d015dceb420c172637f1cab70ef199ea4264652d4b3951c2ccab011126635d76339ce352ee479f7f372903effee728ffa3c8fa3dee734cd5f192d5034b72f0004651744f20c7d14a98b43014878257187e7ff1e5b5f02a76ee450d8fffce8f906fda202810ceaf3840007c9600011580195a9d2d4be1aa730d56d5c8d414cc5c32abae9eb630a404d4c0d10da72cff2f27c5f6780fbbcbb00718f9cbf121ffd4277eb9401bf0dbe027c73ddd613cf3f22cf49f9902389e6bafad038e4e9c4b3053d1dd424941e68c1500c84b729fb2f80008aa4e132e814028a5980040718020000000d120b5088906200011090560f89002dc2541916322437a144e19c04a4a0ff4404ff80240088008b0a101e20e54000e041ec6502309820040a755c2c40a01010245000ab4f20c218a8ca0698243610142291273963461091092c51008003100240249ac8248000444312008180ac00314d49845a82121850052cba97af6110d81820ed308285491148981d1924f08ca120f0501c048840459f09d6604488000418a0a002e86544000a2010401164489ad202f3829bb8260220228ca03de3048980cb8744b00b095c4e21239e59700090706c9d4423093a528809c953028009aa1e23e20b02800a874432074646228105008160800424270231e098c448859f7310134964a80050072041018487aae00a1000634001067d029a21020e0e39303a09e198c0451e487880854c8c37204760a2badbe60d1143aaf1b9ba6a032202166137628aa400b1f197865848000000006a915049100253b30c4312542ffe044280848139e107ccdf78703b1c4002b8ca000210003794d080752a01a4d8080213b88e5008830440a8e5e39881ff02fbf9320737e1ecfe13e1f95430a9d4980d5f0804a57ceb7fff96f26031a736440a6052d225819a7,0x73515a739fb965d89dd51a2f266a5634813c1cf4bdbec81cd708862142325e22159f52a456c808c98ef24abd955e1c68384604f092172626e2417634dac5526d770643d8c3cf03058e0d844e04089165941d9c2326d53ba76c224800cc3cc0513c1e6a0021358b1dbe75500d91cc0d6cecd20e54057b5b3cf070c5ef8e88a3c9e88b1538ac69305c79374718843417f71511a8caa01108533003d81ae8df52a49d3563cbe44d9992e4628933230130e8990a4c31140d82c0d60127f711587ec2268e011140171128202394ac0161b0a2e88be84168173b1469e6b41d5e1d31d1a006cc5e972da1fbcfc147f974f7e83fbf96e4b4db8615e5560e6041de2c59851a88f82afed6d8d672f21a844415901e6380c284ec78d6eb5d1600ba5450069227a981148074ee21ae82d22da852ba01c2e94f1aa50701c0c0a40228180c1922350d8104b201443aca93fd450391c900a5cdd5091818c0406225b0d20025b57cfc744a517e57067c881d0354c135c4040208a0085070f56493d1cc5026c2ffa0e236e828a1c4d4f6bff981305c482895d886aea458e000085d0a11081402ba20124900100428b638f4eefbb82aeacd6a7279a7760094dc298ad89ab6600772a3db3ed56080fd47e45fa9809237b15232cbfd02cf42ee70ae1c01c6b31c3fff4c66259b31ef257daeff161bc2163c04780b1639100dd119455c3b2b39f6e76ae4b30dafe217301281d0ed300788b20008823161020e351c0c1e02195efd06678420faa423710221cf8dbe200f2c29418b829851d6694845a5ada17937cf987ce194bc012a6dd456e0da9a203ede299320f1d386d67d28877bec2540290049c8432eafc63621da8c140c023c310ac03d54768c2e97481d98238f8333e428e38b28e5cb4428a5a173e185db55ffb8d8a9b3703427977ed85f30f22321d1b73d7c3d7e36c11151c1f7d8f8cdead92e4b4090624849c4ea510650e53530c84d393f54ac5424a9121b49e0526ccc75f09e5deeed2a4148fbac6f915631eb51a2f46ca446880e821831186048548e66ac090cf8e8163a00bc2046edbe3140c0f06d07848dbc58095e1416f914317104cd62a4abfb6eb07a0d52204020a6221021321ed8f941398084214b0023a0000808a83db3324353bd5e1ab150b84eb9bb227076da36482b6cf228a829990320107c164ba0310e6a2400457939b03afc031e1a042402810133010020e03f99fc265acc12516e17982964c85140005648a02d724160166177c8722d20362016659bfe41af601addc15aa10420800a45969a1c5541739618764e31b765868250a92fca09d01f600ba1300446916262600318900004603617064696e0440a0405600209408832b00adaae55ed10b7305086244415012a20840101a38a888234001ba4de453048149816060018e306508604ac6825f72d,0x8026018c200210052008e1d0c1a1310350cb87090300010300c411c28508807c0400020500181236010c140448204c0404800c0f098000415080000010420302007008321831746a08f23901a08102900a422984d808c04001041008200003200240046ac80a240a00008b120843000202004022414084c005050a130024000403c40ac401804923064a38000380280840020300021256a0c01d02a4400000002ac09430180062004104404088b0c0056684038a28b2530000c0412a468381104800da2587004201429801906e9246141374d2bc1780c04bb50149e007a30200404020800008181030021c850109031040200b0104194088c80102202000800340730250001124008200807298c020019443006c03070004a221194123a8300190002e882480018240004058400503640c00800020800008834008c400918441101044580410094001000080a06004a35012800241416a63810205096b900ac101828480012011c13da2002138c2885848241560200400004808318220402042010006445210280940621e2800a640402650010324000003000504f1010c010a85202ee0920d01e301180413d425389105800080630022105100014080291400000000000820b01b00545cccc04080043c062110bd316550e02c0040a1000594810000401058018140e0002cc9025a2bb5490666da00028082048805c950010104e01000001ca910818240a0310736777808003a1000032bc109642100c100001002584000f02680202002b0849610300c0706110204080202488649284000062a426e959302080220e14c0121844c5e0a0c55a820827800111a07d2c180220c114029894c2121a1302d02ce052a81898160102cb602175c70a8482244154494101039511a52040810208a0042230240854b58489007200b0c8c0424014283c884890882883b202f0b32842653b62c2f1c31863e118ec0a902c047162282808b0bb9c910c8a4320fa51331800c41361092b606b10400100868040020454e90517945113d6280e71e86ab114100426105100b84554059300000c67f5f0b12583b5000871420abf80028868ceb329dd9d408914e80b6a4dd199151986c0088810702a80243735e149b1c1fde105617420cc134884221ed4e87460187f08d000935413450030451095626004aec8169155fcae195db0faa868741c402fd41e1ffe38027964ceedf1f1c40644301a003f9ae912027d68b373a8dfb09f754520d981de19c80270cd25fc9dfeb186009975487c18072a1de5b5f7f84b96167e2aaae8848c4c991c64898003daf56d037e423e09f340808fc08239994135ce76adff88680e071a90805a275f3fa84f556bf77cf4a352111ea134203c00050c2888060901e01e06a34f5623c7b2a245b21a831440807c0d9f5e70cd9af79fad2060b0852],
[0xe3a814838111011898dd1009d30a8b8150688d90302a0f7750c413c2851dde4c15860220269808460b5e001140505006040808111385322fb36116c014036020700004e4021316270ec0304980264ba2085277a1a3c83a41a0205800ce2845711840103a0440048a4242891248058d460e01046b051900c24001401c040c80034c948820002c5926137c393402903411111bb92e20154240c002810428b33000aaae96b8838c720643e60850c800104121040702c814164210c01e1c56838d000c80d321a112020e735ed68c15d0fb5497a104690bb90ab51400602008ea0085b0404090900831a951405a284130a210d4020a108c1b5129491940042203904161f2b2523ed164246435025205c081049283826486f1d6669500280208300083954040848060001a08000072e1010301a808d00826000188c04008810008cad114446102211149508014b5f0e090215194c2d50111014a6000564d0802994f0181e6429804121081c8140301f89294705c67362100509320d24061b02a0059c6890d00200206020900688f0b65cc1055bf4823b224c400535d0601780672544485024491122ac449be9d974532a7f11eb84415c0448066144a5b3359fff8eb1f67a58f01c96bf803efc828fce0c0803206af79841c3ae0006801a400b50301d1f5059a210e800c0c38a00a58a0080c629c4c008c83443e251fc48b01cf7123a021a903420008b800018401241930166062006030163c1603090104211000040110025402008009802c2800730006000824040011320f0033aee151fdadd67c03fce26eadd945dce228cb4c610318d9ebce7d77b0790fa9e0b12603b08148c30e44f896e210c001ff3bce62efff68fd5d74ac98abfff70a149eaf7b926ef6ef1da70138c252f112ea84e9dfff20a9b440bc4340cadccf006a9eac000902438249bbbfc193d4419b0dbb7ee4fb33ddc6f87a284e3dea5e9efaa373441c5ab1b7ff247dede9d8ba331a417369b4ea975502b23a46b80750bf5e5e7d982cc45f3c457104517fdbd344504eec55aeac40204fac5cb0b3093c767bdc6feddc9f776e010378280854540f5e384af82383af17af4b4a420885cfbd8db0bc257440ee50ec02ac004013434fb03c3d4e1046bb7ab3e2642c122273e571f81025b1bc681af8b42c780014a06c1776244b09d079051eeaa1973adfa0c79a4fc483fd43d1efe3e0579ccc2a4f2aca826c8bd989bffcb7c5e3a5ccffb7ba9fdf7acb77d20bf6d4c19e80340467dfc9fb8a9260083fff9dd9a27ea39fdbdd7f74b9f3067368bc596947798fc012a87b7d8a165005f42fc0bdb81e87feb947999d9ff8e529dfb89fe9a93331101ba8eff3f89ffdfeff538e4e310ed308010f43cfaf51c23beb9ec5f13afffff2b77b75eaffe2432da2fef7e3496b7b16f18a903f5970022e5018f7,0xc6333a804fa8d0c894c10226d066ce34986c94008082093301c417bb053ec646059d12804ed0c86f8ebc0eab3d4ec22bb94e89d5811ea8bfa6827d3cd2857947550443e8c3971c6faef9a16784fdb2edbc93319b1c9d39e5c99058000612a370249e0aaa0134af3f7e77d913c099992b68b76b2701834ff891a087348100a2415c8a9c100de22b3f6b59593c462c3bf64427297802124ad3d44090de8cca02243fba0d6f47c5eb10f90481c3ab653ca828282933ce31d31fd4f0238846dba786a80ed251e0075b28021b80a205bd12b091293e284e97bb05586ed41e78be31f0e046806c032cc0438881c0724d17a87e3792efb5cefa71795c1d3800fc0489c31958ea07bbdd7c7c50500c1544dd801803c2c2a40ea24086c1122a0e143000d2832950908064ea1bea029275d8038b25e2e9ef1b24840048c0a50b8814cd80eb300dc9c4d713094a08886ee0a500e50cf012a11f4019ea726205b5920015df287d558ac15613b6b18a0f0014fc83ecd9c8021428f17eb718ebc879922e86d6b6b227282cf3180681996b9ebf55ac60d5cec45c932ca40109590f14e814acb3200f01269d16080bc7ed2a05a11bef25ffc643cafd697daafed1a02d1c4a28c3a9c1a0b65088fc77efb0f70bd7cf71c0d5fdf6a16bff74ea638601e6f20304c190d2a0b137e9e5702c8936110192c909f0133e399403961a40463faabbf0c12044b7a71650068a3880598502af811c060a6030c2201e871c059f037d66fd0663840052b421b19280cf8426203e202e0123a29f17f6cd484da2425089c26c41021e654a6fc7b908080afbddef2f7d6a724a198efde626626f03574263d9ffe7329cb803c084a30009a1f4081ec407bda26b88337379b60ae4279171ca43559f5c7649e2be49b63029716c76dc0851774967b38667f703955f905ebf19b0cea8f6f59cc6e68680d45645979a9d22d5f515b859e29ff8066fa5ac0c4cfcf50318c1ce502bcb041ee2a70a18d367cd31acdd23de72dfb66c2a52a08104e5f17aeeb7e37732ae8f42885c371eff9b1510f7fdc543ab881dfe9a3ac543562e1b3f4bb9eff817c6bc9923f811e733c93742dd21c44d2fc359cd845d499032aa3132093716f77bfffff766c590ff3cce18da534346dce752bbdc03c40355ef1db6cf276ca4d37a8debe653997f6e434a1ac769453efeaff5bfcfe7e7a851ff1eff57c9ffefc0a7956feb4f0a0d01fd2347c6f7f9eea37a37f5ebb73bcddb89f3545209df0de3d470c474dc7fffdfd293e8b9d755ffd2f4f7b7bc5b7d7f7fff6116eab9ee2afa440f03e0dab9823e9e97e795e5b3cb99324870fc4e139b94335eeffefff886903471ae0685e265f7fec4f75fbff3defa3184758e2fa283f000c0c40c85e1901ac4e06ab8b5c2b66a2a03e7e7a0304400014459f4ef8dd9af39fa0ad4a43952,0xa5e0d7fafbb10053485f3fb82ccce8201a71afdaebcc65987089082c625185c00100081a004129e0ec058210522400028c600eecc02125001a054c76820344d15f10d2e1a6161488033c80020a3c8168e48c6864152c3260d260208ec10832006003450ccea76948432770c41008020c416425d440cb73e55548bf80aa103cca37593ccadc42441069104ae9b02080a62ca5347ce621cb0801c0ba620e86222d2e141985b078906a684c04563b1e124ff8453cafc974582c04058012100501043705d04e302412f7385571173c32d4a0c561694142840ee84218ddd0146060150062c584401092064021014020801002aa40584340e4e708b4163b78017125a222110709e428090818198a4b900ae0106d04008e30616032375017163a8348028412f8c24a0018040000022810400640600c51a0181040803a40add10b7df100251255b04100c2001848a90436118f2415d040b4058a823c359f8d16908a18cb058f50831ec072475e200760015482c1645a32950242460598a3f0208808f2a6b093e4eda5278f6e2931002b83a7880559c0c04515cd649583304a3137c5d6e13236e6180c7f39223c36deec605c6a1cff1b27426009e105703aba135f00c572c4b494149124f747e64743277608287f279581fe30f1990fcec42093c252a0920200361da5e4001024040b66d3a52712805466a5464059083c6a00416a248c5f248aea015242f82506a718329a52217b839c108c4010c60c20a615abcc5c50070b8e84140600e04ed9802cd8ab159f38b1367c271230d1401182602470e00440614091222b28330d232a0d9409d069d25a0904b80a5369bb41a446a457043207b32694dfd212a4a07c14c44f8924288415090f001e28069a1110646d6531a02d1d343b7dd82cd94130521324a0414f269f89a0762b3fc4963035e3c58b18fa4694418828d6e5ee205a04c020dc5ea8e455dcc7101a83d0b428737feb5c28824038112523de5eef7a40d9b81064e281a78842dcdf8fed0678248d7cc3ba1c5f000d942402573074ee1136b8943036d8e146505eec7050a97448abe27074d7190f282e5f4e4e9e3cebced8cc83c045b50f4bc7de61b3b0595006b9d486154c733b3653b83fc90302bc1db10018a64b82e0d79fd675d845eac835f1a4a753d0583432fd2758ad9e74041b431a533161ae1314e10e530572904ae223d000824100062702891d49015f4d18008987a40051896958a303448c31224a53e83ad7e288934335778c391800405786f9bc7e8ab021e1b987a46a4a2000a4494f98dc7d326a53b866219fd50fde371689af8100e3f5a87b7bf02b5f4022baca70af30044797f8fcdd9db9e1e800c277b08ac402c61940e25f8bfd25d7c0fbf8326f77a7fdfcbbb1e944548b9c185d5d53c924fcfbfffd56da4e206e54fc0c68f24002e2188,0x3d85630c30426fed0950e1d434a13106801a0609010000247000066100000030b4024224510c12100003131c80201c020219340a5ea1c048c84002033ce28220aaff4a9218806a04480e4c4e0c041550000c882ce407b08042024a00222d6c522a5f6a40eb93090840052600985634000ac00d000170e800a407400305251007cfe008e40000100c78a612c21932d5edbbd0caa12d75842b00dfd27840151082480f1a033812008040624b34009041c9068a4c68320802c00201447620582e9005f60c250255000000e001956a22840068dce8d13947f150694b39e0571137540000a286432c8c10a98f25c566ef5dbf8010e0200114bc85c65201d27c18421d908148a84194496a1764a2a0e8013f1b6c00000c05dd80687c6127af2f0812531ca0420860946fb8a680520d28569a4060e13801a30405c083000074082a15a0b6188c1db302443a4910412004a120a10080c0001c204041a00800496b0450f54c8b3d41438901542dfd200281629000002201400000421d0413c260b446204d8072d2e22884a6005d600181815000000012d2300938d610043810020102020a006c0820a4ad003008281010e4700b44110c00021380602c8878100c0a07b56882ce462000a48080810ad58800815020080402c000a0e01e00a520b20218c54c178c2802058b1fa37cd45b2d4b82578ba7416ff2589220f58039083dc044162b484401660a54102b80814414e413201d9a080202c27a00480408180040c3829540420c72016335cb00222280b698185869e0301400604084110605850800000042a800004783211d04a810a008040c143002249cad9010640098000010042422000c3d1346ef36000805910b000201808348040500001dc86086003000002089121c0518280e000e564222459e08a208501d0480104820040060a4472144111b1400d868622b20aa7800a004020a2847841120063181400194800b02a82921002a161000210e1101a740140401103610802630401104000868000011004c001048cc0c00fc00a398210020424908003040004f40004180402201504050a0000000c0014800020010008456c0847080900902a80c242002204f40508c0400800000800000000d204700401005010004001190838c0198bacc2a0083f00290e15188c1290808000a08985b94e40c00f10100506240e00000371018c001a018042418094332059135134619f46621bc12417848400b00001440204244a0000046720a49a080302e2032000280040801047825e44500e1200280f0010a43101200841280f0b40e0225000021c125220990242608004804422904004001100400040002428a064d205010080000020100841321c4b1046079408f00403c198804802024040101a6c2000231002618480831400006808208100202000000d86353c425],
[0x7d2a450c320a350d8d58e9d6b5a7bdb3c012030981020e66508001e3c617803e118f4025fc941a5600351a36d8685c66140884175e813cfe7be228d28a63672262f344d4d80f706d063455098cf74936181fdb198986b84183064a00220c424202c870d2eccf30b27a72b30358c6a8080a65640940e2e44235054f078425b007cf7884f405875a2339aa63b61fbe18b8bbddf9b56f630280b043cba0cc3620a6449bbe2467d3019402e2492640a4d50166aa757bd839c5cb12317df742820f54497ace34a202400611aec3377e3edffcee74d6d137f848f0318d29e00f4b2480b00420e242001852b2024da532d9f781d502010087e4df95975f09f610394bde61aba82b60852026533322f2ad5cbe03fc0282484d9f4008386329a3327832031fc8d098e0d085b94e82c00a21543065aaa08200858205804340097108eb57f30754641b25100d40431727f5e4a1f5f1e090501259002233807e494b6b2944d5008eb7080d9a234ce7f32003f9e00c785c6b1741007ed30d2e5bb3c29a4070cf187bd4e6789ea601550a9d3fe5705015255a819109bcd64b0539149a077ee54e814e6e6d90c741b24f111854ccc218cf9d0c10962690021d4543354f9ff79f7cf4db4a21c9ce8993a0d5fc69485090f57d025b00bdd0883d80c5a4280318948d11049114cce66b8ffdc24a3c3b46562b857357eac9251e95c7c5a238291503214740113000968c838804018c31071273ba088012cab4124edc08780501c1a21050004c42b070ad00400402c2869018782d0326635a2f08b60350858e204600a64ab26ec594a28b12206998e6b4144cdf2e283139890778e0581143c3edb0096f505f2557d5ffafea3bcc40dff53ac22902789664b7ea1b5250384c22921410ba00383ad75c42a81d26742200c87ebf43df93e33c816083524da57fef6fee7ff595c9d082049c289745033626502eb32f0d3597bb31aaf9ab808255e43641a12bea2ddb42edee9513b74332c41a810af44504ba44155692eea84c34ad5c0393113bfcf9fc1fc2fe2e27abe1c95bca6d37446b47ff73dd3856615b83337432303e7e86b6fd8361f127a05ad8e1c66082400507f95c2029c54d81589f0c40cccb32d9adaac3f2e9a4a0ce5c9a199441c704cd9ef547a1f9f4ea43319044df1d0040c353a99b6cd3477edeb75bed8f69541fcae1efbfffb2d6bf4fc443fc4bd7fbc3e066b7fefed8370ded0974ffa03befef79e227d6dbb7aadfdfe9b3f79041bff9e19fa0149552ff7bdec4926001be005a07361f9071c384c3f4286165e0a29e8461e7b1b28e5ab4fb202f56c037fdfde4a7b41e8ffab966f859cefdf763fffc9fc36af9aa497ffab57b5a9b7db7bfe05c0de4f555ea4eedcc5fef55c0b3eefe75cf3effffde35d3745ffdee4371aacebbe346b9ebe6ad07dbaf38fbda3283dffd,0x2f12bf6afe94aed14c91aa201601f0741241b6dac34c01ba6889561c20c9848a0100004011000880ac74b2d652204452e57302b88a24600180014052482804d9d1c03b80af83926c08990078c20964484020d828c5931a6cf0458002411ad62265f0a02833a4f168037d40e8951b020ce82097144485bfcd45789f80ba411cb69019988ac416c6a6a5b3c6c8182d1eec822080381048a9b2080901e20d842201220f5ab43950902a4048345ab01e1a9d908082044051000c040000063da75c04a068320404502282259140005f06216136a2c1813c6b10558c2d4315115315440068ed407259d001e8f285014071eae6a94e4a4301a98290c000021fc260048d33248809ac7a9c014c63076c04101199ac2004026010003c1140e1f4c4014933020810860246b80a20052258803a8004ae15d1a0207004800e00288100c8841a319c95c9200014a0a83c005a22008a1014d140905208a00602201180224b129fcd24c416a45025800092057b89610544a28b5204020244155800ca094868e41626128a8a2445477bb910e0a980c28c022500d067c24001a5c0a103010201a2092050821b600320020f06d2902151200807520d41100b8299020a2e280000041985000100090c71310024c5a372142834e6b214b5c1e1092100102b31c207e9023a80b21c30552210ab4118b86be004a9f44691486d721e0003b203819927d0bba45ae841b60a2a801693415d48210780021411046490e4206021d19dcc6c39530e8ec3141c3104b8d9a228db8294183cff051c7434445821256214a264800e22c1e66859019280f244b98b1880948421a0a01640612081c289b4388d4e42eed02421105c735bba0340c919a05b88201c0300040b6000694907d4a144407381303077e69254c489a45660332142400bab4a7460ee0811c876ee5982658f28c67dccdd068a24452350423422019c148e0c9282a0805a3a4a1548058f88228090f822acb00d543ffe1a14eaf04090508ce71100e84848200298a0486b15c0ad54131141d3cc6b1429046a8020000400c89002c4c198618ba4542402d101fdf6991a44250a9c60200a0800242210e140100f50e116b411282a8ce30428405988a109bc928c08e4424c4cc840a148f414a02dc64d2c921618000c1061008eaa5e0824aea8f3c0c0820164f58fe8ea46fbe9feff19d1e0fa09fa7f1dc22fce9cbebcf9a1edc4c2fd9172a79180801b103e8e6a1246dc5ab7f6d8ddb0c85d43d799013dfec878c26cb5f49da84767746160120335902fe146704430f2afdbc65770d00565c87c09127e184c04bff6f6de463f3df37e938f84e8afc720258e500dfb8e6ac2134749641e425f379a0f75aff4c2c69ee44c911b052304010fafdc890008a0000e06a953dc237cf283e63b3ed000c149554cd0ca3e1d46f9e742643762352,0xe520b10fa01701074a3ff5d95bb8d07b7642eb9b61eb31b719f769041cd2ff934ae9ad5e02f33f63fe7db4d572ed2db754284a9b3b55237e7a5cf431eb5962906050b051fd22f0b115403299db0c00b1597b9d4900e08e58936fa5f7fbc8719ec120a52fd80e80437fc88cf366e47b9a151d94c2fe4b80414e2c380bf0527e34874c64535230d9a2913ae11125c520188821a46b118863c45b632661f3808d5da51b8cf004f4e67b017f7c4a148ac21667d5c21d9344a8a2298ee2b4eea7893b7809bb9e3baab4d8ec8abd74e652f6b50a65c1f7d2c04e54b71d2bc08f8bc80baff9311928d21b6770325ca58119b780d54b1a5a0a8ceda2b2b5c62801c0bda04d4fb7721761363d4a3863fa8ee6e0e19aafbf5b98b07f96318beb65b22ff96cc71e407ffbeb91df197fedf8e6ac45dbb91e20e55d78fbb77f5ef442e3003dc74ab65e3829ffb7c53570af6abdafe3a0bae24fe0b387178d9e8797e7fdc34ec6830546a685325dc7a5b0fc893a98075269967d9e1ed19bbb9664009ddb7d798505c405d107212389400cedc94789873ff8f151d882c328a6a3c4ea7ced01a09be4949172d9158071ac921190dc8af21e134002c08096050422c45a58ea09d78b41ead3deb6487063ee815d50e01e2dbb0fab05041c5a8870691ebd44f6c504ae78d6feba2aa0a3d5c149ae210982f3cd499f86e3e94ad88ee404d6402f3881f520f84029e41df144b61488623a73ddf1dfce9ef73d32e29e79fd82a513f9bc7a8f051bce3e6c67343a4ddfb3c5d6b61c3c0c88092a94b26e03500488756081024e03f797b882082afa73f88e550856562b88b13a0b221f41e41a9fb6d564408c2961a181e62561a130180e810f38a241407002c9b6089a339179486810c6123ac1d13a5188f029f14035d53a087d8901e4d2719bc292419b1e8e1db64f8b6140accf000209cc16e7949a6820145968b65d7947c827e6a5a182c5692823b600cf0a2acb00d56c8401a4027a42398b41102a055b5c7d2f40a08286a5e27ea2b5f9b3d9113f02955a604efc980408410249002cc4593a1939010457011401170014289600a2d40002499c3310e146a9100044282b11c986984a8072305aa88890056008114002614580ef273ffae6657b22cdd789747dfb30c0d348c842e8350c80d02ed450e704a0b736005abed0f9147fdaef973acfe5a6dd41e61efc43f1ebdbc506945d2efedfc940e64b41ca73e8b7d77bb5e4afb728addbc88dfc52879705c185586444415fcddb9899e88056fb9dd820a6a71b7b7d7f75faf1646a6a6c22e0448902809082001fbb5650a7e623ecbb740848f908329b94335bed9cdfbf86b2a730213881a16577dcc4751aff578c9bf521a144544004d00040c2848181801081e16a14356eb45b2a054725b80004082440d914e198f22f597083240b1075,0x18185c811eb82400a5040a2ba64e0d80008d14d09a180e4000000063622c4624051442813e44002981820fa20506404028c68440c4968c8001230ae6102210450781050c011c02028a85c400247aca0786044232b91a432508201208c83480001cc9449024e182bd0032710c19018560c222222d01b563ba10218524000d804200b49a000c6f224024c51eae1a0a04a322c4511c0c701850a00041420c7b7282d9c4315463030984e2808135eb053565082e22e2469b1609d2311b421100004627f214214510132751354283102d09409581040c603802ab84a0c43c00442481100606e2460900394740111032e040112aa404958d712058454a6b96b23d525d28101851a514100a9103080431181e0240114004806996e08e50104000d000413841bc8404100420068000020051320006a8a713a002040080a00b391076421011012001000348100287009540400053000091180058c0704178681802a0801930bb310818a822285a4100364103c024166d8201602a6434a182ab502080872a3b3df80aa90e8c08b76102b6b81620c09f0ede262d7cd6490438100312704464034b401d02aac200c04908672028cc20c88190340404fe194a9ba43275f268d6bf35990149b28f0c5f28a1ab0fa01040c0d47a9f42a5754d6c884260a911115145202146f016440a04a24018b27401909460510c0205061002c32839d6e50080d308041200820193498a01090920020020302208c0c7196006021d52ac0447006012a001c0808a80a020004c02200943831821f2712b059000082242090e00e020140850495881300880004080901889042004c0a005218298014429288049614132c05c191a8a4a07e0405efa806068020094b401e200040002000602d10300802a40a255a0446c2301764d800014e20a611a24210a1e487001204810750c24610210904d006810a129960200069318000050300248180a420314c418928860c1811050288000141009c08126525de4c5b2e00980d012490848520d014d62004025eac245620450a94463ce51882cf6144203a28d840096658880046c0869818630704133c8136a184808083000da80b89454c4160925150001245040545e3199e5a8809410f12820fb00010824342800007c13800644283c3611bc16080006124551a8088a4e01c93421117e160bc00500080430085820ae00e1010822042022410080000100e0bf0094b8180016502c8d98085448d11204364803ad7620a01422073b0a228000212f6e134e29ae000f9b4858828480800a05069a14059104051b06e4192540ff8100281a48184c13448bf7f706b5c5606bcca0100520007945888e41c37a588088013b88e400082244025e4a1181bf7b0fff87267b7b1e6fe13b1e946982b94824d5f8209e07fefbffd83f240318610400c6042412acef82],
[0x1cc7e3f5325c7ee767270c8bae19254e279162ffde5df098ae3bee677ae82185ea60fdda112725a07b01ee69a2a161d942b1726e6ce04500889d960225beb0988a9fba032cfcafda51be4ed67f8116444324006ce42b469a576db7fff9e53e8efb7ecb05b39b695081bd31ecff3b76d0b3c8dbb4fa347c85bf5f3fc07bff5db821236b8bf79984ddecd49ec3bb61cfedeee045809feeb5afabfc7cd91385dddbc0c47903783705e9041937389c3ac2dbd05b88e6235b79202f0f8041997c72e957f734aa18fde7d98c7028418821000371ca3b1abc47350f4afa522dd110ff5f4fbd9dc76ff78e2c4fff2140f6e65caf087df16a7511e06e24e2e7fb7ffc763696145d885766cbcb9dcef928f2235ffb6bfc7d93f04bbf7bcfdcc6ddccc7df7d78b7adef7f3f7fe4f7fd3fa58efbfcbe57f7b8e5dafffe773c1afc36ebb32004e9ba9a7d9eeefabf7e63408f1e6e0aa34b3d0ae2eefe35ae3da8222c966630334eabbd67facd4a3a104ffce8036f5b0e23b8c9d60ea548ff0c3ff76fd53f016bc4f0d3977cf1dd763f9672c00a3fcf6a1637d26eff7bfebda2f9fe87e80d0b9171fcbb22efb0b1826160690b2010c5a144f8a076b0027739fb3cc0a6202620039a1405be3e80c7044f2ec518108f7f0cf03026d6a38111de9db259f74bf97a720fda6dead15fd67306bdf58bd6b6a1d4d6c4b915269be3fa2239747c06aedc9b6a5ce8cffb6142ef677bfcd0cfe4eb9e25d73fcda50ae0b0a4f4ffda72fa1effeffd0bbc4fcf507b13d3ff80fb49eee458e3fe4e60f0fac8100e2a42172881e4241d98104659233d0400101088a90808100200048690201e9899d86550454cc11226591d4f3ffc000411915e08000088020034b00002018ce047001e00522381930c4529358c440e53032245d60002fa212d1e06208820856241a066b0750ca6680408f86b62123061010606084508c9c000e4321589440954811ec68c2e8804838310103a8148e5a20d848305522acc45913009808110092882c2130108c4088c050e00e024a7d6a1032103410a6fb410014f04404081852680120348891991d46095572aa9e2f810840f0c38006850f09c54e7731027334f21c8828d108f1399a12a83fc18104f00d821e72924342e10c0d2cb01044e0c2801520807a0e1834bc9071d015d03c08948a4c63d96bac1055008c520021864b018e002bc0a101c1fa84200c5b1d5f77f129420398403582c0dca1b2448452020173c082df2482b3e600f8822be000025646c177780ab223f59005e0004028081060ea894968384369880f43f6d57848041e9ad780a4030464de1480142886462400412460043600450cecce5645710880320824c002c6161ce5a0a93b252382050ae39c810603a2e010000054a8c0205003c981a5d010814be9684e816f56dc0868e754352cf0a,0x3f8c750fb1532f2d39d4f1d926a9328200bb0e99232806457000100066005e50b4025225b34c12318140159488241c080291300a5e354241416002e23c60a720bafb0cb61b046a044a064d08200a4d130a0ceeac6142f20101224a08ec2d6d700a016050eec3948900002200505615000c4105480579a0026426441f05218005cbf20ae40024100016a612c21930d60937d2d88f2c7594e800dfc36460353082cb650ac83802008642e64a7040904040078244c832ae06c012415f7c00000e1225f00d050250100733e457957bc2ad406cd5c0d1702842fa210929c0074306851000221240080d21610e258522e9411180200010c91f7c85cb4a41d6201b5215a88110a84d90510a872582a0b9003f036401000c877c96e83e6107a72aa832c20cc02c0c249005a00480400a2054124004087009a3000588830000f5083adf1096102d19200344104114811044e104f200c0c5011c60484181584841698001d480497508018801447df0002081729020144123610000403cd013827020442948081cd6620b82a808446001a020520000991ad2210158d650583200230352544e006a48f0a0afc030c0891c56e63dc00019881002568464000afb121475d77c96276fd921412208004f1af5a4608010220a8d5a9400ab615c08a500409719054d648c2a43361a0d8b7c404a35798a57890901166a484226b580c00a05c66436ab4d4913260854342b808645146c3320159a08420a827e14284008000000c1840140020c5200713d800c2802c19690185848682010302b0014110e87050906000002f000004faba13d0caa00e12094149524245498a99551e4a19a002350144702403cbd5b5eeb344a0bc1c101fa0261c04248848101e019c860860230c6c16e8d921d019748ae04e656417d7f8e0ab60858180880504da0441060a46da105890b3502c868e73b08aafa08e00443a8ea5784196c0633c0580390830b1a383121602b961050210e2315a640590427567712b4a674e9115400406248100c014da05048c84042f953a3d8e944608e4908007a144607e209458252248bfc4853e4002a02d0234874c8134a10cc57cab0246b9009933c8c362b42b45f4174b84444d020020400000019517f2060d00513203c2801b0a514019ebaefba1087f03098815158b1281200806e0190ec95f55810b10124501240300001150e00c103b814042038596a90049135d3c608dcb829081611dc89d00a1400941224624c23804a20e30803001081218000002200040829ae002c824820c580828080019a431142108c2983f0354e02247b4025400022180e243a8856cf06b16d0409cca110050004196b5b8a10593a189008201b08a04004030404318060514d4f0fef2d19bb6b1ee5e53a1f95e6c21941b5d5c6181c0affffe347e9a20a100242002000d02153cca5,0x6b238804da090109088022011420231483c15400810082200801318e30bc64a051d12008e50c01980a70182dd1e822ebd4e8105801e98899c82293db6000d4715220128c3101c6aa8b1916188dda209b4c3219a1a180124aa9010000612a623048110c20024b62f7800c60f0191312dc0636120018307f821a0823081003042148a1c1409e26a6702497c08448c0a028c0e02b903160a50144000868c4e42041f3a8d6c84d81810f8008083ab653c20082020110420d31dc070238863820106aa08825144025a20025900aa059c42b4f33112084fd10201100cc4122024002400024620940970c314008a1a480016d06b8405954af2880c58141840a0060983493a000de819302024042457005c8104bd0200e40ba6008880323a8419100280228852104000801940028000110102242808571a2280000880e103881cc580cb1241498245010160c0881020a410e40c6410a11f4900ea52400201120018c108305080100000a0000a0623157ca2b8ddca029420e10e2609ed9958b2b0848655b244288cd19c020122631e3d192470c0aa402d17240001125c030590108cb1208a05229c12080f8e9b5c8e210b2d1385240b4d8b6a7db8c601a08479ca04c18809e0b6200031060b90170ac70f3000c535c6a12bfd74f621820022000a0a0190d0a1081528e022008122004580f90800303200849202202059020983f9d12100940316500082841009880289100c10620020401008c90f07920265158d04e1113002e001f09080808424000c00200123a61b07b18f040d03eef1f8f8a8d97e5ff95666ed9d3d5cca29c59f873666f162ca5d6fe0704ac900436423c0bebf921c94c59220820405b4f42e20a007ffbe773db76b42fe1d62561e3cfb95edacfc772e22fa6403637a73e9bc5c8861f649a587a26178ad058332bc941982fc9ae8c0c2fb270590948105c64e91f9f1a015702ba29b89ca72a2f46938c831c2305e5b546aefadc750b6085bbae378f925d523907adea68682afb795352ea0dc5e7b077732b1bec2a8583f1eef8635b4f6d1c1abbb701dfeba7e2899702f9baa5a9feff95fceb49935fc15c3122137430625efbe4111100460c0c8b09ca93512bb31ca465ac67f6762cf90fea4ca189cdb43d5eea60010a263011355a725bdc947122eb51280a3747b197707c07a18e16f0f9eeba185bbcfaacf82e1c522ff5dc5ffe382b7bc4cea49022f1000004195b7f9ae01643fd4cb7f798ddb0df1543d79df18f5ac870f8f545f49dec3f4737f97041a00a946c8d46704437e29659fe5a50f594c5c074bf17ddc04c00e3eca5de421d3c133a930fc0c839832025ce742fff8e68c3074f88205a22ff37ba0f552bf686e49e20009b387b2337010d2e44891e01a0a40e06a39b5423dee2810e3b7a530481491044de5ad649dbfbefe2698f42052,0x905ccc72deada41a476b1e227d55a4f97f44f926f565f7f88e7fe8bd9dc2398b4a79ed5b302be5ac7be8ee61779babf7fd6e4b20a14a0708553db7dc83580add0700bd8fe4488394b147beb05706e88efde546667b70357e3dd9edf713f690dddf28c13d346502d4f9b858f136a246ff5d0a90dabe3e533f5ad8b1ebfafa6df97c1d759bfe5de180a015e209e4c534a340201c26d0886db47f3ded03f3f9bffd341ee090fc6d7fffbf99b5bb775b2a72995f9335ad4dac36eb8fb8e19c25d469948b61da7dbaacfefd257e68986069ef0682c122a12804a427948613a6e6ea2a5fff5953bad273ce13709f9bb9e0424163c91ecf138152b335b6940d93e9eda4666e0f5492ee86a33a8bd54f03b6d0e6d2fd3d737cc8a9770d8ef012d067ed2ec25ec1731b3b947f17ffadfad6f8759a3bb607f6d87bfa373cfbf62ff70c6a9e49a332e049ecf295b6ef903f5a1efa5c3f6f3eeca387958c5cf24e3694f2ea5ab33040bea844da8b4001dfdd875c23a3b5df6ad7efa16ec611a48c4d49f9ae146fb8ef39a467d77e959560513389afaa212baf78da2329eea6ccfb54fad1ecf5fefbdd4249727e6d3895e37c3900301428737d5d8c7bc9cf3c1f43ca9fdbb91db6952a9f77937918b149a232f7febf0a4369dea940ce86ec73733b6df5f23a67bc7347b8caace5d2cf0ba4d26605a844489e8189ac69c70a78c377fe391ec910b2b2ec8bf139dad5a674fb6512d8fde445e73df73f01eb9f77f79aad9f3c7b6a9fadf78d3e0c6830fbdddd7d4d67e787b614c9cbdf97b7d9eca151bb96b7ffb9dd0190284244d6c0010e4776975ba1a1c6713a4152cd80986a65f81e42ca99d1c6d30af4111ac85fc3f76230f0c55d967e87cf0b49fd731aeecbb5a92b2a81e03d0b81834651b2819cd881f7a3d15f173c48a3dedcaa3ffac33963e8052e662d1b3def1554e3db18385543ddaa51c681728e0586dc145e562b7a92cb5cc457b59c5024efd01359fa59f4087eda31aaed6349001202512dd077fbb80f84118c0e8a0259f1215fb9215000d6baa63c9e3aafd4b2a2b566457fb83ed1e4f01586440f2d790b46540da36bdce4104d8b163f434e027be1dfb84621a40647dbe76afcdd576cbc81aa0a23120125ea649a8dd3224a7c0122688b34ac96f201326a1bbde64c5f2c71a474a0a82401430e80000004000864d01810620e01c10000020018654002801026c810af6edff82430064028c0000a300082322432028bc28027b5001a883308a18080200d80000028519dd2323c170a98dbbcfb929210124930d101a34e1e06122af93dc00012021a4c0300ca56b703b54461cddda0102900031961c90301327a4dda00801f08a840138106195a9248040d409fef1506336a9e65f57a1e94c04ab54810d7ca388852cfb3e36abb30135a9960504101d18c25ef88],
[0xc06d3775201040d52004008d420c108691c986fd1f1ec74b86cc95008010c66804801205e29808d0011d410c20700c0900800c33090420376b2102c038c1660840344e7608c33b210e4a2807a80258e2025afba577854a83e7220008e820213338172a7a85521d8a82458a1ec1503d468085091a01551846845400d70b88918aa1970b0ca02c096a470e15108102275dcc23320cc11056e3401d111c40317020aa4544339898720447840054401041c890045a803082068010c01a2a57dbf1800e84920101150007530ec28814901b5a0cfbe83012ee3baa7d4210015fd913d1f040ce04952da8b9cdc356e90536bcbe1c36ea31d81d87904b0842056e0390093360f2720413acc4e2d1b0b0d5d1001d0d528284a364d66546240a7d45801410a1602f0ce4446b82a800525f48028b01c4490a0025050048c00000850010d371301ce85c9201455a88047650e27119f2950f810000414a4021544d4000053e644d240ed9665710d5d8082362388684745e45972120509161c6400490b64671c1494e028002465877aaf88c18ec820815995822a450c000400504016906504e44142640b0946af479946de65e30e7e85a28b43580460074209e3b80b075d97a766f2fc911c16f389b4f8a6ce490814291048659d41c3179927860849b2923efcd46819840111917ad421611d764b2002a220868181db21fc01cf80b05c662488101eca8a21338360080ef712088b2241cc001a12a504410680901003840c2049430ea5820414228cb61b222f2ac0f408009845014304b4037aff97a31abde7c43904e66bddbf4dcea28c1d8510bb5d1e3fc7f47a5768f8998813603b8d43dc3ac46b08be9de2523ff33cb72a0ff7affd535b4a8cffff510483ef27da4fee5d716b4007fef61b3de70d1afdccd3aa51490c8fedc803c2fbee8bd8c5a2edb919058e3f21911dc27e98dbe7e80f93b9282303b24420ccff7bbf367f34a325afa1efa0ffaeffb0651eef5f02ee730e7d2752892aa4efd96d62d71d47d1ebcd95ff945759944cf67e243588eec54eea6400043fc78fcbb0b3c7c3a9eecfcfca302460023ba29a0b8dc07ca98ce252f3fcfffbbbed0a7a3d6fd389cb0952670417ed0ed020c004002d07fbbeca54e10c2edf2b9fe2caf9c030f1b357d10a7b9d85d7b1f7426d6041ca84c1f27f76b8ff27f5fdfcfe1f55a1fb08e8dffdca3ff57cdefefa2d7bdfe3fdf1ff8d275e39f9803fcb685a7adcd9ffff8dfffbec9d7ff3bb085d7e727bcb7e8fffbfbaa7c737e3ffee5c8cf6bedfedfdf7f05bb678f773e3d597f7fc94df125c17fddcbff7d6ff5bff4dbb9ff8ffefbc799bf9ff9e509dfbcffcfba3677841bacef73f9bf7fb3bfdbbf2fff8a0f71e95df7efbf43e2fbff1ecff13ffefe75ff7b77fbffd4db6deffff7f7dd6bfd16fb68d67fdf75ae4c0318d0,0x7b49c7f431446ff75bb304842c15e2fea720626f5dd7f6dcff3bee04b8db218bfaebed7bf1ef2df1ff30e4d93afd39b1523172b27e717126e37df4f2cbf9e7b8fabdf645eff3ad93558c47de530a5f63517dd24117af0cda744bb7f735cd588df136ff55b7d799c1bfcd22edf7b74adc91999db8ba2238878e7e70c3ffdb6fb8a1396d3ff21c90ccd9f0dfd3bd77c15c33f9f644bce9a10f1ba37559d3b0eddf4531424ba46e94fd06fb3e2edc0a439e9053cc5593e8bce22b0fbcf4997c7aab337d249ab8edb6de9d36ea6d990099e31d5ae95ff82f3db5eb567201df58dd5abfb9dd0ffdf7aece8cff67e9e6d6e82f9d5ff06b139725ba33e6879f6fd96fbcbebce5a21b62dbdf6bf953a8e7375eff46acbf13391c6993d9eec439d507fdfc6f7e037bbb7fffe5bdffbfafaffbdc9bd1576aeddd7dfff77c1ef433e3227336ecfeb33fbaeeb68fbc747d5a5bbfcff0afad4ae1b6a6158c3edddae6944f35764e6d3f7fe6ff4c16c05cdfca034e072637d1cbdf3ed1d9d60266c64d4f7b7088cc9ad5130d63d1f62e9ce3d0ee5d9f7f43bbf0cff79bfee4fbf2eb0eee53fed570dad162ef9274383667f3dd0ada014a3a70374096963120b0e7d8a515d31af56c0b5cdff74f48e82093e530101f7f3801207e4000c010fe119a9dd748f6ea3f0a5ffcbb2523b9f7f73fffd6a43aa5e67296e81d3f98dddf7df85740200ede7f6c54fbedff71476fb77dbd52c6c0c99887c77fc7ed32e4dc78f4869c53fa38eeffed4bbe7fdf7b7f17d7ffc2ff49eecc59e8f80c18f3f27dbda7f075d6befd41b4ad912a20f4f5d5d610205e7e1d83a1f5f38216df3dc6fd44b49c06005885a26f99077374eb725e0bd2fd21f0425d14378c8e0249fd99e7cfc133ecaa2389a865cc44aee10f7305839a2080bcdabf99683425133ed0c3f5a242a1dd171c701a4b34117937d19fc808e428dd6e698281e24029c7fd915e53f5b62000512d3e342e5434e9301948f1f02c8472d28c022a08192140fbfdedd774fbbb5ea2b94cac8a8844c05d66bab82110eca8ed090232ec503fa23164c73bba39c0c0e8e14e2f0bac2a420054059704793200c962062bf269a037697962666fae4582ed76c0e86004110000292a6403c2a1ef318805933243a7ac5f18317a0458e80b10f8f6de2c992656fbacc6a891ffa5d72a86faa1315e62003045295cbe3a7d00a23c001c7f4863b305b1f520d49374be52cc06014a9e582330c8c4720474002badb461e21e637fd8f30ca0362010659fc6680160344f894e6184a08081420c890c1651f7b79bf0781fa5437d8255e92dea1b9c3c62c1b7cf03f3dc062beca31895000779574e8c46e5ba1d9a8c057b8ae9008830f40e9a2e75ec5ffc1fff2f39ff7e1f6fc5be1f95470815c211d5d504405fceb3fffeaba60a08f22650a604fd690bd4a7,0x80ea400424c9a32462a0c0299100dc96e106102c04136e02833787f5ee521c5ea60bddba92fe5027002ab62c291e3dec739f34464e85d8915be8bca293e9c90888bbc27240882d873325ab057f76c0e69a8e2f4e3220459b0dba7f713e33aadcbe9b19516c034f041ba31e02e28d6953369f28dba9464033b8b33147077cc329432e0835797c291aa84a0e77acbcea166ce55b45eeaa52cafbc25851725bd5b428fb004dbab156d1a99379c547e0f532079f06671516dbd3d7e99088824006d95f324ea9cf8edd69f046a4b90ad494d6e801702842804a002b0022ea042eeaa5fbd53e1fad27684133caa0a9a2002404049114ac46406462ff9bdde11f1267ae5060dad402c0321390bcdcb232a4ee4b07c7d5312c3a97804c8f6a48067eb2d58d7d0e31b0b105c537d2d8217a864be3bb680e459fafe3f3c5bfd97efe3f39cc9e23ae34dfcfeb5f66f10bf581f325d4e302af6efbe3dbe1cfa6a6c966a4007028ab13e9888ea2e4243df8b06296babb5fb4ab78faf0a82683f330f413d003e1ca917177cbb070091067067a331d72a252d23788b3fffefa2f9ff96eafd45d5e9b2fbcf69f24d9e1b158e44211514a5ec0add3ffc6b43df6d1f644b9ff4a95cb69f6aaf7f838904812c222d488e2dcdf010dca0a300860187f2792c41ca106b1ddb458cc0cec4580089e45962c5a014c4e0c189a02fc61a3bc5f5fe0918951a4b12403fe8c3c4fe6e10cfd8574cfbe6a5d61cd5e1c4f3d2e4f4fac322381a6acf15039c8e0dd8305241dd405340ae647563ae6bd6bfbaddfdb750bb90b7ffbdd951986846acf5dd050483418252a9a9e6757a01d0dda0861be5f84e3f3e9f71d4d64a649310de5ec3f3e17ef0555fbe3c97d97249f762982e9ab58bef38d4463c248386544d9a1cfa8c2ac56f84544e4f99822c9d2dbc66c151da08e8e28cae03793feff627c9986f6517dba3849308a386b035c8383a5e393a9ef7d844d631d45336efecf0a6104aa103bbcb31a8c55149ace61257bd7eddfb5c8f9c110b0e80befb70254e0587310365bbf7b6ff06aff331ae43a6cdbed92affeb8690f640778bbdf78375f526c3cc2f120106277b06447144004987277e8ccda3dee76ffa9fb7eebff080aa77c05861e7a5c880d52e287507a2605f3d29b1760557df9319afc3819919f757c048bc85010580a000001008c5f01a10600e018102b80610103d686090d020c014ab0280d82430054820c04218100084322423300b80c82e8a2803081389b280000445820401a8001a27320c100480820070040a009080925d092340ad484816fb0000008010124c0404c8168703b14c64498ca50243204719431aca88615e5b8a08221b08a4002041040044408242ad4c0faf2919336afe55eb7a1e944842954804d5e8181812cfbbe3613920eb16152b90008b019b800b80,0x77924906bda1350539901aa4a4412a3280a51a093222000550000202e336180e109b40a058c0086b80f304923d6e506138c680569a132eb6aac328358605716577104148cb2e2c498435854828f981219615141b00d449240b040008241cc71214804080a02fe2253a424501509ea8686426674544aa07384524ce28850830400108963009cb36151521433c071c081a9935a11323071890b0424882a448028415f02acc27500892a06688632325e4206922249344bec149c63124d530000846600811104000512120639426094db0a0004016517d41881a00aca41c092c0004a00200320000094a8242413070d0f481b7a2058427ea894010072a20822849c608a8a00388005006c4362a24941c11034901c2a0481a40801a02004118c010800709bc98e45085a14c828000205030258400d71a8682018040a00b2810d5082207150118241008000293a7c504e0c5a2e0d0441b5058a0324124201200b18518b074c6001c1220289216203401515c0800082140405ef50d3fc8f9629280dea3b253e88cd3188808040b91165462609504168c8100840011590304a9142eb120034d222d80000382458018220aca07ebd481802021948a1141e03602002202a050501410885c008410b7c4032f301076b3590219e3cf097d8400c64096109000a024925536702a07b5020a00104e0c1208321000014538a54606820030040221944017500082300148060089011402122230e00808b90c259a026046adc4e1111010e803b05081008c0c028f8020012b8a1b07a009000d2000088a04000000a400b008500041020000021486b4a00008000000500b00606278130041690128c31009551b4cffa0000804005500800028c2083631000a0d0240440212101129a9022b00011200248320100132c05aab41030039f041400391000021e7060c7890000000920990001011017606402c5549000899b2358841098080040c0403a000e38500100ba8100db11108c114c402e6258090010100108022006000010082400e21a2809811be26c0038301188a613c50054604f4c00280619102036564303e5c64d6156fabe8310010180cf47048440091d4917202655101018a0400008d0348608203793f90081218800812160d0c00828042811464428027000425000060413024a360532168d04310d60900504120407a810002111e000040000e12100800a00322c49035076c013c26018c0309c80212120080004000d130a0004049792008a0001015203225640a003180004200040124212000808b06903080c382802080b61026481800000540823009d2233a0600380004006040400412422040002041408a12640210000200000540a05001c4dec6820ee08030401404800460b00e0501010e00000005000ca0d008000c000ed282e00c064980208a5830f6f62d],
[0x9854497ffcf3ae25810cfbf967ea4833595e9fbd25acc909a74c8298a407183aa51d5200150cd2be05e85500d52a8a6cbf573da2cd2a5650d400611eda608a4f8ffb090ad8686500ea47fc600020a498bc8d8406485283678cb20200e817891006017068eaa7020cbc026a111080802b44560053052ab33c64d680ef8aa1a3ceb3eb9ddca8416104088172eedda4e20a26c842c28c70cc38749d4a62e85e0286fc11e1803fc2ea92fd04c2e323d17820bf8241597e0c8294d28160e30401d25081784d55c640082020a115b1624264a6ea56c4b03811404021858dd3278606a100422a1a40085d72720ead977bc9435163800e84d39d2484d24f51d3a03cdbd5c36b12ace51ac59a038294e7a8943e03f401004ce90c160d287715b1737836408a88831c209085a3048280585154334008002713a103040083e5027c1c261d0a9151049b40120400438b8a050321c8ac314fb40c0d21c041c22b94d369a8aadcb119758029cc958d2de400554536a08180082108d10064741193ce4020c0af18e211fe4a8ac0f0fec4f10092109038807092dd00515cd7020034007211a0a82a9e690c61a08dba75029a60b8dd30f910833b6a0b1a79acc312002bc7a00f1402101a6560003036605e41d782f77092830b4d822f40ee6efc1aa40241943d3b0c20282212022a218bc74240a64d075383291b0662dc450190c1068887fff77dcfd9ebace41d7cba3b90e076337cb93475d829833298471b0e530b012d8dc5650050aaf8513061348489bc02bd9eb759d3ce746191af2c0504511604094b0102b80b000102278a2335d7b6e31ed547261423809ccaa0f0161deed3203a07a25c51aa652991e43bb401c4218f10089703824b5347cd0008f2fb2198806111491262d8df831088de29951a15a1328f55493d44982199d2107f17005abdd4ed8f630a24492e6e22af64da5cb1cb008e12600695db61c501a4210518cda32b250040819a101204e465cce3be841a48182bb4fdab66295e782ec2a6c30025c03eec01f242da11b160191bf97110ba50413d90b803a48748b603880064165140659ce1c4ac8751e1c60002fdf7b587d04889a0900c202b368cb69a604e4a51893781a8046c52553c04200047c340140dcf603d600d1381247de81a8c83ce8bf260978d1108a38274e200ba20e00884a41810b121105e1840204d700400235c03b00204201809401104971dd06ce45f206ec412109e19c0204400170020804a004202412608115043480500840017038c8841fe85ec80f021c8187bbc0ad198530a4b60268000ce20088004023ef14002a208422f1a02007804043967c4710318bc000400321789005be014400c84440000401383921d75f06c45400f9040ac1d8c0001a010c0000024c8088831020d3c824831440004549019480802400100808527e608,0x3924e0891016251a6b7fed5dbf98d079e693619242c930b719b369a73deba1b74a69fddf583737067f26b357d29965fe54a8c6c976419dd8105efc13cb38309222c3f893f43dd4b613865e99f75402105b6f8954422ef619b16fffffdbcc71cdc3a9f587788d40627d88a5e376e5529c197cb6a4fae6e0c12a083c04f073ee37ce6e66d35213dea2bcfaea833ecd12a026cccdf11ce837a4bb3eee2197848dffc4dba534bcee94f9007f7d6a9c9e861666ffe3ffb9dab8ab3b3fe0d7eaa60d7d597bee9e3faaa7d9ccb8297fe63fc6b57b2401cfa280c45f96b56bcc8023ee8b0fb9732bfad232f6f2301b0cb2c84301c169104ae7ed5c6fb6ffeffa11fe7fb4451f1d7956e52233b92acbda3a6efee6f2bf7d7bdc983f1abbdbfbe6b2efeb2e4e9ffcf71fbb947d17ffeda0a7fd74da3db680e4d97affb73f5efd76eb7a35e74be25e2329fcbfe5f7731bafb9dfe2022ea05af0bbde17bd9fabb3e7fdfa40960208313699a86d6e37f1dfa9bba94352699e5c9e1e8b4aa62037a3cd493d016e15b2d7732eadaf89d5046f4d031f976a76e7a15aaf7bfea7a6f8fb37e901a09be1f89d4e5b9584187a169383cc40de6473c887e28192071d62445d4baa26852b90da43ee3e8546f7ee619851485ebde9853227161ed18d2d6dbf7924e0df94ba98d74cfc18baa05a8d69ee61dbc4fa7d50b797e7e20bc01efb05d57c2fbca1f461194039e487e9577f12c84e3b63fbe5bfde9cddaff4f3b774fc9fc73339be6acf1507cebeacc7343245dd0043d0be5c3400a8292abcb2cfaff957f8f5f0fda3fe03ffffb6865ffaf279acaed688c77eebd9b33ad9aabe43dc2f9faffd6ce84d2de56a38aa1ac5b4343b2cf50d789ebdb6f41ef6fe1f8e3fbf3979ca3877923af5f83b519ac13f15f6fd2080aafc8961f6da797b8f927d3b8ea63df0ec8f7351bafdc98318eef7f745e73efb344f3dae6f7157f9e83aa7f8a3356f2667a6971fc5ebffb9fdfe850e467332f7dd4b20d40d9dab4d7f2ffdb694b7ede3ffb29ffdb3f9bb3c22845d60a7b8ad60fdc922b5f838335932b97de9bdf31194d91b4f95ad8e19eba39e0e6dbcb7fde97772fc3f47faed9c1b4085dba0ff134aa8aa0cc9682891401f779e8bdf5f3bfbaeff77bbef570966fef5ffdc43686a47ce7517a9e46fd9d8f72682be9e035a289cf9447edaafff7aefedb6f141e65efe51f3ebd3c5169d7f2a68c2d82c8b3467ea73eaf7ff71a5e4af372bedfbc88ffc10879721c19578675c407f7fdabd99e88056ab581c2497a2336326c3746c61646920cc77e044012a8892ae02633a165085eff3ccb9740800f90832fa50625bfdb0ffbf869ab6b93369e1f12fff5cc0f55fbfc41dd820f1350c5ca28c5040c4c2048481a00085e16a98756ebdca280b5f63b001040820544905a190f23f58700b3888c67f,0xad0a05842000110d08500084400490b2904082091000074450441000010a0062100b0024e0040030012b05143028142110000c065f01000109e120d28220242020b144b4c815244e00f0600808834b8210016a88090e300002005a00200842721201047884c6748038002a1140c5204a0801442a004224820504461084293001493804b4018c150112e248821d143808bbf2da042f634000504281848020200666100a000452621403e20802c8204004000004518000d54200c03c9e14018c0001780410a000420613144225108089e01550127d146880b1800c600001e10400104002004000085a804200000300148081000b00228190191944039602118b9220d802000080040001212220a1840e010d0000a00f16000490620003110010028e480218600081834002c0526001012400000000008005880000009100abc23204102019240000000014011044a0c0f0709240025001280200584c0200100a000128b58800a810c1405220008000082814410321000400094c0a120298000049084a10a6581600008002130020f44040031800022518d640043504c2025ee54404066aa0828241c341011445184528d11c041000679000000143100015d808342401081141063880200564248010002431007800a140007080890040030084118004001004622a01b9204a14b0020c2a301a100c1200069540c000002000022140e0010000081502010001a400160412420020209a7000059101642401c0201040001c0230c00b00000402f0820608680807260018230810000009440006000420e00000006081100008546715340081042440108b0500e04110045900912382511905c354e5204b0bc04201f00240008108a20d01e80c4600400000c601452c00000086421220050650a8004059bd01190021d000459dd00028018f0408f0911100c0108480680012102000019a8600100081802584180380c20010100121a022041040220a2319a050014412000000161034b0015000c00048300c000100000600404119421a2e2103f0c9490241024441c5a671040052001dae0b1a2018055a24a45c0863e90300585006c0fd83440102821dc0ad384410008c204044c1264204020369270030124244094012010400a2a4000110a069001104001108086001012c0160d1476830a701870300500100406281300200150e0001000434100860e021a2c4963d05c06d239e20080509408002101000805204713023c20c29cc200220109110a0b22440000031a850c7c40629056d98d93c01920001828a320c2903b821684a38791c81408030119c202280168f02b144018d9da4024b0040194108c88a411e1ac088a21f88e100b3d047d58a06a20e4fc8bfaf0100b36e7e55db3e1f95c600114001d7c680400aceb3eb4d2bb2f2440e0980018a08240a08a7,0x441098094cf68a224227e7799adc41482e0e749240cb30b06933785ebcf067ddfef2affa8be3ff49fe90b0c32fc7f393eb7ff3d8a0fe69ff261edd2d511fddf7cd48b1693502c091ff0183b0535ca539edf030db80b08f3d98f9a5f7dbd398acc5e081855a20966d47c845e02e284bb1733eb284bb8583390aabf0347456ce7416c078635a72a2908b119159627bc012113725783099a95c8fe0266717c88f799b8a1b4400a48c69f819f68d37cf2f330ef1a40e07f02a7dfd7ec708a824023fb00128ef5aeabdf88e83a9d2e28f140100050182c0004e4402398ffea80ec8abafbb31a928da4625603ce0368818a15036cb14de8c702172e8b8fc08a1c634298da5b5879778133d48184d0d0e2ae0e003bcff9f92a17f922199e540a22fe96d511750e79beb105c197d2da096ac46dbb11ea5f77c78fa3fffbfffcaf744a48cdca716a049efba8535e82eea1d0e270d8a20abfca6beddfdde85b2bdff43c48b329702269512ed22afa0dc9e060be783a1b248bedfdbbfbae3e4291d63b9d7b636842d5985292380406de0e5d749a7bfdca55cd982c329a5a3c0ea0cfd8300bb6b9191de691d8a04ac0a05a0c5bfc62e4343ca69d86fafd662844c1c6a20c7cb41a0b3debe78c664deb0139f4f2e2dd980f4842f4224ea010f16ff0443c50122597af4ae2c80885c30c9a4280941f7d5c4e5c6e36108da0ba6025ec3d6e8b6debd1b551decc7446c7e948e5b6f69cb813dfe9ec56587f8d06afe83c2be3d5d6a9f17e3dd8e3dd4b49261dd0e51f0b717f37889b8a598b76850168c845d21831847e1995229222025dfb4a309606a3e1c0184fcca2270772797c8b8262e7356b2a828e402a0c05200cc108d4e0a95226a085b71f00002e0a18151804bd5da5646c9f6821498ac097828055e080506606c2281102303d5c08412529c114ac18102284636ecab5c166287889d02c5e5399ec5d370700668250c180da535a117e044700502041ec4a6000c81538b20aad5119867ddae682b50288982c5c23aec27bac477a2025c0c04d118540b1410b5b2c403a200488e83898105022c0802a981eaa01342a299001248d7210ad6840401804c2949014d0047a35e6272bbbe01340126f2d53c1400e154e138f1e6b96430620df10032dc82448313ee4df644a784c0989aa4f28b069881009884325290a160141e0020c045204800231c01a60404381d9968010021e0c1008200404e781010165bd0202480152000804c88008a064208005840c10200040012898cb841af1839a0c406842020007b4708520901c02a8800368360900202423400028002000b04424070050439060020020894200300180400102a800100042440000c000402900021200411a0032000a81d0c01810000c100012a800c81a00021a48610304000210402080092200020000193a43800],
[0x4aebb672c30dd0da56e31402883457fc2f286c26e5e7f6dacfbbef7ffff2ff8f5eebbfff22f7edd3fe77eaed12ddffb8d12043f564dca326efbcf5fbf7fb5ab850a5b6d5e7c399fd3d3842f7df8b796f79f35f4197e33c9af6ddeff715c236cfe37e8f5715dce9dbbffdb7e3aef07b9d1f98dbdcff4f7c47dbf97bcbfff77fb978bf65bff7b48cafe99ac193fe551bf4bfd17f4fbfff23479f21b5d9f3b0ad7f4db057fbc4ff957f5e99358a546a8a9ff15d8e7703d5ef74290ebea0eafe75abf97fa7fb1dadfddefd4efee995713bf3043bfb06ceefbfa4ff76122ffe7bfd7ebfbdd9ddfbfee3c708b1d6ebce17bcfe155bf17b7e82f9f375e5b5bf5dd52fb33faced561bfffadd7fdd7d1967674ffc0ebfff373d27699341feda1edd27cdff5b7f03f3db6ffa45fb7fffaf9eaacebfd3fff8ed7efdfe77fc1ffc13e7ab6a5f7eaefba5deffbbcfbc6cfcdafb1ecb5def7dafe7e29e77ee3eddfbae96d73563cecffb7ff6ffce72c84fffc8be9dfffbfdf57e9fbff599d39e6e77bff77f78fbcdec11b77d7755ff19fefcc86679cf3fcded70c8dbbbfffdfffbff8eeedfffd57996fb125d9a7daeb5afebdc0baa07ab6e72fffdaf7f03fae1a74a9055f15a95e561bccfffebcf7f00a72bf8701f6f9fffbfdd62bf7a66a2f79bddb7f4e66fa7ebd3ffbbe767fbf4fb9df5df2689adfcefd6a9193ddafd7b7efdfdfbe0caea546217ebc9f73143d6f6f1bbc683cecb8a25d75fc7af0ae59dbcf4fbce733abaffdfff47ac3f0e6aff3ffffd436f49eee4108bfe5edcf3fafbeef15136fef7ff1f95bbffafb905dddafbdfbffe5e5ffbebddfb9fa6f46fafbb7664ffc4976eb11eff9bd666b3c449fefffa7ceef77ffe5ffdbfdb72fffff4639f35fbfb2bbfb8736fc1becaf6233bffcefe77ba71f47d77b9c767574ed24178deb7199bcfe86ce59ff6e78715c49f4585cecdfbbc45c6f86bea8ff8ca7bbefe2f3efcedd3bdf77e3c6fffed3df3cdf848f76efff3acdd0be86b6b066e7b7df89ffffdfffaf73daff3164e4e9bdf5c2f7fffedbde577ffcfaffd79bf7b3e7fff9a7a8297906f97d4fb5facfed477ed93cf7b6931cb1236ef4f6e517e0d7b054fa0b6ae53fb6f77faf5bf7fffff664fa0ff7f2bfba8db4bd7fe477efb5e0bc538d5d9f9b3ff6f76ec374ffb4df7f5fff70e645b19c7e9053efeaf859f3fefa7e95fff1fff5be9fff7a56794cdeb68e20e819a4899e7cffdee23ba37f5bbb7b9bfdf29f15f90c5f9c8e3c658f76c5fdf4ddedb11e889ff052217d2ca92d2e3a443046df127e8f0de77d34731a888cabbf9035a97f597f62dc885f45ec7fffb579a19aefeefd7dffb9ff1bdf8ad759fffaf7f5edb7fbeff604ebde800a1e6270d4b5fafc1c237eb7f55cbfafefff2bdf7fe7efde34737f2fefbeb602d6be7a597b9ff58fa83ca5911d0,0x923f6e0a9da374d01180fb70f4e57b84107e9c0031a0076241c4076320249814141242a53018123804cd160ca5125c43284e08c581828649c9a140c450c6126517660f1e12a85468887fac478ca7d9d284466f06df5181a46a0000000614a203345e4e7a6d716b8e4407cb12984ab06666d24a4f056ccf7ae101c22b040c124606d4906409cd2d3f600b022c021029e6993013e763134e33e01d53fa606c22a038aa36bbbb18fa86e380c12163b120ad0f8e1e2a661c4740c6815d6856dba1d008069b25c705412671ad57987f732f58643cfea42eeff1e0fde39dfc56d533501042e09e932ca1882ac117dd75cf5dbf2290efa52502aad4c5122244de29c04730c14a58c9152c7a3243a81449c1301e6c13400c018f000c68213bcc274802d190e1c28040946e3ae680525f4856bb6460e1ed1ba086004083a40a6d18854ed13709ed049702096acb87d8b5e11030515452940b4819e263e271fd996ba4dbf9fdf3c8d95b2115f96daf231439f1c8785c6f3649700466151d99f9c2b4c6ae27ab79eaccf096a6895d631cab31e0608045cefc10082400415c0f15c0137e576e076f6281144f47eb19af82f4d62025b5ef0997a267008a3dc5032a0a1fff9d1cb4d10e7149b3b87f9024b9eea7215087be5f5b49ffbee44ee46c62fab41e558533a12a0307c91ba274d4117d6b8c5799af492ffa58f704419afb093dd044024490a40740061c0111d08141a3a107260f7838622210030d08870b7862ec07c3940052b06101222ecfec2a207d24be1133a297179411434d93aef154b5e8d67ca7d2ea6fbfb74edccaf2f3f8c8cb14cfffddffe7ef76afbea33d2507d094aca9cf7d9c6ef2b2de85ff3beb7efef5fadf9df7fc9c7afff795697ff07fe22a34dd9674db3fdaf8139b98d0ae8bb2f2a5364089cfd4015e7660e98d8e7e5b69c401c887f009911c2f8d5f4ff7ceff3614e22f3f7d8a7edc3ffafa27766f2ef3ebb6baac7fefeb0dd4841046233eb1c30c36d6ab2e0b346e7a7d78fe7d5dfdfaf719b579554e4d3bd3e50e46bb5fa9a64b613fac7ffaffc77d7ebafa6cd2ffc4667600772afdb5c677f5328cef2ce3839b16fb0e604b01ecef3d0db1d69c68606e4def28ec13437acc0eb3cd1f5e10c0cdce95ff1d2eaa5e894fb5c75faff3ff4d7f5da546f56996f1ed56ee245b6b8f69057efaaf8ddbdfffb7a15ffe5ffd41ebffefa06796cdfb4e2a1cacf45ff9c2ffffee3bf827f79b37b89fff39f157d205feece3c650f76c5fdfcdffdf9be889ff54bfc1e2ee85dadbfffffffff157eaf9fefbdbe77f99c6c895791fba97f797fc6dcb85b21ef7feff77fbddfffeffdfdff89ff1ed70ad1effeaff77dedf7fb6ff73cfbff17fe3e6230d43cfef45c637eaff75dfbbfeff72f573fe7affe97fa1a2fff3eb4abb7bf7e50e99bf59fbd24e2de6d0,0x2946107140509b208814000d120f2100890804f40d1cc82db60890f901204660a50402804704c0a40102471008008a028319356c56ad400844c0030a10629b0aa8894822004003486a3249280485240820c000a4e806020304b40200ca2b4b300849000002882408c000200c09060501820146144111740401d30ad70a85818834a10908a1a010413aa414c2d822cca162c2c228ce728468049f008448135002ca0e5000180200005c660bd400709941d008116028a043141040023601005a00c7f24461005049000200008508a1800a8083d241051002102120202f262026a140000e8046094431c50ca4830a20005088040110981902d04c5871b33010121b82001884241e81a013a09e0120000e0000414024a2f3966114442450411004013c01430400000018420000083000022420a80000208105888001009404a380a8900000c1650140100018012002803c0d419de106543868420008200802906041008ab10030cc8020085300424447e88d8222806081040260c80a16122040217c402612067a50567eb3f2110189304800980402355978d700003914a2008c09001820261020e8b9a6894874182175cce55436e82938e974ce0f5891bc6a01f16a8ba4a30000a48094cf7c028810c08224b09480a4a320f2c09ee060698821ab44d50c000000ca058842804a8a46310812a44041801c200114000108bfc6635caa4d0ab88619703a2ac0e876904cbc200602110102c07410498400785a2000060060ba00124011318041b000001e0148e861636610a42808805006a0800b09025c410400104b1821350d8407112043380000002c91a9d0415e82ca2068028256309220c80000001200c005810b0a0520c209034195000079886002842545c902c89804c12003acc06c1b01764d470ac29c012990c020293c043150c2001151929260023e6cea326020b008a104c9aa0c118086e00232404004d8098213885248401800100620097aea099cc1092032f7099062648a8180020929004201004c604248070a026428a1d7394720574b36d140438101044842808004013e230380907a501187541021eac873849610086481d4b8018026241042204f00e895171135030692463f618b614730e080051336b06400280050001a2a4e388183b80382812399f1031f08591b49191ba4407716ebc0011072c1e0124832a001a001a01014201a294322d00100f41201e0461c301159e445ca1a4448564020477e202d3a0e1a3c38a70812b220320442ec174f81ae5a2dad5568a5040200f0050eaa9484038404b800f41f6d5806a04428885a0192107c0da1000400890422000402620040600440cfcac1045610082320000100ac73000a801cdb9b10bb00103a394815e09a2e45010021ca0800300030184c4531441493c004e816640dc0a68ffca3010025,0x6129060a80434bf88850f954008218848012084028320e473080050000159810a1841004e5901a500055101ca050044902113011122176762b6000c10085e402e86e46d4108b58254408000f88225c7200125f0117c5b880e20048000009495320161a524f5059820247860ec15ca804acc50d49044c8842e0020008010010054a52884400051c7a512a15740020d3548c29b8870100820b2082937828266020000024a38398100602e64a404080108807800808420404000400591463da2fd00a048b0406470006318ed71c7652bf50e43c2cc102fe79f058c339c058591150b000e4149525a580ae8d626c141ebdae9c16e0216018f905810002446c210040b101e08a6181694c607322104d41a01c2d1282880514400870211d8a2658225225e08000c0c46a00a80052072906a841c0412801040601c04300004108084e71a34ce406b202016acb17f755e090015084c044001c200201a0744901692d14a0cc054a594f130158e5b82300f8b204745e49b601205091111651008096025881084b04e002822001ea088daa6c0010150148708400840040010001280770464e000640413407440816e59244c4d2024ab90c1582168030218063b22715d40e347c510831c14f088b0082396020014032060b59401c1a1c02000584921c0ad481220dba020b01122408541b74293453ab0a012e7a41d51c449df801000001342a080500040a44343800090514e41300091a0882000232010048080010400380942040047241231d4b080a20433098101840e0100410434033bee77d30a0de7ce3920e66ad9436fcc7246b18e08a34c5f7dc7b033c5f1f98c428a7038a80198dcd44942260101495fe33eaf1b1f56adc1574e4a803fff508c01e607984ba24801824157cfe690f528085ea01b234a89488982644806c009ce4ace4840ab2101153d3b0c1693708c917504762f93008e226ae392609ec139bf2f532410872281f3a8468ede9031e0110466abc34c28000d4210c020087d0af57167d1a3cc01b58553540444c43f3409846a844a8ac40000bec5e78f3013df47ada69809095862600070838094e541526004a73e50362262bb3428809406b022ceedc5588447e48e8080c00400a410ee40c841a1403894a91f31426880291a1f0c6102049b8c8f20e2ca00c1014a8641e57efff2ba06fee9ecfb1ff3a1fa8de99ffdc23fef7dfebcfbacef5ee2b490228b819289f9003eca7d1ae6dc5dbffecdfdfec8177bd31b082dfe6279fbf49ff7bda857677763e0060204f0bec71e78443052afdcd64741d51775f014ab137e57d802abf6d4df5ffd0f9b1ffc7fafbeefc7b8ef8e505dfb8ffe53934669c5ba8af7359bb7fb3ffc83c2de2e5cd31a81df06fbf6bf97bfe1ecfc13efffed135537e4afddac361a7ceb7f7d0796d0fa160943f9e742e690012f5],
[0x296a8004fac9002f6aa062609776e49eeb57142cad1388109336a1cb8e421894b74bddacc6be539f480ade2cf87a39cede6c3cca05a0980949ecb2d4d181dd71522f90b272582d8b1339bf073f9a00de7a880767834453c19dba5ff15f2b78ccda1a5c51020f27505ba56ec2722d6b1d17bf285ba9407393ba8b72070524e709002f2075fd2e6c58c05a42d60c90e03440404d1528e3db40f3c24c31f4fdf591165814c5b218d69b81db4d9377f3e760871f084776369bde93e8100a924002fb68120ca5cb8fdf18c412842890d400dea901706cd11840a8230861ea004ca2e4fbf17692cd3520495308812c82102406aed15cf606e2e5622a0be4881c424624c26052de92852198c0ccdcf123a41e0b47d7d531146a9f806b8d2e48897ebec60973c631f0b1044517d2d8016a844be1f1677ff5bf8fa373cfff70effd5312c4aa31be04ceef6b574e8080a194f160e4a303affebdeb59e5f83b2f494c2810e325180269020ee261206dcbd46697b8fa390c8deffaf2c9229bd582f41bd8670b6832f1dd7b90988220770f61a23e7aa60a55f6d820729befac3eeb5f8ad11b1eab1b34f49700b96415200a2234817e1c68bca3fab6fd9c23d9cec60800420a00a4e74ee361407ec113c03030fae2d4cf85084bbe3051741877a5b4cc9cc806a0cf265cff05cc450000ba40550f9a1b441a09001a02ee22a200274c61999a1549613567be483e5d47e1acacb124cf9e685f65edd21cbefb2e2f6e3d3ae3cd96bbf15e38dce1cc234d641dd0c4160a727961b8febc794bf4c4108a20b5029835c0905915266b90008d314238860c622002380884300e04603064afc477a963010b946580c2b004c00c4350c00008701a2880341100000e779618e865d810928c15ae2c1258542c502790000454b0242a647389a2db338e20361134230b03214bc44092e04493304e868a01904c620194100c6984610004004480cbac38946480151920016c10010041b88800b0d7daa234cc18143f8ad42016182434227a0c2ea88abb3b0a02ca10f90130a1312b7df8053830004c4c20384418053632558f1ead0c1c71621abf01047a5051830506850b0b5a4c03a20c01201038a07ba912713b553ffbfec9c900b0182a1e23e04804c00095125fc641a062cef5a0e01120517433000e3835f91c84183305023864ae0310e70c5005f6942a023bc021024101007202333d020c0361383a00657c40108821c1a3a40484160200734082db448193429ff4bdbb4203604716f9bc7c00042021d8178602422008a4406999c8543a284b8465417ed56848214288ad803921f584ba170010490022220070ad6204760165646caa2840310040760000100ac719002846cb7dab0b4001092244414619a2ec50000094284880000113cca1501041cb2c404e11e756f80a68f7d90fc2900,0x5a576a715db0f4d0b1840a29a64ec20409bd14b4078ec8088708949a8131006c059452809cc4c8fd8491448a8d56ca48a9c685f4c41abcb66e824b2f58e17f4d57a70b6a03ca0349ae3fcd2628d9b069a69c90b76e934ba7eeb20208cc36a2332e967ac021b1bf2d86456700d0003c2540f76a1401b03f3ca1f082f70aa193c8b0a71b8ca9c322094785139ada0a0f57aecf63d08f721c33a41d589e4c4f12a2dbe5605fb89a9880fc0080b523753de898266bc2bc3a439fd2710163205870c6a5f45441e11759214223808b018d1002e89afa006456390a6de2941f7e3c17f1a002c82ed12ce0b04b81d7fb3ef6fcff36b2e5a4d57685d44a4a7bd3ec38521f1b20f07fec1ad8d6e3d2bc8574099e1e6d01c2a4e34ed6e94e6402fc45d0069009a1bf84c4546e20ec80120d1952ba25c441cd1aa5870448c0a50bbc1cf79108314d8987d6004c1aca8b7ec503510d0ec51da01f4858e872632db0d000bdb57c7c5cbb517edfa43c9a4a23764527ec89800c0028d15ef5656fdbbf42bec6f7fb7350fa8ed9d8d8fe8cfb9024d43278955486aea151d8d7015933058b148c1b201b6d2e0c04a8bfbe172ee6ba23afceab66bbef2b2a6deef3db980d83202732c2521e7160887900647ffc82831fe1d2d5b05482fde3a56bcffea0c6d3a13f7b4c86a19045395b17ae461451c744cd0812222068101d931b501f3a0b87d66768c4d50fbeb217b21e03d8e7728b89bc220ea031c10ac0851c698a02604aec06459450fae0218112a0cfa5b2200e2e2949e3839b77b4a5684d25edb9da30cb917ebd9108097a67a457f8d394b719eae7a328f1d38ec6f4e8e61b9e6520683ebfda71bea44a38aa1e8614c0033c7408d71ebe3f977df74817f0692f12b3e3fd789a42fcea870cb2831f14fa8f20c5fb86405443dc1ce10f1bfc2880123852eb85828022703f85d936e5d075c59fdbeda6150823c2d871c839235c2f3dae37cd8ad610ddc336bd2ed1eeee4ab507b9c5feb4cf99eaadcf7a2eff3695314dd0bbfc0ba644bba6006408055fb1132f73f5bff134bbb37b0cc6a24ea8bfa03e87c240966a758bdff5abbdfeecffa5ad1c3d06fdff0ef165a61e704511208f8b4133232dcb2e72d73f7112ba0bd159800190fe34fd3e210baede0c5f1e29efabb7455777292517d2e79a739b40809000101b100160300e08e120477108103bdc03160e142440a12011c10100d42e90d4206e4013180e1392394480120020837a80000a0828225150e0e1380004057e0988b9c1ae220cc0d000c62022800a4502139891c277b200062e28d81d02235481b79208400f000a0030044611624060071af22044001296cb8d47e4160a0c26400204002043b1c85030ee63a00f204004060c0061302ac1000028ca2882300009bc8840314000011000e014040bd0608a80d8a5fe08,0xf5c5c3fc324e6fffef72edd26cb3654e37c3e22fc7c7f98cbf7fec44bcd821b9ebe4ed5b15ab3fd27519f8782af129d142b17eb23be1e5676a5cc00045dfc39aea7cbac33cdbed9755ce2f9e7b0016f44b34304dd6a9fcda774dfdff31cd5ccfe176cf6dfb1b095087fd1af0be3f6a963b989db2fa2098859e5f39c37bd65fbf6b416b4ff6119198d5609b51a141f15c8821ac40918cf5af6bfff6395b028dd920407803f839f7e9057b7e289c9ad29ff6d3888c21eb38202f8fc07e8c7dfcf9500538ae1aeda6d18cf2a95cea029403915ee9ffb1567d5bebdb7be1df9adb5eaffdf9cfb9f6ae942abf67edb5dffdaf947bfa6b1111918ba0a384296deae4249675e78220a2cfd7eefef328deb371ff4c2cbf1b351d6915faadc55beeffdd3fd536ad6bffdf7fe6bdfd3fdd6efffddbd7571ae4de7ffbf77f1ef466e3182404e9be963cbafcb28fbf737d4f1ffe0fa39faf4ae0b6e7158dbfa596adff673ef34f860ef7ef775f9bb5b8ffe8c34e170221b849de3ef1d9cf0664846dd77b708144d0c3f10461f9f64c9ce35046878f7f42b3a0cbf68328bca3c4eb4ded010a9b74fc91a2ef1534691426f29bd492281a33b02714d2822121a0645882000b1600501000deb649b1680092d40cd00f7f38480026500081019e113f9d9743f67a360b5fd5c8d11dd3f74effbfeecd06f225d7c9ae776f99fbeebc3cf744000ffc7f0ef5f88dff7d43edb777fc76e6c1ed9d5fcf1def3338e0b829fd86a842fb18ff9fed5ffe0fff777f13d3ffb2fddff69c58e4d84e40d0f269bcafd773d2b0fda1b249913a220774c5d6387038eb858f34d1d7d21e5fb8d65d0db5dc1441088cc12f823bbd6d3ff8150017bf3b00421d9436c40c0e481599ed6fc431f82820e48d76dc0519ac1f170a94ca8a80b68b821a100d1e051e1462a4c06ba4760364052f1630c96b3a3ba55a0ad52add6e3a2047b6512046fd954251b5f433c2610e17908fd024b9003f59e5f5641436c4c82afc4b9d11316b296f187cb30952a3b888bc88450481e004a39880101c60ac090e30b810fe400061c56cbaa750c8f8800e3b05481b0b229c04a004a576ca3dabcc3b03f70eebfaf45ab27fc750aead228addb981398080191a5f0102f5e6718c04993391d2e95f9cabd70648fe4300c0ff1d6e900e4693248080b04884e60880b061105e0a440045705e103a5c00a23a001c1d184a0105b7dd136dfe5720434002015a12402340800420204000a8428400370a48d8c0600a00840134098c804050a5e350a01549187bbc81d208610b1a60fb9a80c899468223805ef5c125a20a40282644000801423867c471021898000300184400142ce0055a8484448240001381f3dd71206420420080403c198c000120148101008448848391022f1c005801000826909018481960502100d16f5bdf27,0x8a0a2480010010001089000451048b81d078850000000770404412e1460d004014021221e04400058b0a0381c004100e040808044590101891a014e2382224201083442403300c4a0af0704004af4b830848c280810e000100061200060022200249303804c8f48940022810481190020245412b4100648221214a140525800284b680a0018445052ad028a618b22aa037da52a46e7340004000098400b420026b2b93580306620443800104c8208101400c5760d88057c210c01c010401820261724421a100520e5314428111a0494c7f0016284c2900a50400402000c224801040028042081000900018004300021040000b00e007463c4f5801f61017825b68d20a785a541420110100c221800e00b38100c44283008e815022a40120028198c042000020001a42000072c101032428a04008218004088040009108a3d3b0144029030500042040040230400130515012900349016842005a4c4802884b0501cab1880088108548470003002088281467022100040200481b52022804004c892b10067996060811621203a1fc5040230801122d3cd6425c3f14d2027e554484026e0102ca41d32b190d45126d31d58c4c10422404000c15a3214d9fdc89fda48b5e2141a6fe80a04620b8c040800430247802a120e800e0c02028a00881191180082124c2080830a04019a2880440b44c418c9226041101c10839c9d0030061a0036000088c02018001a010041462c000c030d444164285017d211000020040021000008008806420007002060860250f2611122f0894010008cc0c0600046cb0000005a88318008040410138088126203481a00500a00000005010550322505c04c212c0064b0fc0420af00040000108a00801e0021480090600d6020800010000864050800c4200a200480134206d51800a80e3804b03084209a0429a90090d100085401a804010800001d1828050048c0100041d020242081094e120a520061042f2002212020001000b051402923224d01054804e0848900d04450400448c59711d4200062103708943024182444181a641040213400eaf270e793991d280a4540861e1162848810480cd33c04808b204858d988400288f4040c44126028402036c802020004104014c00800600682d4420601028001101b0133808c0814d710908d14f4868f701110700410020006081f01201200e0001031c04142060f129b2d0062804806523de20bc154820c012103000935204a17203c2486ecc201320309116a0b2044a820039a955dfd5a67d03ae98d93c7091002283883204212338a02848147b7d80009010119c040484168706b145018d9da5026b0044194b9ac99b411e5ac088a21f88e900b3d2461184548a4b0fcfafaf8102336efe55db3e1e9562803141a4d7e0805202fefbe3412d32f2448e0b80418b080600008a],
[0x824894f00104000a52e20404481493c8b778e4264545f7c98e7ff8c45bc967e14e60af5eea2b25867109e046a2812d914020ce2821c49981493e88c1315e069a1002f4b5265081961bc022905b524a8241606ad0812c345b164dfdf715c011fec3e095bd144814e881880cf02e6963923b68b0bafbc510872a5938d77af6ddb96891618bf236839082428801a0693000c82e1c9d919861444b21a5455724ad792a20500c0030666d479d3448dc0e8617f071a1048bc03e2b3dfe9b2aac25d62d500170abb8aaa6d69f146ac2918c09437503c12e816806a1a310422186e1c88a5ff919a128da0215803004818100149000491a5a986bb89f69a98e6d01c3a4212654070949b286890a89710803bac0e0297c3db73621291d808cc092c007cfefd0d611635b0b1046117d6dda47a9479a111e62ed7879fa3fbc1af583eb48e2345ae2336208ffb2a57464001a5a0e0a511b2f8bf1aa875ddc1cd04e2c965a2b4303c300aea06478c34a00fcc8822c832235f14ab70e8b08d3e435041df97920015cce01b106eb517680f462f422859f6a8b29504af60328e4fac6ea64ea515cd57496dd9e4b1a706182096c5d12652a5008383002c40201002007459555dd5834256188bf7726b890204021ad984eafc900847c0000206081111b190540e8af37c9526c8f080083d84aaba49aa448a98ed4e8800d2e08c50a21c4de41c04ae81001b1ea99f1bb7f44aff4b96c02d2cd8045c75fe73386f49921f586a80238987a8faf178c8e8ceab017f1dd704d47e6841004c838109bb258001009411a268100205190400d2080000888d4f1013118810424448022050198010a9c1c2d310380431480c09004444b03d4420af21063600010a04d01e0100400d00228c6805c0600200286423008782444de08000514101a8100e011059ec01028180a69c09a191142c00284056828de3890000b929f10110018050664380200420030903401e0481002400763fffa135443062204552a9233ccb40053806ec8ca148e18452348c434e0c301460000084450cc108002424462c0aa0b840b52010cec483b404811221220aa99401986a048c0060ccd83840d02932bc49d188610082736c9445024028480000102c130f02265e2e25200000c202450800a80211130c5b4500d083010228e9401864c8920a711034280410024007020100001430e0001010c24043865d129a20026c800806f639e2000140080880000100092720420468bc2cc2094001aa8109182a0b201020000382954c5c1867925acb8d93c01930022030830080903488360122e7b7cc0000002139e001cc456c707b145018d9da0002d20031949080112201a0dc080a01f88e100979247d980144819afc3afaf1100336f1ec5d13e1e94e8881541b4d7e2805452feffeb616930124a18204001008916890082,0xc4ce85ffe25f9a37c626fddb5a9a1dfa3f42eabfe56fffe8ae7ff85c98df39dbebedad5f2dabffc0707af96612f9aff2d339fb3e29e87fee67beabd9af5fca98c858bc77fc5ae7db75f22ab053f76ebe71b9defdf3e88e5ab4ffb5f7fbe31eadc9e1b1bdde4e24f0fbfa1cf12ee9ce9f3729f0fbfede94875fdf3bdbfad66dbeb759ed5bf79783918346d975e56fec19400f3636d28ee52c7ffd2fe5ff33bd7da61f7884dfe9777f1f99769edcfedf53d7f1f01d7345fdbd2dfef8a1ac25d27dd48939fe9ef8eed6bfd6ff7af2ce3deb9dc6d7ba95384ce1239d4be3afc9ca2ffffd7bf1b8d26fe6633ee6af9938a140154b1b4b12f4278abbb4de2d21e3bdeaa77db7a7252a87ad6e9fd5a98fbe61e5017dbf9bfac3ff75a48ff571fb5fdd6dd35ed37fbbcb91df597fedda57ad65ffb31632e55ffbfa3f7f1bf5c7e7c1ff9ec9f636fa4deef6b5b76fb47f5e3ffbfdff7f2ef6e6a73d9f9cf44e6fffeb6ec78387c6bead56fbcfe7a2dfca461e3fabb5fb6bb7afff9bfa7a6c142f437979945c890355547f737ec09ef2d7e7a5df7f133972faf6c729fca7c5efcceffdeddf7cb2f32feb77fdff1f85e65dfd97e29fad367d1dbc7b65c72f1f668f3fd9bf5e769f6b8ff74bb908cf8d7729b89e2f5e7309fca4a14a86b19b76bd0dd6e33e7f3d5bf79ec2ece5d5c3eba4faed47f38dfcfbc6ef7f6dfdaafdc075c6262bdc9b0afae8bff9ff42fcaf70fff86eefed97ddcf1fe779cae1dcb9fde6ac03f93c6b9fad5bdcbeedfc305bdddff3ddd7f6b47967ce6afc93ba7dfda75cf393b7ffbdf30190784287f6e5052643579773adb5e4712a0950dd909ceafdf87c2a0bdf71d6b33be55531fa5fc3f7e33af8455db67dc7eb8a49fd708e2e86b5b96f68a261be3581924c9db28bb89983f76fd15d1f4b19b3345d293f74c159c78c0769e5ae23303f6dffabc9ba287553d9ab90fb46b69ff185c9941a5739fb93db7c4656b0de5024ef02157af1fda4197ad2b2a8fd735d94da1255afde5ffb380e80190a1e86efe0c1e55f1bf75003d4bbb6b6df0aafd5b4e671a7c53edd3cfee3ae84fe555fcdbd174f75e7ef53dc26d44d8f077b02442a7280df1ae66eccdf8fdf67ebffdf97eebfe0a0aa67020035ee61acb9f523baf54583881bb4aeb1f24531da9b1daf80028579f775e0603c85a51190b041005008c5d01a504f0e018100a60210103df84890d4b7ddd7eb66cbd80d30051814cbc2185480843224233c8bc28a2f9e280b881308b3808005458a0431a8fa9feb322c110cb8db3c70909a6093ca32510123c88c204812f95ce1408032124c2406cc16cf03b16c65cd9da5024f2047196b0b4298385e0fca80a21f88e04037c1461d65c0c256ef44bfaf3919bb6afe55fb7b1e944c4a9d4991d7ec98085acfb3e36539b0fb5e1d2bd0018b819fd3138a,0x143068891cb224002105e37d26c92030808f14901208001340800380200a8032141b5221d810122c0ba41403350a102938c68409800288d080033c159a00246507404108d035542288858441a0508310960f811a001cc36409221008c814a100168060826825122e3800c403508310684026202001a283f80000c4208428204682ca16f0084a2a260c594a08041e02025534021120111a9010404a6284c802a49c510f2424440890e004c067ab8525200ea265991e0a92c9c23165c3728201140808ca154600022900b901b26e1e06b0192400882b81c04f100dcdd000040001400220220008007ae040011460c8411123a0048443ed6c28d2064a00820c598d009910219751200a80000094184c300243c2008cc8081602ab131b243388204002083e1404b08421048280208055124004002513a100000083a003681054156316014c400002056001800200a441c002200090180040c251c10001536900809c30310000010021043fa4003639c0805048001440400a643c2180c8c020848740b212ec488208a80144610eac904e20c01242dc0224400000000000211102a02a02490c4c120d821060080123cc60cb4001c500c001108c001200050020020463004a4510003446935e4199d30f7090400566231f5cf56d6d080402400211819800a0207614302802b560002199c057e13037566652020001c0020801f6e40280b008057000862c1109820009282100019828a2084c830964520a05049d05e5000002a041b0a084808024000c00b01113831001b02900050603480e442d40000226a266c591e20a2a20e1088614a84456280805e822021820c00a03a3f85560ae0029241a0aca03a03c2c00800da8802183682684b6080506d0614800904603b0813a3855088024016031000088702b21e212693201c081910e8425e1840d7350a884101000c832a700029024104339a74c31578a1402c5a0000149002601200e61aec91013041006050230401542161084b69249140400802004a020414696517fe8a00c1e80f86086a8824010c800b1500a0251b4d9300125d00010492b098588a44000298a1259301281edf250e8804898ac91770020588171120c0008000040488040067cb4880e041a180a21772ac1d6010480851080422601f4883000c0402824b06c02083e86935a6a9879451ecea1f51a0fa8868241c442ff55c5efeb8087b77e2a4822c904013427a88ffab69d29a5c6af373bcddb98cf541003d171c19da0079dc47f7bfaa310603817af40188453a6b06304c38f2b615660210c8060c43710a6008000202a164205edb3c799324870fc0c2398104259f524ffbc86827231220a21a035f35880f55bbfc41e4820bb17085da2877040d4c4008400a00404e06b3ab54a3c6a2800e3e3a03044000ac64b05a382d22f18705a10a4e45a,0xa9e712704040dbf0281800004120400559d181641f94c10eb7cc87186201c600a00010000314c082040c4018c0108a0c879139a5572d5001d4c1430a64e0aa0aa88f0a0200e41b68607a786fa08134c822c221247e034082e4900208002b4e0138161e2a039029028405a81ec114054780d04d1200113c44a1d206c30b89038830230308a1a8596f54ac24c2d8a0ef4526c8c0c8ce66d66b449f1098400550026044c523988af2001d620a90007008ccb00018c0200241140080023c57dbfb808ff48640005748010048000d0410c21e62abfa650e87b31af9423003769017740040cc0cd525f4891dcdaecb4f270a6ec834eb3158000284004111d34e168212d342428c400bedd0a7e4965370c18f1cb00200402072806d56540c984c802610aca02d0004046a02e000125d790289244c491800028505c0004500140cb30049a048c087f611415ac8185900a3d0180e559f61065d612202230b9580000c3a604d28b9d162ed9491105e03613ca438ddca009408b1040040881b56b204422058c004160658d058f7aa921d0808b25800e8c023245118d712003505d3008c0b009c2022d034e03defd376fa9a3110319136ba6f8b79e950e29d7898f5c00d70000b24a4600001366b010e0a44908142243c8281f2bd11138292e8009b092e6ac4460d0040195b15a042145bc254310000030838108cb02374193c838609925d6e48a6a8c61f78832a906f76b2d48c346e4201213a9038022ac10161394002008560e810324103334f419220303e0f48e844e7760586644803feef7238e2d97e5f995e67affe5d7dd7ff556b184bc3f362dbdfcb37ddfa8f5d07e427db838ab41cbfc49aa8280015b5f40bbfa1076dbcd7bca7490afe15feb93f2efdf529ade55d7ec4fd68a17dd7669baafccd77a9c0bc852ecc09ae3c7c27bddec210b11208c2c6bb2f7f7222c545e2fe29f9bc180070bae6a249ea5782f4fd7ce203cb585edb1de8fdbfe03948e44aaee438ec79e1090ec86333efa8ed1715350b70e7b278a73102153fa2a84187bfff3c37ef77d1c1bb99b915483af4289ae513bb809ad7c0d1798d5430bfe49447a7373b3fbb6c7bb2f016a69ad4bab8fe9fe9b137bb31ce241a577f66d55fdf2de64e154d89c2ddf20d02b87e7f2b5d7cc9ae0b89c2ff0f3d810245967993573748ee08e16faebedbbf87fb2ff7ae90f1ffbefef9f9fbc79a3edc4dfb4e0a3e12f4c301d7c7e9af43346ffd8b7f6d8dfb5fb1f47f75d80effe457cc667c5fcdfef075ffc7d650a7e449a2c9195f7f7f04f86f8cffbc6f7ffe7c096fd9fdd504dedabfeddfe421d8e139a900f84a9a9fb6335eefdadff8e69c34fefcc585b66f7fdfe47712bf7bedba3b0a2bd7a21038c010eaf94491611a3ac0e16a117f42b7de2a115f3fe501081c98065dfcf56c9dff9fffa6ed590875],
[0x25311b8eace34bfd8858fbf091c7f837400e1f0930a0082671801582042fde56b51f12a48f50121d84e6109e7d3e546f3e5fb0cb9a37ded810436a34fa84b567ad7c03b8d9987e26c889910f807c97519c0b8dba3e59b1a4680258002239c8613c963ec2cb369f2f7c07c303c0df856c6cb62f6505df8bf8c426c03885082245cfce9474086b7a3a526f686c079ed74f553e8b7a20118a5bb0c29a3eac5b12041f9faff787489812e062ca17ab8575ec0fa46f1bdc3492cbc470669552da2dd62c8cdb15e7571320629915be6edfe6b49bfd2cdd53967351dceffddc511711504002e03c912cbdcb3bcf3a5c142e0b3ee390e4b54ee41459da142800ce2609c9d89b40f1a091397020620af6c84da01d9452404c4ff480e0f4333d2b377830120629d2982084eb99a002d2052907aa4068498d12210601c883e40bc8104c9dc3b559c45eb3014d7a8b93dba5a5b1e4a024c0c5181538ca71e223b1d3692cd0acfc304c515b21257c2fb80317f8d1c050480e3568700a2608f18029902c828e2633052c6881082281c8610f0f914430c0eed42f3324040003000001101122a22a8301047db62d06189abe96a1ec3d1424f30187a01294ca35d8f83f5bca20e5c813bed2500831067fb17b5cc36ff1c06287df21cb5e7eec33640d6292370655d8762d02142fa13c21b9741b64894656193a336ef6d2d502c5db3a0901f9d1376f9c4515360ec68d385981041ff5031279ba38a0104ab10b46520a0547edc761840052ac73b1f397cfa82e228db0b8111beff811b50b444507bfe7d5fce8d07ca3faaa6feff9ee7ec7fefb282ffe04d77efbdbb7fe7f3aff677cbd078aa8988eef2dc9e72364f1b3b43c2ebdf507eabc7d75ec1a32fe1f8bf75f6a79c2fcb481b864f73c5cb86f33e1a4fa55ff3cfaab69d6566539cf5bddbe9ce68595840ae34392bbd1f9f298c5f7a1effeff75ac793fae7933fbffdbc3f9b7b4651c6f99b75be66deda9c89e3303e5637df5f81957d4b93ed7c07f2cff9636356970e6f63ab57be8b73e1e91fea84efc8f26bcc120cda81c3c51bcf9f4e8db732d949ebe6faf8dbc5a09571404252c33fbe1c32635ab0b6368196c62e7e9efde71dc24aa9cc86a6891401669efc42f3f9a1c1d894b91f3b78bbefff3f5d2fe6e29f7acd0f64cbc947ce2fe22a83756d8cefec269b53fdaff8f3acfedf69751fe9efff1ffefefd81ffe5d2fd837096a988841c27bf8a7537075efcb373f8ddbdac774100d9752cbddd0e7ede95f4dfb9f93ec8857043820e0d684d7432443ff6ffb577973ccf3f2c4b71e8692a100633fd777a5e461efa33a0838fc4e3bfe50225bedb0ffbc86baf733351ec1a03ff77cc0f756ff440ef8246ff32c75e2075000f8df848181002480e16bbeb762bfeb280f67afa83040080f96cb0db302923f78705279ae2a7f,0xe1111a02cce1cbf8a85012205063210418cd9c402a3209243044045866105e20a59402000fc0c84b80da009a05568202abdfbd1093bfeabf2642092c1083c847ed0c03c801860005ec49a02e205cb4e9ae90341396d179a468944808021bc84124d60ea803388b2d4245481c89060927cea62c42458d0b38c0a38c28000400435c841200086233485d2105584028f1564005a83a4010d85b4482985a2c5a4200394a11d780087a02f9628a812345bcad69243a800686021dc0b0021f0559ae86e2040161414518216003948e084cb0088009286541163b1acc42b432789e1170e042c4b4952de5910c8df27a0d17a87ebeb6eeb50860330140111a20cc0480019840e2d7a1981d6ce07006055489001c0051820444b140845210240a04b02053b5207c0084446a1aa800125578028b01e4492d13240401c0c0a10308145c0888b00d80c4f313002a8898f76000d0310f94c2e51c1461c050610404180285de29fd974ad14633b0919a180334c450a4858226a040e15ab710b3c008102682ded433042c2881080a08aa6981855d82209588007c940080010001040149148002200e0100dc24480e4ddcec9a2211ba281e30874d0958ed98e694c0963c4a08c38849a0b2008079b6189080038fef2140f30acd807b402ffb036249a69abc024100732dba463391102408941b48107101828f68389001f018441c3e8983d0c1142a98a604140aca0128088b063dc40804084220822812b308204b030130cc0641842042b433c10393cbe82a203f302e010be2fc11b485404521fcbf73b088997e59d15c0068091c76c50d8ec3200bc2b920d0577ed57d58814423e4241b2f2a9410858082a888001015c406b32b02d53e767c97494e481569804e10b58539a8d4ce2c27c628213ddef8adcedfba358dc2ac12e58c206d261c2cb178da005ad008035672e76f3304e100865cf1dda01a5111b38e3002fa756354ff788029c4f85fd055c026bf047a950449e8ce3ce4e0d701a6eac83783822f39bf310e9099546b064836a4030039a081d8441674beb490c8bbb4b8088ee2cc689ba700ac908c87d0a11b48a8f59c0400cb00721a35abdcabbfd21788b6c61a307f8560f5163330cc04d2c43c0499db5ce0a34404c9c888d93e080ad88216a15195a625bd60c7fa0ebc86d8a0102a38013108a4506006ab8001100200c010481ab0192001aa3804241a09420011060820107c0b4014301001404e580340c8550000c440a06f7406161e6887a8228b0080002ae4174e0154bde1e964498b1c593cfa919cba065d21d91eb80ed9572761049d80a93f480000136407a17004468905a61100000c20006024c104459600005a0081240200401ba22213008811a1b0338010ba3f4011800a14400100a980200224023220960530481c9284141842680410c70574ffac302d,0xaa53202c309c0c814c9180681240f05c8300900b02000124080057ba124de0c100200a04254c0018a450ba9c804d24485000149449c06101c01152a04a6192010874a8203881824200a59278c28314d20820504d44730c0c2944a0004022442305f0e020198c9130037b1028818b1412ec40b45440d6840f0a14908050d10015824802004294c3a609820a65ab011e4bbd0498b2d650663a41c98582094002241a0b6fb5b970102180001800050888d410c0e6262b500540400060152da27c2e976976001051908604814010571621462292c0442c6b304dce2102e70303774000482d44324d1099ac198421e071eee4010e0312c02f875044031f25e30025059a2485c5bcd78481546ac5360410f18bb9340e04421008a41400a8e0c4002d318a1808040246a00a20012259802a8004ae9f80902060440004108140c2a08692708c985d203094a4a0bc285a000040d0040350509180220202a210802b41121cceb79415aa9823800492001bcb170d1c82c3400a1200011941323b09406083b016712a22980040919000c8a00580000ac445101093cd71b583a101200a212008924001114800804a0b0010003481460c04ac8ff096d02fbd0a02256c02440a19170b0200884c18f00320b5820014002cebb81601e1a0a0266a940b2b408d080e3802323e70f5a2038945109428d0dd08f44291080d72071023922be091023006607130002008182400542049108326c2010e210864a06030400184370028295505044200112024b2c0a20012208084004883047c66440824240890e244102ba0daa6e859e410b1a294f1fa0a86a784a1a0a092484c269223a4967809247385f814edc0603d48da0f80910de072da0cbc82b7130b6026618b02dca13119e29511b01bd48366000ee5e62773a13226046b44f464ec0c2200a5eb50003206214759c8fee9401721235c10b4722d0654cf848aa0e38024b85ac0e08decf8699e14fb02fd904fb8201080ad36c8d2925e9c761406202040010080b04c0314402340335061f3eba9945017fec21144174bc4d438c4911081a32c5424011141477a07a047113495e0208204b864c3582501014410fc04c0102e5098030205112893e109dbb6cfc9b4645833c7f8a1114134a42d0445adb2063ce0ed4801200ae2261e5125d790a0400321f4e435a18c669441eeea1ed5e2fa097a051dd02fc45ebebc78086956e2b48221a29192807850be8e6212835c5ab3728cdfb98855410059040c3c420a4344b7f7bfb8c1260301601601754039232430643042cf12460708c04524431a0a802ad80010e977505e5f1c085344840f84a02f8500258e504dfb886a0a1b8275541f0257b5880771fffc41d29e0cec700380088600040c2008500000044e06b9275e2364a282adb65a001000808124b04a183902f78700ac2580358,0xe750a8700fec0b22feb306224852d67837f5f026c6c7f99dbf7feaa518d321a3ebfdad5e8dab2ddc7eb9eb7797cb25b07af7feb0b363f9a7aa5efc14eb19e4ddfd2ab159e6478591d741a2d87f5084a4d739b85b08b04d7f9f4ba5ff15d9f98ec7a9b1ed12245274bff85af166e47aba517ab492bac2533d3a5ab5e4faf2fffaa009779ffe52b784b533c159a44fe0b2880da6d09188f99c5be224039fce8f5d3471480c44f5ef79a57fbf4f370f37329879e1b59d43a8abf9bea09e8c25d82d100b609afce8a4f98c03a866812c90a3e812016389510c1e021ca611888de88aafff1b692ad20656003c6030c110b480b7eb1eceb2eec52636ac8c4991c2ada8874cafabfa668795d8b8738c16be40e02eacbf133914691f13aed6b4d197cfacc79e3f73df6b90471b7fedf0e7a8459b97b647fe5d79fbb77cbef70afb543106c8e71b2228ecb68574f02d4a1fcfcb02bbaf5af9bee7959c5f8596f6944baf0e335402a6a4567ec79215fcfe422c07022190489e5efbbdcb27f54c0ddbbdd681f6e02999a6e95df6119de154d68bbfbf40a10cc8daa328acfbcefa6dfc01b8b176959d8e69103251660271aa1a92291a12fd2256d292890820445d81000c0241c00a44eeb6d8717030c100179f7eaff941600419404505a111129f2542ec2e2a08feddfdd034e25c830bae8716c8a06e60bed101350ad90e65037478300bdc7ebbb0eefdfdeb6efc3e72bc7b46c2cd80c7e75ded7df5fdf43ff79aac9f3c7b7a8fadb39fbe0dd13497d5dd3e5967e78fd374c9ea4998b7ec111e0203562081000441914224a8200dd610f01e558d02002184c0520930065d4582d8157cf404202a07008cab045e0100348f01009203200110024c000888e38191024880025c2e41e60205841e2d11601488000c5d891b62902b371394c314424b99b26ea8662e0844106822c536c84eb038000e5b1180d1403dc520242400904438e001240084419202101449dce61304024215cc082a4e819975792fc2a6c082a5c33ba087e882b8a881040418a880109a4018810e001020c008b6808b050195404821c14004288640a2a1880095a431920a78a9c80044bc27f29bb41af25e2b41a6ad000214f141b9808831b05cc30065eee340010a0cc35125dc143041016e5c0642b58c904aea83fceb0680a0389884000480a020341e1204004d617b00221c00a21400105d1868110026c80101e6030062c40041e21240206080062000400228428041170819d843c90400840031018c80405185f210b0334918793c0ad008110b09602aa8004e01408006827ed000028002020f384240300104180784310308b82007001a06011022804540048444000800138093d900302c44a0049000381d040001801080010008088489800201248050000400204010194899624001000135a43125],
[0x3bb7da091db675c2fbb6ef7d2eda427ca6a770d24bd9388619b36d2539c2e7934b7ded5b5e77372bf4a7b7da1f8f29f078e6c285f6578dc148dee837c7f803d537c5fb0bf78cd4f8913fcf9fffd99051d72721565c37c7bc5a6da7ffdddcd69ee5bfcf8779bdeb673d8de4efb7a463b8d1bafc80faa3ef798b28be23f0537e74026876535bf3beebf4a9c68b3c4f09e6aac4c4591fee3f773b3f76fbdf4acfdfd570246f3c728cf9a07bfd2f37bfb7be6efba8fd27eae929eb3fe3fcebfe29ff7b7fae9e5eaff4f18ce92977e73e86b1802dfbc7e7d6f75afbd7bfd0d634ff5f0fbbb72f6ff78267eeb105d5b6ce5dafabfdf5ff2be2e882b4e7cfbaddf87fbe1c0d5d01ad253a5b9f6ee31c7a6ffffa492f3dbb983a3f907acbd948bedfe9fc6e3ebc775f9ffe65f7ffbf8d2efefcfe55ff7dffdafefff73fbef77ef3f724676babd725beffb3cf3ff3490fb9cec6026ab05bfbf2c6b79fffa993b7fdf691fa7e59b967cba96d1a37fbfcbe7b881b5e6b98dc9e7e8f6cb7adae9affd5fba70936f6ffdffd39ad89ff077dec9a33e7aad8e3dc4d8b7bfeb4fafbfe87f90db3bb62fdb3de5d9583a2c16210b2ce48c2c117850280e1969d29b3c4dc32600354e2997091ce369400eb5e1599470f3f7ded35c2075dfdd5156f89be1bf6c8d5d0a6ca7664df397bb3f2c55dff205b7cfb8542b3ff736899e07ee03fd47c362d80f4d41c5619e6975157be1bc8cbaa75e98f1fee5ecfe9fbedfdf6fefa94cf3fffffef45a3efff3ee77f9647fd0c67f8bf7f939bbfac29f0ffca0258ae00716881e6024ff7d7ba1b0932fa71bc8efca05656198ec17e8da25f41cd019fefada1686d3921b818a81ec3a0303d1c910fb8a2e1827026c1b6089c2b31344a7c00c47e3fd2fa7f78aba06d7733377c08d27e898183ae7df123147d103c863dd25d9d71d0e0c2180208be4457968b3a20542835760d71dfc82263a0a0c4056322a31e084ac9a8db10276c940c051af642344e61d60d85eb2dedab42a1808627f37ba273b9b771ac0ea6a45966afffaa0559cb4371502b4b5dfe993b0027d1121b4042103e7c56d7f7bbabfa6994b714ef76704854b4b18d941a00405a9053b83ea8181903684893436b77f59bffe6fbfbb077772cdd1702f8dc9f2acf576fce4ecb056527115381fbef5f83ff9f137a38fdff4efefbafeffb2feffff2f1fe7efc45fbfbd787a6956feb68c2fe3c937427db43ebff7f3dbff5cf7f68edfb4db9fc3db79938f7ecffcf7e587f7fdef57dfbf7d6aa620c4d83c8316726c30e6865fcecb54f2ede5c0763f9fddb04823ebfefdfeff1dbe177a970f94eb2fa72625effd6fffbe69424fceeefe5f3257f5fe07713bfe87db9e2f12dd7aeb0b8705056e44495613a0a85e16a19754ebe5a2819ffe5b501001cb0104de5a574bdafbefeaf70fde675,0xadd2997c2ca6110f4a7aeff449d5387bf74ef76f5c55f18c9e7feaa55fe667b34e79afdfc26f37bff1abf7d45faf25f47c664e66ff57055198dda037b73c15df25f1f199fd49e5dc9b71f3d85fa98091dd61284a0836b57f1e49eff731d8d6ded729856dd8a6b24db98a6efd27eee3faf90ed697bb43f73d0f7cb2e4fafbfdfd6be9f5dffbf9f1d5b0a3e4afbdc538aaaac0ce089ffe69547b62aea39358cf5f7d10e84007726e79e57bfd0b37ab6236bed9817d4de0eb20fd8ee39fbd25dc7b337b6c9f5aaaf5f08cc129f5ea23c4a7025717f7dc41c65082bdafdd81a7ec8e0ffb3f016edb1a5fb6720814d3081790ebcd1fde9a81d053f4eda59b93f0aff34e4f0f0080b6d6811dae7b6eaab6efe19d2c7dff7d36299530efc153fb6ffd2eee1f837b7b8b91c7537fedd066ac67fe19be17f67afbffb7bffaf65af3af242659b316392cfdb28537f3030f1eaecea07bbfdbeaf39ff5cfdcaa2637fd72aa8a3338b5a6b9ec59eb2df7fcdd824ddb0e2398c9d64e852ccb8dae5e3ff1b98629e6e73dfffd75757673f771721ab1efaaa8350d4ddb3ffeb6a6fdfed6f92da9bbf695bff3c99d33c381587828dc683ff1d535a020e396990921c4f1f2c00844a09930948e36b4308410755486d77eaf2cb1d40409e36478f0959f5b654ae0bf22c87644982862a2598b4beea60f36fa3d609b8763f40de1bee007de79f95ac931d5f0fcc9f12ddf4666fcb8e532d7ddf35fffbdf5bb7dfa97f7fffaffaffd7b7befbfbfcf7e7c47b093f5dfbccbf7ffff9e1fef990bbcbfc80000ad091a2881e40a5590100973031008a85436b5251414020454d8a900515a49119c56019128411341f1814435e00100100211028221408140221d00080f52408c001c908065ad021240340b7260670750fc08405b8b91152031d8b004831230280586141a7b99500bc0120899201a9a19a2044a3a24571411858633c44101c0c00100241609c182101000e22f49ebb45cd047380157fc83277030818100816082620304446018ce411bb38024ba2e2947b245490243404003c544fc4101c04017434b3410302e5c74d65f1a23f8b12010d0c64cf980c4b9039a3ea4b4f8421140b83a89909d0748400203612f411032e2f5eb741601040192801021f2a0cb120745f80300083211510b2f615d0be9798320f467865bc101406aa120021875a00020010c36143007a12322c4b6dd27786f23063184114970041a120048526000d572a86ff4490c34302f08931420b224466e137f8154c7c48d7149e93c593c8a9504db868f238c0c98ce737f7f7a06bce5688a7803d0336243a1380504a161e61104026a0043600440cdcaeb445750088324000100bbf203dfef5ebb8f50bbb0100224c015601a1e050100a588040025021ea0d45d30481cbe9294f04c7c2dc0a78e7d247e222d,0xc0180c0a8ca300008000fb7040e288801046984028320f410044008043141810019400002c881a6c00d81402054200402846881081022ee623220ac4000560454540054c100e4a018641a0000072c8b28410563329d0892509000000003081000e8000b84c6042a40242481c41188c22e422214b049c833a4000842c01208044025498c0084727500905153c002824134005301640004890600003622c7b72203004209403006a06a384c051638534600fa43308ce04040bd4b059000501825406805904e71000267187d712724e3d48848404a00038c8e004818dd008ec0080f042243004010100270050341139a1003e860e84a078230081080804a02180402041a253a100040c401300040d982000005182280040c0642401110022582040a140900080c000020800005240042141800027130402000043a0034910444e1001052440000240100387a455400011509042141800018011c0744c1169b18e88b11542880d123189e7a0001440120424164da201405ab51033c008000a80de803b092c48820a2008620980b67c80209501085ea400840040010400681770446e06034c4d0067424144c10864f482201a890510000500f8011c3ba72615d82e147e150801c15a381031ca3123afe080520a495889400e144160448648bd001041a420b2060200040c0042003039745b830929166a41651e0084c200001001200091a10412008e2810080801292001040158280220108719014b0b00308c0541002000b041c0208c00e808007f00b61113821401a0110b053000002401000e00e002140040401a8000002244408110049504200049000510802803001368802941401020c01010804b03e04210f0804120c040800801e004000082040402010000003340b34b10c08021008177000114800a608060712a02482108462812100b08450000004409081a283152000210f706141d1004000418024242010838c008a0c01000420004001a14189800029000f42704801080d002414248120c0009c2500060e0c1417300104000528a1280000a044680e285850012410cc064250460000600700147421922284880c000991204b0001a00808f180400401648405448240844800009868020108114004212880001182c00808000a0aa36004c30080832402450a0008a64006164212120060a800500180010185808ae00a1000a0200006240008010070820ba648b9830000400908e080850c8c21204260203ef7020851432073b0aa18080010d661346285085c00b38690a9cd93c0a9096d8164d3100253b4e441125487fbda0281a48104e13588bf7f702b5e461ef9da0002d200079658907419a5a08c000813f08a0401ba0061365d81980bd708fbf03267b7a1ecff13a1e944902314804d7d8209807cebff7d07934135a684400c7052414a43a80,0xae997f7e31dc0d756a6148b8a1c96ce2f206abff56df6ca8ebbfd1e18c8ffc54a60bd5fa237e5827146e96c22b1ef99c120432b6c4c8301453d83cb2df80e9a1095b6352ef0b7b2318842b7d3027a4e61aaefe0276b069af5ffb7f7fde214adf937af1795da1dd281bdb5e2a66147d5158998f8fe5d38c7dedc39db7adb4dbab133610bf63c88aacace8883fb41074d66e2550fdcec23c78f21351d7321bd7bc2a545abc0ab156f1e993498dc4acadef151d84691553cb6294e9a28fafe71a9ddf5a7ca38bfaed6bf5c7e4995d02b5b1debe91e92ae37a1fb525203f751dd7f5fbddb55f9f6ebad49f386cb8e26086e0059f07a5c070e9a2be1d7bf4fd73630371455240c2baac12fcd55b9e363cffd017e3d93b260bf71c4dcc839cc07ddbc487601ef3b0f7bc4b17d7f8f1eabcc9a535fd8ec5b7dfe7f3c1bfc93e722fb5d6abaf3fddafdffffbc6cd09afa3f1afc0f6d2fe5a2861fac3cd84b6494463166ce687d7fe2edca564048dfc83e9c33f3fdd17fb78fa108e2d02627bd4d7b295a4c8c11130c67517788946e4822158f6a9f79226af75bfffdfef2eb06ead15ed57992d1b2dff2fc3c90a5e65d2305c20028327d9dcc6b47f2ee1f429075f17816276fe99f7f030f136f086e64308f6f8b468bfde61c1a02921bda199f54e36eff6e534789cb07d5f1423df5d2a40ba00c5a80a81d2ef8e5fa3afcf5c206aae891425feaabf33147c6a771bb408beacb98a5c77dc7a148e49820f4878842fa9cefcfed0bac0fce6a7b5fdbffc1ef49eec41880f84ef4f3f25feff15872b3f7ff1bb14bfeadd8e5ddf229478bd10a73f1ebfc7f4b25d64fa998b37cffacc73bd39cc7b29365d52169fef7da70e4ff7dfe5f7cb7f9e2fff770041e76ffbbeffcff57ae01becf74a19af68aaf7dff39a45476c896c6044c2d9ce1dd955a2cc9a18464a3f22797d404c9a5a76e45fbb984ca782bae4a38cffbbaff2dbbd4fd5a5cd67a1e69ffef2ff1eef1e8a76fbae236c90b70596eee16573d7097ff1cbed813b90fb59a444e83df46417fec65bee774becfaffc3dbb0b3e7f3e9e68acb88a4ecfd1a3fb28e2dc5407cad34a29370b06272b06446167405b258fb0942433db6ff2f8973f6cfc96c04fb0ec7e6bf3a8e9faf1fe2cf7df030b5539f990f401fc5f72087603861415a4769706a45b8fd2f9141feae1853e3fb087c55fdd83fe55edebdfe5d6bcdc3ff8d7cac312c8998d03ecb605a1a5cd9f37a9bfdf3a8d5f908fb081c3c70894a5e9df49fa801060303eaa200e520a9414e38443052af32471729c5d5b67812fe81083f9404bd76527f62de483fc1e8ffbfb4698198ef9e501dfbf9feb3bba34751bbdaffb789bfff6ff440c6c2c0a8340704f4c6fafc1c0b3eb1e45e17afefe543fdf77dbfdc4c32ffaceb3eb6d2fe906b311f27f187183c85b01d2],
[0x404808ac0478a324223f55018b1b1482e026842787130b068336a7d39e939b1fa62adff0163f721fa42b7c52a95b793c339774820f8d359841d9529211e99b28848b8133535cc9271820bf0570c271961e02c4cca68841831d9b5f713c3188dd16995055a00c041418804ec2f7b42d5b70d93e4be48c0814aab7408755e4c3616406863521884d4a0529c416053c0a0513806227089a5ac0ffc26213380cd59010a1ac0982c146b1819778c9cda0b1707d9942ca16438762d0ec50ab924003bb20329eebae8bfd8ac903d58ea6324091104018ec801c44582394beea021ea2a4fb97791bed3679c247ca20ec8090140084d104a2010026aa4b0b40833c024288c950d84126c13213808cd090a2260e403ec7dbb10812992a189e540a30fc92d701742631bab105c137d6da097ad44da31b600e45878fa373f1bf446e7002c8ccce216e249ecb2a5b568922a1c1e360d0e602ee4a6be158d9c80222dff5a408382a240369120c96225a5df8a065b6387a3b2e8d68f810a8a1024400d4939083484a0035125252700730462618b4d976a0225205fae2329a4a6c8fb04e983009b68b091826b550c0c7ac48301c5180f246146cd69d96f31ce24a4c2290a0085c98880369e3681c014a032121c200e2d0a8a39a420020a9a40077e796c5ec20432b95b4ea82688885030e9a468db31fe7ffdc5d7e77268c00bb90155fe0008961a2c12514de845416c6718ce50664be9851ddebcc56540e0d124fc9ed232391a6aaf1503dc4ebd56305a49dd0151d0b614716888088490b2c9fca7fcf494b9ff59f7e59038025674c505260700226aad34c0556a0952d8d02623ecbc0542cbb4b285886e2200c05214c813a12a00451c96fdcf69164815658cee41b58d392bc5c43d15c1310b0dd28899880bb22782628c202990426ce420a5a350c621105001024e343f7d3b7ab322024441dde0636c87e69f2003dc1047547938830b60677e14344424af121400084cb8983bc020a211245d10228281ad1f3fb3ca038018cc1e8c470a007c3da19150000470a6349208ab9630400063c5a9982010a888a58e6b01290b024c161c14438426d68512843ff2490801614262227fec53ab9e3324c90492443c098e2a571082f1e6319e88d323d8000002800b978280664922e293ebecd8251a192c30800958a4722486aac001100040c0100861a0012000a42000185f8842001021e0311002084014bc00403044580220484420209404882db446431c200f08028700002000ec17760001183129044e00240200f1069cc8044401d90cb830d977254a0480242808480200104441a1000100a804220000000000036024410440b800411a8001208048400c2140022b8a1190123020102a394810800a044100010340040000003098001501001cba82060802f26410a605758b080002,0xca8940ac24f8a22e62bf5520993e4c96e936942faf13ed369b36b1cdfc1ffb9fb66bd7aa737f7027f45b961e281b39dc7b17789646cd3509d3dd7ca6d3c8cb288cbb4053425d2b0710052f1fb026d1e6baac7682162c45892dba7ff11e31d8ed921b1175ec050d205b8b0ee272a67d1b55c90c8be1da0437a8a7508745b5e3692766263563cccf6849ca4c378d1c601fff854cf7dedb34c0fe027213ba7fd5b40458fb040b7856f1a9d76d854ca1a5227d5d6cc91472cf62d0ede02dba601399ff1bfcebffaacdffdcc7f51fe526f5deea501828bf946ee16190bc2a062cc2e5fbd37596cd3571d357cb806ca2817c0486d105a680dce26a3e195de03d52630e5a705fc726923118d0d65db3b72efe0bafe3d7b1060a97a27d9dde0aabfeb2c68d62c635fab1044117d2da297ac44da1f1e12e45b78fe373f5ff453ef327f5dcee276e348fdf7d5756c8a1afd4f125e0a603fe4afe6178d9fdbdbe5fd5a00868228712e8188cf0675e4fca97ef833f7ffd5fedf9fa1088b943742bdd93908198dcc15d30ea7298162046c582a5b972ae9e9036c831bfffea6f0ea37ebd344dfe896d15279f74814e2d309c6e51019000bce5adf9c6b51c22c1fca71d5d46c152f6fecff77024f6321083a70608e2d0a46abddb21c1b1f0063d6190c7fcc00ebec5a47e8de16ce50304be4303931fe674885966be068e63ba1c4f4c20999b75e6a13416fec45e4fe361a8f527649d9e19dcebcdda548e3b360fc83911239987bff0543dc4e2d5c347a49dd4153d0be545460a84bd6b7b25e534e260e746f835a0fb7f797fcf3a917ff773fc840da76d72fa8992b82771fa526cafb878352159ee85eb44e39c45deafffccd80f72de043486bc104b7e0e3b1d16fcc5d938e21d14bd5f8f6cf6cc5e60b20757f0d2076aeec72da4fe2fac2cf7fd7c61bb0320d66c98f267e6e483ee7e0aa49249443eef7ccff264b1642dda65a0ef1c93bd7686f31acd956f124101c1f9af80a2e79cb316cc57343fcfdc24723ce936e67a374fbb9cb51fe9bffe081fffc68de43759ecb17cc41f3095fb11700ca813421bfc1c082f1204274c809164f6b03f9b200fa04f0bc3cc57b0ba23ecf7b75dffedd7231b51f7dfc8fda55ec3de53bf72f17ca4ac1dd7d357ce710a8fad8584ab8ba84e21aad7440878cf69707acff6be0efaefedfbf953e3ffdeec2efe7bffef9c5ebdbff4ef6dd3a68e22b93828899d7cfeca693b46deefb7fedbfdfbe855fbdf1f0d2ddafdf7fcfe5df4dfbb97dffc67e0100361b8afe12c7a443856affcc7c645da6c5ff31769fb5cefd833a3e58cdf62fdcd9f9ff87fbb9fe9e3baefbed91dfbffff7ffbe61f99bb9b57f5dfb7dbaff4c2c9de22bab15d01d7c4fbffbfb77fb1fcfe5fbfeff5337f7fc4efdd1473fb7cebff7faef6f0fbbf3b62fde7577815009d0,0x52c9c67011446eea73e20400ac1533cc27a160264747f6c8ee3beec69cd1218dfae2ed7f31ab2dc67110e04c02c17d9042b1723020e0f126e33c82c105dbc2bada0cb6d526e28395550c06d673025d624b345a61b5a17c9ad449edff15e51ccce976db15375149c083cd05e0be624e901b889898ba7018078a5b70c37ed64dbb68156b2bf214848cc5069351a253d55511193d04f08db10f8ba1fd195321bdd900e4521b20a004ed0699363c540a03dbb0579f86095a2c602b0f9c61a87c74a9148560aa19ffa4d7dd66ea409900194b048ae902a92f3daa6f521221de5bd95ebfb9998729f6860409bd75e1e4f6e82f147bf06b3513539321a3840d6dcb642cb7a4e5d208a2cbc7cedd51085723d1fa402dbf137449e9714e8cc41acca7cdbf51762de39f5f7e64bdfd7f8f0ffadc9bd557d8ecde7dfa777c1afc23e3186214eceeb3269afcfa9f3c6464da5a4e1b538b2d0ae1a6e615ac3dd44a2c96cf35734ec60a6fe6574852d00cdcea834e172235f54ad72ed1d9c60264e56d477b70c2cd98c1310467d97e0c9ce040e6439f3f052b82e8d28328f5ffc2ea0dee535ed571dad5026d7270200621605e2292030a08b0300094026330ec1f418115f33a5466050c8fff4a880801c8a02850cfff9900005ed00081018e71539d9fe0f06e670f5adcc91d119df67e9db59a2408a40ec6c0e8192db8fd6b27fcd640000ede1a0814ebcffb714a6da677bd54c7c2cb8825c75dcf6308e4f828f48288423a18ef9fed47bc0f0f787b77d3fd427d49e68451e0d80c10d3f278101e03051226810000a998004009a205040880700891088914221005041520bc10809804052005224218145a98ca524a0bd4d14ef01043080218946001e211804096063a02103883020c068a700c8c1a044602459404365818c58c00106a004d0160fa494bc4020b1140d0ea660508082d2004060a04824981042c371029780a160204241ceda120299502520ce3ddf60145068606d4020a008108050053906ee8ca149e1909010888144440dd46a4908000418a0208223614600aaa03448b52228ac06450e04000224220aaa0c80196a848ca08bc005a00059245aa321907b74f0947c6cd44402000a400001898306cc01921e6a14084081c082e8a000cc4202d10c000548de0540886fa0409844480803c85410a80a000241000201010014b1e18c100a20800143d584a801121e002861ad4b8018c06000882400b108086320422028b808060f20a5a88b0202e800000280004002800202142180002a0808080000a001110908013a370960612237961408135021a0c0004c8568703f34c0409cca0102100031949c80315243a0d9000001b0aa40000002408101048200d400fef3d1b3b6a1e65e53a1e95c20a354390d5e2000852ceb3e362a9220a101220404001d14351d488,0x546773f57218f4dd854d088f372acc37c90003fd8c9ec83b87888598633ec622018d50805ed0c8d58e3548ab587c826e950885ff081c2cae3e827d38ca85590842344ac2c9df316f24be1d2788fd326d309f911d468d3ac266b25800ea06235320966ac2a117a933fe77920f9189b90da8b16a3500a31cc495f407c08a803389fd0b851ca5a34a7b49586f34c58c1b5ccc05287983020663345cd8d88c824084851bec67ff5d91901c0400e288745c8890226911fa29d19f063122c343da75c6aa0cd250a0055b08003a802a041d52b69b7b3e1876d6bb0558ee500f79381371e004cc6e9525f8f3de83cb6a3cd7feef5d16e1305becbd69121678014c2859c65a1af02737cbf8fe60d2bcf3c45d101fdec2c260edae5683c9262a7f545014522329d11ce074efb9ec8292259853b825ea492a01858700404045012404c911eb231cc8dcd703054a8a0b7c65a731edace51d3116411822122227b1c2003574344c058e517e57a63c820a2341fd856cddca0a9508917ed37dae4894d29e0651b55057c2a45358d2f72e9a9e9f4d2c4855fad6f19774c4010a010105b804acab00986c263d9600bd9efd76eb8909cadcefe676effd2b7d14e79380adfaea02c3ab59faf340804d41f7eef5cf511851d2d5fdb2a364bfd092bf9e21e4930a37fa98d281b136e1ed72278f3611c7d4f709f013363894879719c05c3823862f3769c5264fb8b017a2ba81596d728e98bc307e801103100e8202079800645f71c2a49420f80c20f1d2804f01962282a80940a02c8b5667ee444827eff1f1fae7d97efffd1e67ffba9c5eeafb5dbfbefe4ff362fbdbab2654eacf1bce7f63e1be6ef85dbee3cb35e73fa9b4f00b3cb00f7fbef7beb74fd7fe1de67fbf39f9c529ef9272fde8ff68a7e37b71fdff5488fbf64997f7be77ffaf906332feb739d6debf7ef5feffef0518f6b7f594cf1bf9fc631db06be2d3c8cbf3a6f56dbdfae3471a5f5fd66aefadd553cdebf8fee67df9abe9ed4d58db4efeae6fb19535eff0feb27fe733bbb7be22a85b6f1eff8c75b4ffdd71ebb97e1d7aba7cedff701393fd13be6f7d9f9fbd9337eee9f7b7e5314b52a47ff76fb17a0970c048a0b6a81133bbbfdbfd1bffffe366cf83ffa48a1896ff77f7fec7d3bdff639b1651e93a0fc97777abb73a8ac7f67b917fc7037a9cf97f5effdbeffddfcfe7fe8cf1ff7efe5bcbfbc7c226957fefd817fd7d993467de73ebbe8f7fbff5efff6acdfb0dbf543d739f28f7f577cc76d87f7fdfd4fffbc7d6ab7a1a7d97fa704726c3746c658decb64f73d65c814891eff984a25fffedfdedf3fcdb31a948f84a92fa72625ffff6fffce6963675ee84e5a62ff75fe0f75bbfec7df9eed47dbffef2b4505046e0c495e1ba0ac5e06a9d7dcab64f281f5f75ed010c149450cde4afe59fffbefe2ed882d75a],
[0xfd186c0adeebaf302d11fb7274e004b018c79840ba3207747044103942321872b09b40a131ccda698af81eb1355e9263bbdf3d50d73b666f276135fe8a25f865efc9056cd12a4001e445e428240eedbfb69df68b03d2c964a9960208021fe831140860386eed86957a70781d518c186fe402064e442ae33a50a2c93884092044967c1e700c4d315037b157da5c34e0b233f3f2266c61d89874c24b26a0e862a6775b2ad0e4cf7b96bbe2cba363c1a8204f8e56f9148f84d4c6c17ddf15018a52e37a1d544742192f73a7d73d72e3bde80c0400e16028c8fe04adadde28cc2420b0466452d60165da264cf33e3bd9e141bfa60e84039447609f5633b6b23bcb94a9c9aaf6924c5526f1330e853d84be064380c2884a9840863b43376433c80000af49ee1084f0843b0e828072f0543141a6a005128502058843a102f91436df9a85052c8161000420839fb57544d1f15eb4c2640c14798801c17c6c536921ce9cb13c73981d9a93adf5f10334051364a5964fa221c170f70c53c28a400284debc2b38f84aa906ae00f70981217dda2095010eac9409b8d748053c114b17d2e46e0e4b408020c74e5d3cc59f66dd9f2c3e79c7dd7d5dfdb8cf04c3922e1fda8f9dfc9b7a11c1db790490a1b236a7301032cb79da3942cf976c66c4e6683e12100930ad9370feb66806b5404a712bb55651291f07ea51631c15dcc323ba3004162afaa20524084c10bb400e073164190401da3820289c3109241f0b1876bd0563006010b05370211d00e80c007f12b6195be27c21c2dd2305b5fdaf7eb7849f7ef9d7f4003800def7dd0526434797faa5b5e4756a59db5d90e66be56018524fbfd3c49b66fe1bda985fcbe2e331f0c55d16ffcfef1f49fd6c828ec1b5856f2bc56c2d1fc0b34d1df685cb98a9b2add9fd8f6870bb967ce71dfde359e7e9163ced2e4f34277dbfc9fb9a1a5563d9a3dbe286f69f2584ec141e56fb7a99d974c37eb4b5d634ff321c22144ca89979d7e088d573cc34f393d42dd15779fa0d8119cc1606cb4a41597b18b1f100f6f8ef3c9c3abfd6b3e2b527c4bfb8bdececc2a586540fad78416ede15234b5832def5bfdf2bf2dc3ed5d3cf3af47ee554e956776efddf576cbc80b51a7c02c1540d418c8ddb23fa7d45029431f98296344932fa9adaeecd752870a87620b92ca5332c06aac005100a24f0181838ae016100ae1200083ad8489010072821bd641ff81438064178c6580030c8c412047400a3ef7827e71c23073b0a018080212dec177628519df63b2c5f0f9cd9bc7b969cf8074d315d2d3b7e6b793540fddda0281a48184c176087f7b702b5ec65efdda110090004796f8b8c51db7a58ca08a13f08a8401ba006137b8a11c41d7cbfff2f3f7b7a9e6fd17b1f954300b14984d7d8a09007cebbf7d93b361b40eb4610c70524ad24f7ad,0x902651057218b405050d008ff72c0533d85083999108013240c401dac322c62e100b50a05a18c0040b2d0823f028da2f95088d4f098c08895c833f1982421a2202124802c8013a6820763c2188d5218c30c72134f004024003b40000ea2602121ac040aaa00f603278309d131890254b0261630640b7044035854b03852c3000150e04b005aa4f23001c6200479e2e099d3403b8630346e0d41d4880c4851084a49e96347c556390190000b60074cd41402637132899c15d02b127eb76838104cc88d2700512490840280022041d42bc62e1d23037c002043524002e27a00221004400e20000587bd1429d8329e156c141000b116fe182f410167860020ad98e40ea125d564924220200ac7380cc9003fb9240e0c8eb966e0d023881110012019289529c603085bb44828078d05011242a08800080800000004109240cc100eb0410409845014970400800a0a020f0ad70123116491922320002250a02104a5101a284801000b2a1020220033da168d9c8261500a12e4225ac19b1d2904021371156c2845098820104021c2d81e84000bc5683300040010b000504d0008ea1008d6c2ebc906089e7a91009103940fef5444ac8ff687946d64f380558ea2ff16b03a4a3300804f19fcf6fce5d88d09044fdb283a4bfd0863dee606008211980c4d5000134ccec6f83f580000840430c72a57e408098200281420020862f34038122ea0112009a9891c80042a8193c3676601020325c80034f9101606731c0241010105800b040a000600402b0840600202d070663ee0408024240088f2541021e4df26ec5de480a2229455f06156a784a0a0c692102c22922d35863f0ea4350be906fcd9745ef2fa1f82d02ce0f2da1eb0b2b77bdb60a721ab0ebcc2301df47749928b94116f0a0693831de4dc3716947a74be3fe91ee219a5f9d63e7a56f7efcac8f3e9440e3322dfb1a152292571db858a6d3bc07ce84ad0ac9d6c78ed1e0cf7a3dc906da80100bab9360c93833e9014240c23a040010884904e0204402b6033726b33f3e885f671eef915712fefd75438bc615789a30852554537f40339054583585141921fa497b968d37c2c9b054400cd251c184bdc99030a8751289b716d5bbeefffbe2e5933e3d4e184433f766c04ed853a16b4e057ca196048d2209f5d30c74916c53117fa6534a8edb79541fcee1e5ffcfba868641c5c2fe5dc1fbcb80b69d6efede3fdc4765f767ac3bebbe0d61a7dcaf372acdfb1bbf5452439f7de19ca0271c727ffbffc990603196fbdfdb3437973a7b5fff75be6324f3aaae084864f987e0589c807d8b56d037edb1e0873c4808f808029994535cf76afff88688b073bb0025a26573da84751fbff7dd0bf59a17ca1ee080f04054c28085e0303a44e06b1e77ea3ddf2a24db7da80108000c02dbf5f58fd9af59fb8a9683cd58,0x90a1c3847044eef7632a0480fd11f84f7ed9e70b52c131a229f76f3f38cda185ee60ff5e1973e511f40ca2ceeab5e79fc7b9fb832978d999941fc928759889928a3eb2112db4bcb27bcc37f7f77c36c963e629501e29449970d9b5ff33c71c9df1bedbefb313896b458f8bf2b673c2d711fcb9a3bbe448c1aeae3404715ace301582e207521acbaee44aaa6563e9e3ec042c05f0109cf30fcfa0745917148dd929ca8567a328f6e9591937a89c4e4e9a007ba8a6c3fa3a3f3bbf8048deffa3afb807a2cbbcedbed18c7828ca8c3c421573782d3afa87b50b5a525202f191f9fe0ff9d12fbbfefe8c18ffab4aedc64a7f4079fa6bc560200e64ba9e485fcee465dc564f8d413d7f7bbc4c457bd2fb51fff43e3d57118c299ccab8fcc98c87db7cc0b67ceb3f1f7ffeb7fd7fd55ffbdf9a7df7bae5fa7cfa77bc5ffd22ef5020cdf8fad2bedbeebbcffc685aaab97e26ae1e22baf4afe757fc3f8397a4944e5a324f210cf7c201fcd31a0ddfa93fe8b3d3e9925ddebf8b4a962035e1ed6d3b001694b1c11125ad8f811d646edf0387976a66f3f15bae2729b7a6ccfb55e8a10291edd891afff180c4d5a3e828311383114a28e4f8bdb6f03fef0a46c4d8a2e8188808036fe3ea1367ba012cfc5880f7d480406a7721cb1ef1f031239b641de45b21a5b6cce3191907b043fb5449243a18e52a8b995a29ce2ea3b395dfbc9dc955f0df6505deecbd07d3f938e7ad75adff865c6befd318ef3b225f59fa142fa1aef8f471bbc8fdfd0ff1263ffb0f14ea6047cec983d86dcf2cbfeefd2f8f8f1ff1bf94bffffb5457cc7f7d56b086bc6e36adbdfefa6767aee0517f4bb95aa8ab49cacc413b96c2b75b5f43abfe4056f9c3fbea75d2bfe17e7f55f6cf9db393ce5d56eecbc48b05f1702a8aa8880b5a3426c86065ca98f1442a78cdea054a006004282b927fd3b10854553f69dfff4341169bae2327bdd9fc3fd3dfce405432ed69b57e9edbdc8900005faa324bacc6996218efb83336e29fd1635b70973e7f61aaff923bdbd828ce68996b81d30b4fdb2b5bb98be1100faf528fbe40198ec9aefeb81690a02219e041447232b3b339b6cab0af14681fee4ffbbff9f43a3beaba0cd243ad57c165c9edc0d1ceff67d8d46d9f20582aaff65451344e86db78ec2fe0cacd005ca97269896ee48cede8ce9b57fdeff851acfeda6e551ff5efff1c9efffdd1fde4d2ffedf0a44f61761c7f7fae62b7875e78b373daddb98c15c5281d626cbc458c76c4c5fcdfab39bec885754bde0e0e685d85b7dfff5fb69076b3aecfbdac48919c68087025e9fd765a5ee21e883704848fd4a1b9f94735afd9cffbb869874303424a1e17ff7dcc4f756bf538efa351e632421e203c040ecd98480812014c1e06a3cb546bfeb2a054723b83040002e86d91de918b03f397053ddd2cc52,0x280a00b8117000ad2e6f5590abb6278262268d268f93880493378049de339db5b6fadfa042b37227460b4401a8931b0502042c020409350001ce010c71c11b01040b0a1f601c0941300039053000110592104c00060b659106dedf7ddc034ecc1209505580c44403d8800ed27aa5298bd1d92c4fe0a80014a08781cf452ee354a4c6473521084d08200c40124551000511a0e42708d21041b20ae25bb12cd7d863002980460847b0019740a148a921667d5961d0164a8603d4ee581892404395209399e9ba8a5d0eec03d70ebc324a9800401868010444086350bcc8022c88f4fb935192cd303666430100480090100094d104aa2821243b8ade42801c03da004ad15502ca002110c0c49080a2661e0006c7d3bde003f10208bc306bb3fc9ae621f02771b8b9045117fad8007ac44da111650ec5a78fa3f3f1ef4c2e308ac064ce21f6208fcb2a535608a0a190ed6002a600ee1a29e1d8d9e81b2a7fd5a01828240402691204d2225a0dc88c25953062394e8fe1e8108a25024002d413d09200580017104212180620460600a41972a50a5004d824328b4fac2ea04e903b09b609091024955800002c20480ce05c42043008220801215002604ca2120000402080001ce360000644e311000601e2d8b8b190404024a18606d5f594c7cc50022a8d24e990620a858b949a42109b8fe3569938663706ae02be104d4402629a2d405195309e4054144761888462a61c9811ddedcc52b0cf49530fc82d623393c6bbf1547cc7e3c46347e4ddd0141d0b614100088082898b2480010a5055128814002a5910220130228d23aa42f740006140180900b00205623e4009c241524420229297402a2c0400008100c0008100300415802d0000881234194065c54403aa3c2d142308b80e9934555013200562b8110e0a1517273411821225f915c99e1097440c002809d044a0c80480447a06447055d49c71020610042052938a5e52900201602020466a70804589b47110e021238050d8ce8abc2a7e28267c23aa041b88a5002009835b86040108800020102080026004832410bc004126c641264003e284602aac4001a4d9c3140c0c0041104b523091828024042014a134aa81004006200110009aa0000d383b1eab072b9200d3b08605c8080828348484a600504720016f852e30ca0a00100206030960aa0310e000000556940a0223c0000200010070002011020e0e2108a08005b4800101615882244484020008408082dbe014014205f68428100040118659bc640aa000809804806042000804494e80c4441a284b8705017a76a0683342818c80200184045a1000100b002222002089000036034c50441b88001100425600000400820900221a815841030101002224410010a0480000183002c8000001304001500001cb380060002722400e6057500580008]
]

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
    (rawBigPlanes.map fun lv => extractMask13 lv 0) = [7,56,100,448,1154,1537,2058,2624,4129,4624,0] := by
  decide +kernel

theorem lane0_activeFamily_eq_extracted_row :
    slotLineActiveFamily rawBigPlanes 0 =
      (((rawBigPlanes.map fun lv => extractMask13 lv 0).filter fun m => m ≠ 0).toFinset.image (decode 13)) := by
  rw [slotLineActiveFamily_eq_nonzeroLaneMasks_image_decode]
  rw [laneMasksOfPlanes_eq_extract]

theorem lane0_activeFamily_eq_row0_pure :
    slotLineActiveFamily rawBigPlanes 0 =
      ([7,56,100,448,1154,1537,2058,2624,4129,4624].toFinset.image (decode 13)) := by
  rw [lane0_activeFamily_eq_extracted_row]
  rw [lane0_extract_eq]
  rfl


end CycRawPlaneW
