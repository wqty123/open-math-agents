-- GENERATED COLORING LEAF; do not edit constants by hand
-- manifest.kind: erdos19-cyclic-coloring-leaf-v1
-- manifest.width: 6144
-- manifest.ordinals_sha256: 91b83b212c2d6aba7a362026a403ef4a9742c7b6aa76dff2368173d30bc19f6d
-- manifest.target_rows_sha256: 81f8cf938434b6634ce161a232113b8c78834463eed4d213c01170f175bacc24
-- manifest.ranked_certificates_sha256: d32ad2013ab01be65db0a86bc1b788418f8a06960aa8af348b9c07e5057dbc96
-- manifest.ranked_perms_sha256: dd977646b3f06f389ca8bc8ff501cb1a64af32467d61e3f845d9310675cf9733
-- manifest.first_ordinal: 4571410
-- manifest.last_ordinal: 5357323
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
[0x480c3333e030000000000f00074a59082ede000000001600000000100000000000000000000002301aef400108840001e7b325c007e0200e082039a197800066087bf7cff80c6c4a19c8000140380f000066c006007fe037000d80262c0104684007db850000a000281eda27c2f30380c0d807fff8ae7c07efe2804c04e0c257104e0697800020c4bbfd027800015f9197e00f7bffb00012bc90686ea83ff8d087fe02f7ef5af07000003b0078001f0002004c04b02d2282a23c00003c0fe0f07802863f0181c4079f800000a157a039a36c4e503f00b80010c174b88f6103fc6edf81cc0000000001fc0000fe001fbdf798b60600010070060f000000000016383fe201fef8ff403c7461250007fe007fb0003ff2000000079f07f3e00000fe1050f0824f03c8c7830005f382243600038fede7ff7e40005c000830000e7f800008005e1f06679daf862f483ec0040000167cf802008080803ff810e00fc5080000000000c30008f23e3e1c00ef81e041f007c01420020800037014300079af71686bd00001c00000597815f0047e8401800bf15bfffc01400364a211ffffffc00002ffff803c9060780382041e003fafc8000000601e605fb13bec02eff800002d017c258bfc20ffc004f94a73f0380e8000000000001000180c2c0380590fc0cc0e03e581000887fbe33ff8c38016be907f986141e7fb81c3c63c2df0210233c0c060f038e4757d83e3fec1c0000b4000004d2f104203ff80027e18afbff0000061000000066c0400600f183cff182003fe045897058411820a0c800000080cfe000b4570021d7803f0ec8012d1e5814ab87fc68000000037c67f9ccdcc8814e80c1020f849cdb1df43f31f47f004fff81b7780fcf3d79e000003c0027d082204dee7fd07fffffd8001800c30e7f72541eb000004000000005e00e06003c060b4f03f87bff8dfc037f007f86c13071e6e0008004050000c8f08000000322402012c000000073e2811612b63eb91781f7f8000000f415c30cc7e8980bf810260b40210df1f20800000001de1f0c0008224780031c2c201307f80000000071,0x30004884010003c0018030ebf8000007d00000180001005019453629000c03f5304f84b157601000c4108046f11813aa180c1a09f802003000018000200417801684083000839001400337623fc01000020000400180138003020e008030bb018328201830180061830024481d00181000038800041081f800003012431f0da80001b8001effc02900000d87ffbe20006801000400434164006f000006000728680034001000010330a20431000000fbfcaea01a01000138000030d0c0300a0200c178407208008060000429182857c65c9331a00058000587040200100e5c0390200000608038008001860000080040002009f9f840778ef97020c27fd690e805c01dfe01010086c08006c00138001d000180000c001c078060000c1ff05601860f030d30fc24187c19e00008c3c9001010020800018006a3fc41c08181800000174220000018625079d03401000207f8218001800d0d010040072f00702840b020280006181943004080c03310060a0602080fe200080084200003cfe100508497942c1b480002950681200df001780a083402240002340408000120000000013d7400007ec3688800001830200000500000c1ff998001000040000010008002002403da7403c3003f200204000000707fff9e080300c04047f3d0087ba0f00800b0841a0048c00804180003000060416f80600082000400100000020080058c0a050302811b82007000011800e65481005000100000ec002428000710000a5efd0650000f400003c0000000030087dd7c00d205207863e83d91f11f27c7003000106012800042803c020200cd220a60a4408000000006fe00000000000000000000289f00000000000000003801f8000000007f01042061d5f86c30f902000020001800f800000000000363000000003c0003aaf2a818293d20040201c00201080fc020000000088000100593ec60e11001204000800d0070200001200000018000802025c001118606841000000720005840e610800043000000440022810308fd8c2060000000076800000000000002800000000006000057eb3dfbf06,0xf87f380481ecffc3ffe79001400b5a6f00121ffe7fffee9afe6bac9c6fff3fc0acfb07b4ea89fedcf21003fb80663ec540040c004001dc301f7de465e487be819e1000000077003b4a634c89c8007e0fffd993fb810000c48fcf071d953ce40963cd00462cfe75f9e54e10190200ce46f3f24700003410200101d4fa1b8003000efb0416861001f124402f0000040800c001ef080000cbe894300979151c000071001c90800a50e8ccf5dc0ce87ffe004015113e14ed2dc455dc3cf2f0380150d873c01808c763b78007ffbd6468008000000800fc0a747fa683a89476090a00001007e339f7fc7ff7e0279ff01f7e0020847400007be88010080df3d80296f004000000000060039000b981a000001e2804e7f0001ffe3f87800f800000fa90069a00c708000132000e61a0c751800ffec00100000803ff90003b60f7e70007fffe0bd81e0f9800000000083c03ff9f807c800067c8072187e0000c01f8012b74fde17fff92486b40c000123cc004015b80df03009dff5f77bdc8fe8001e86000a000003e4b63ffd6aa006ca020b8003f477c00c800001cabbf49b58c60000003ec28900000100071787fc65cbc1ffc00037ff3e0006619ea04e8413fd00077ffdd2da800000001c0000db04b18c0fc781000061f7fcff2fbfa00003f404060037334178007eb737200004c0043c7f89000000079e3c18007e2c39c3d00f5ef840353a9c0d460008820c1c00263f19a03effafb2c0ef3d10005bd581e0404005a10298affff0b993f83f9ff0e7c0006002800129a24882180640640260d838f7c301ef94a80ffda007c00d117f200c101e1107000023815000c8098063323377eb17f3c74007b6324e20bc0ce0800e030007e48800020808002a07900f0480f7dddb210002000000027ffe7c90cf1808da8214fc550957e7c08000981d9e3c3d9e4300000040072037480fe8020000980081fed7bfbf2fc0f300d7fffedfcddbfc7ed37fdfda38c0c66898508c146e80c08027bf19e03ea38c3381763b405c7c9c4300630080df7ffff897e21e0f3fff7dd907ffce3d3df8cf802814c204088,0x9000c09c011041c00080070401025e003c1e06080b5cae1206a27840a99e8f953c4f84bdefffedc84010008070041000c0044a4001e0010608e081a1b2a408269874f7cf08040c6a508803007ec811004000cc021000e083630213960c300068c0005b8c1018202095e721c030130090c5dd82078c2781fa1000f04648641002008038001ff3dc03071c008ffe41f8040821008070400842000f01800e04040087a02088335a807330a23c303a1103750ee8a802110040380000b0000e01a200044005cc300008002001000039c80180000781bfc0181800184078388a7f001fb00084cc6080181081fd8600fe881fc431a779ebd8007d910221a0c0070010044040600c090700820c8000c100380604300080000e060c07800307f07ff006079e0033070709e408000020848a02468081909000ff8c03f90ffc405080888480100720021f0a0a6011180c1004c00207feb4803982010118001ff70760040900f1002000061818411042024410714002003000c0000564da03dcf0201fe11011869594300100401200409810f0604000020600f003fffc8044087cb2110fff69c00032bfff8041827f87f08a178e083f2ffff0400019900003b139cc00100080b157040f5b807c03032f2116100077d8109fff9e880300400418079400faa61068303080e080024001fbe907f9018000860080a800c0219c88c442040030a007d4424121108a2b1e19f06010d8500840410010401000000c03a4a01e28bfa0f71e8484600100400c14c000030813002000007ec2a268fda7f9ff8bec8f0391000007ec601ab000488008700effda0020003a7088800000000e00007f84c08000170808103f380041001f43f30041e03800191b80000030c70255f86c0400110000201908020801c00001e000030003f010040303aaf2001800000614022041c024300e00010c18629004008307a7ec2003301807bfbe0001002820000000000010800c0000000002c64898508d000000200080000000415c33cc6c00040180000c000000001c02502000080003f00002000080000000000000002814c204089,0x63363202000000001080026b100104040000004a25000000100000000002000000000100010331bed400188008001384081840202220836190800054002116183000037786280a1404401001106ff8f8633b8001f010400008400a080440000f780010185c2000218ce3280c00b200000040800084401203d000811802d38c5204021400003185841231000080100605ef24b000c20800000060200380001000040008c003f800204410380001c00000006042000084115494f0091b0158dc328021100891000000600008033a81844f0004000e767e0808606800100024007dc7b0087710020000000ff01000009ce4082140041002044065800000000f801810200e00000001035e120000078804f401f00101000002004400c800839384073800050c203700940050001a4000f6c030007003180001003b2200520037c4000000000140000020223611a000000000804000c80f281824008088008244904001800100086b8620c0da8038207d5c240090005e0080000010001c00066060800030c0a499c452220202101003f8481802304d800010688010348e63000902e0081400000001080000b7400701000500000000100006a3c4880300202077f00080af0042180003c0082600003002002000001007c68320000480bf301000180034103010135b7a204021804407f8f080406179f10c2230001bc99124f417821bdaec06f54c06060039c21002002030016238f2e000820fc02000041001f00000001000000006020006544020ce640008780000101020804002000204828f83c881008414000100021826100041fc581c0803346800000f000060042103300000462438000003001800c000f3a00c02020001100014d302082000030e16e000000c63674778e2695fe1fb4ec750402244000fc550d5600000818000004003dc18b01cf0213a38c20300000004803414cc1e6f00001bfc00f91d81480e4820001000278091e30bd11a6008430000c00000c02000003020000001036615c5c7c104300635f80850b108870c3e00400600082000201201000000e00000000070,0xf27f908009ecfbe3fff7830fbd804a0e78121f9f7f00101edf95c87bf5661704ac3b07b4200000204a402bf7e07fb6ffe04081009fc1dc031c106765e481bf5c806080830c08391150e37b8fe8126e8003079004401e01e789cfd6869534fbb973f082472ee621ddf680000090d0cf44f3a2279f073d03a00c0420fb1a61bc2c52a5d854ca00c20e4a0a2dc6001b6060806000d348003d73deb70d01551c13bbe785f9f7740a5400ccd5982cc45eee08af11751f9ced79706489600ff600e483238957822cf76e7fc41f8ffff46045667bb087e003f00801f673981477480fda048230033180ee7cf7e0279000077e0320000040027be824eb9d8073ff8ffef0004181df31000003de04a1e1e0107817b800f600001e9f3f85ff8b8030007c0c0218c4c78a8341887f6bfda7b7459b970120c020800427c06e0000d8f7a510003aff0dfade0e19002ece5d086e13ff9f8014100c6700c0c007c2000e01ff012b60afe07ffe9e701068c30b013ec0c80083d8ff63ffa1a9325fc220fde201e89e8716a68c3f4b623a8dd9f47ce0e9f807b7c79dc0b2400027933f6800100c0000611ff4c00007f826d00780401e801e7c080000fbffee66f95c0064603fded00004ea0f100a05e03fcc0d05c88a5ec0807ed6000607780978dfbe7b0600c0459ee1700807c1e7ec8080c0014e002be0070716b1040602f1c40773a0162c1801e800a00101e80211481860c028c260ff5bcbee9cc30c1ff77d300595fe196404008e17b7a9ffeffbf93cb3f9ab8f5e01887df78013d5c9600500200541350b44607c3700395a00fffa207d60d900021e01a7e050f440023815600ffc980392b0cf7e87395ac4047b78a6e60b00cf0841f07dfc6e46efffe8208592807900b1e80f7dddb2001008030196a00004b108af808caba54000000a9e7e9b56088fddbbe021a44f030a4e044114fc80f7c0010109eb00001084040400cf04607eb7f1b7ddbec7fd187f6e1cf402811672b42146287c0807dfffffcbca3cc3383c99aa22383e3bcff9ca06378a4cf77873c1c0bbf9dff7927fdde9feffffff1d7eb3dfbf06,0xf83e3c20c02042c00186d110224a590bfec20618000112501b453639010400653c4984b3576012329d0280c6919c80084fbf3cb6843ffec8004018219364024e0e7917cf508825eb18c0450001010a0242660445ee2300916000ca220480ff69c021801830088261820a341e4220ff2000c60e02f09075fcffc2f0504224e2d511039a93010c002019a40c7ffe0803ff93a10004bff0091214e32feea20bfff18f9e6200875ad011020443104a11040480464208a12869f9b768802f824668f27ccbfe3351ffdc87ff87042908365e76186090403f40a7e08001181014715e43cd210104a7f1283081fc82ffff881f984258861427ff8240448a804013001013be6ebf8167fbffc623618640ffc198800cf19fffe0161407a7a147f03e0050d84a0953856a0a08f7894101007406758012e57df93f80800107fc41b00007fcfc501862721f147dbf422204ad283f2e03feb3ff4881f684ee0187f8309f83e4ff0521c8001041e10aa195d4983026b8684412004ff62566da800230603fe02242849797201100bfff6ae2210431240178a98608733fffffb50c0224a71940ff6b8c1802cffffefc7a287ff9102002183faffff0c1f0288e614cb97be3ff02ffffb3732130a0e28020ccd0802f5e7097c8607ffe9f807d609044484863f9054061a8fc9e84247fb5ffdffb202bfcc2ff9b429cfb17be1344c9095084a93c101f8020889442a23445292491814249b0020b011673c2110b8c611c428a1e4bafa708407d6310010f46042340200c122019582200061405057de7fdff9bdd9f27d6083072142b44400207f8021fb47f04d18a8d418851395c7ea90301f00784c4c0481788083823b849c590834ff3130461482fc909197ffc9241c7d7f06fc01a22a8270428d189b05200500c200301006035113de9fc550d560816da817320458202441300077827cc917013f095f8481342545e092aeaea407600a10d3273323fa4120124040024071c0020060221eb957b1f775a40e61dc35c70cc6060408c644490035d003fe400280007601de01b722f04455e052342d2073077d7eb39fbf76,0xf4fc1c59f7fdfbd3ffe7ee2efdd4ca7ec03adf9e7fffeedafe4bac9c6fefbff9ac3b67b4ca89fedcd62fd7f396e637ff793f3e57a7ac01dd3c187e6de6c9bfda080826000af77d8144737baffc03ef5fdbd99c803eecc6d6e9fff244df81100963f0e3c63cff77d9e411413e5f27c00dfff39f00d0f6f8a070fbd0fafa1db1d2afefe67fefef3c009024af18001f7a4f3b99ef0804fbff6edff9cf879fdd6c04610619dff58a5212efdfb84ed15ee89fb7fb9b9f35effb686eab77f0035d0974d83368048ae00237b9e78fbd6f6880081e79f21bfc0bf581f70bca7e7618ea1bc1002847b580ed7cf7e037d000077e06494b82803d800083fba257fbfecffefeffab7c0768efcff79178a189ffece677ff3be60ffe7e9ebf85846b804c1ffaf26b5a62cfa9035370876a63afc8af9827081706ff240577ff85803b64ffffe7803afef9dd1e0e3e7dd0149fb5ad5c0d5fc01467b177f7b0977ffc807dd207fdb004adfd7ffe28a6ef55feb6b67ccd97ab7ba6df9b009da99257ffdcf8ac01fd4057240285feeff400095049efbcedbfe875679f78cc000004af3fdd854281300046325f51000013d85d780026fdfb5e7c050000f3e0157719eb346841c00fdf8004c8cdecf5f157fdf332f7851eb9fe837938001607f829f6fbbb7b40c06fab29457cf6f795b804a00700058d4033d00648df36dc840ecbb32f6a97b56ec6fe07f9d776bbd5dc9bad2db6e7d73b7cffdf4fee98c3deee4b19c61bd758184504877bf829ceffef0b9fbd8bfdff3eddfe7bff00499ebfafa82180200642260d829f7cf8debd6a63ffc4d7fe8e04b80f3227512be77aaffffffff7dca39887b3f7fbfe8f7f7c7dcc7fe3eff7cb00cecfb9eb7d036f6e6800365bebc280f93ffe5d15ffaffd7eecd4de4ffae81c0c8728a9fcdcb83be03aaf2a9f7ff67ffef5fba7dfdbbe4fe38dfd8336e8fefff6afa37ec24abaed04515149fbbff5ef2cd8ccdc07feffefbfbffdbf8e3ffdff9fddefffbfcfffba5bf19e23ca38f339f9fbf739bbb6ffca2ffc01bffd7fff89fe21fe4cdd0fbbef9fafcfd2df8cf8800000400001,0x640000000000007cc0000b1001000100000000000000000000000000000000000000000000000000000000000002000023301001ce43e380100000000117104883000000200a00800003ec00000000033b9ff10920000001190036e000000d04384000000003ce1c8000d830000000001f000000000000000001c0000000000000000003fd6e41102000000586244400f7b0000000000000000002000086000000020000ec000003802a00072000000040400000000000000d0486900000000018400000000000000000141a10800004e00000000000f4240088a00000022dc7a80000000000000000000000003290751e80000758001500000000000018300000810000000cb146120fef00000000000c0180000000018000b000000010050800005c0c0000018c4030100080f6c6a801480280006a0000800000003000000000c00080000bc94000002000000000803a00172726601b0000240000000b001e0000d3470000181400003003d00018006000000000000000015000009b80928408000000000001940000000000000000000000000000000030cceac009010c20820000002000000048000480000000000000e8000000000000000000000000000000008000000000780000000000c000000000000000000039000000d0a000000028000000050048700000000003000002001000004000600000380000042000000000200040000028c00000000000000000010c2028200006030001080000000000000000004000000000000000dfb600000000000000000000000000000000000198001b00015000000080c0060000004395c7ea981343670000000000000000000000000000000000000000000000000000008000000000000000c00000000003202090001721f348c75000224400000000000001642816380000000000801c058000000000000000580009900012690000120320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002814c204088,0x0,0x0,0x0,0x0],
[0xfb7c9c80dbecfbc3ffe7800e39800020091a1f9e7f000a9adf95887effef3fc1ac3b07ff003e000c525177f39affb6c541c4ece08781cc001c106f65e0a1be000000400000020101406b4889c800000003199000800000c489cffa058500003963c082463ce625d9e432937ca300c00010061f00fe35d363c92854f81bbfbe265efb0c9ef7ef3df125642f9481e06a70808000084f05cb6adeb6df2fff1c00496100a1408dca5008ccd59c7cc85ee80f37ca8b2f1ced2d40c48ab4f2d008241702b35fa038e03f77c7ff8fbd6e6be01e608a030518f87401a60028140058eace41d238013180ec7cf7e02790b0077e00000664e080000808000005f3fe8ffef204442058c210700b9000b1c1f00000000085e61180fe9e3ffd9e7b80cfff0010021ae7ce8a0343b27f5a61a0c84198070000012400003ffb8005fb71f7c71fc87afe89db3e0e99c72537a53b40140fbf83b41b4067c0000007c0008cc008182060ade07ffe00000100e000023cf008020ba7df9f0a3c001f57bd88feb91e086570a021f7fecfe1c45ffa6b00a0e9f810754c014022400044ab300880000000006c000000000ffe808178870040b81e7c01fc9ff3e300663a0000000500517ee7f000202835a55a3e000c05b7f038c03c7a380007677809f2fb3a000100400a6f1d722d7780006b43700050000080400014e08a82060e00004022dc002d67016804de120800047e480020c0831de8f0134bee98fb2c1eb00404179750021000220a1039ef6ba703993d93ffe70a5c31ea7d00001eb04298218020064026fdba8f030380b94aaaffe02d40000110020001217e14803c6a3815004c8498047d2b322d00d7ba37238fe73fea0000000800ee3738000bb811c0008662807fd800103a00520211b427870807e044049128fb8c8caaadf15c47abbe7c00000881d983c0000430623808003214748a00850002c00001c001000260000f357d2c80c014d82dd1ed00000000000c6489454cf146a8780b05c5520f0b88388338000412646c50b08a08c30e3a7d6319101e2260f3ff97ddb07ffcf3d2df8cf8180000000086,0x403034400000000000000014670000382000000004ae400206a248000000006000080000e80060021020000200040001c01031c40441000000000000c0001fe084434004ff53ea02a0033463413800000c00008006000137000011810000440000f28a840185000014c0003080d011002d86000000000841680000000004119210020210010c0000003c000040494000001ef0000000001200900000000280400060200000080000000000000000000482430000002820c0a20000003d4014049002048001f400038000000000405a10104480001020008198f80007601112004040002001000000000000b408001f800019001620100a7ffeaf000001000015ba000201c80000003c00000002c0000854000267e0000000000007f00000280000010007000b00000a40258010404600000004003ffc00415c00000002060010000000401f00620400002c48c081040000120000000200020083f010042e503140004000000060800180410000e01054000000004013f4000007600002000000000400000200c01200000a500100408020020110000041200050130cc60002000400c010a00015910042006000000000800200008160100ea046840018001100048058008022400c001000000800000000000000000400000007fc6c40054000000100001f8002888000e0c000005ffe801557d881001803800038400000080000140a00050001008000804000000a890012200d2e00000000000a0000200000003841000000800004000180400ce0400287fe1402400000000002d8000006080c8060000050000528c921000107f1a5801e330020001008000020002020001020128054000700000000b03ce007e0000800040008220000808010024f34b000020000600505803f818001940c300005014120e811040000008814000000003d8000180c0003800408b40000aa7fd3005e82024026012f800028000482ce80000000037bdfdab9e40000088220000008400000021e000000240000062840092a64f70e30cc0000000068900000000000000000000002c201301000000018060,0x600b0413043c00186c008004a5d074e5e06180001165000053010010c00853c47800314001230c8000084500093aa03a1000000023cc000c109a135e4000e0ab8b7cb008c05e95948430000011f02c266cc47e800008063004e26acb10069c00551183018a2618016000442200af6c0180e001ca201820062b05e400000000001300000000029098004b7a00000f3918100000fa0094014020d00060043218f81cbf70352f17332a600317a111f080114490a31050b331554b00282000a8244c80078700808800007042918000401a30b01a20058bf6000057eb01060401b800005cce6f1383081fd8640f7880001f780a001dfef00000000a0c0160010000000000006f8ff46000082c0fc0001e6a0819c8000161c0020004000000656fe5e000300400004d8000100700aa6018093e069b00000000003a040e0818800685017620000160189000000013c000007c4a4480183700d8000000723fb002dc80521880016db076ff00100dc3000000b4402000f1c2c0a0a800010006c017000849180001101002000400125f0603e788b0caaeddbffba954c0b64a21145fd692a3833ef5f000062e8358b9a343e183f600000c140198c415fb97bafe2000080b37d257c25801c03ff2fa00014637438507fff89887b60d04c580203bb880000289c28800001014051fa1b3ff7c3a000008000071e1fe7f809d006bd2000a107b00ad573f2b8027b7df3750221701042410450401004bd342c86809fc8dfe4421ec42000010f466c22c0000f1a3001182000000059967de7fdff992590241107c346146b440000580022deeefed00248000080f8000060000a000000000440cd0f8000088d800184011f4fc31f780118007ffb000001f7f70057e800000a405ff8dfd880880000000009a00261004730101400022a814418164280730267c3c27fb4e010587c7cc2b0035097058000670160192fd9d8d0320c8028330120322402812c042024061a0120020000eb95703f4f8380c00f477c53cc7c780499901090000043031c0029c006681dc1f0c0068224f80030c01006006e57eb3de3f11,0x3028002000000000000008000000002020000004a14a0019410618800000f01000001218e0123104214001080803a2000011c0001d80000000b00040001580844340040750100000033062013800008000000000000000000d442610000300000020010000400000160030800c00072d26020020001809654100000000000100000000010c00010842d0010202a70000000000000000040010000600000010000389005cad0000000047000000000c80431100000502420014000200004410b0000a7b020300040080000000be0407a30880001320000000008040059010201c00001000000000000000e508001d800000ae1627be8a7eb80000000000000000000180000000000000000000c0016a8c201f400000000000800000000208002004000020002a01f6000070000002000000000000000000000400000010006c000000001f160200000010004100080088100400000200000003f8001fa0123740000000000000800280400000000004000000004a08007000001f880060000000000061e200002000800000000400042008800c8400402080100800000002000000c00020000008084830040b0000001000300010007228a006041009010000000218008000002c009000000000000000008000000000000807b06c00056000000000001a0081000000004000007e2900010058600400038000000008000880b00402000100040082001400200000808004000d0e04351000400a818060400000286074a24018001100618040000600000000d459d680000000001800038207c78818002050020000000111012640a0804c39004680600000000000000000000c0000000000000000202014608000001180000080240008000000080b048057d8db0000440580000c80008000000000000000ec55074600000000000002003d8044d01080800000000000000270130000000000404000000006d003000a018000000103f6c088400020028002000000400001801e0080300400001808021bbb73fcaeff80632081c0021000001b820d8661260110852df8ef8180000418017,0x80840b8c00000000000000040000c0541d400000000b4000000000100000000000000a0e00060c009120002a09000001c00023a78000000008009800200000a028cb080008f810049c80000000000000266cc46000000000000001040000000000d51000195a000002105c4722010c000400401c8432036808280400000d2f60000200600000028010029484400409191810084d0000040a8006868a00040808788007700000170000000017800008271100210800000100020b00002020ba24cc090800000c40007000000004053a010c701a28cdef801000151076020049c012385e00080000001fc00022000000007990008000000000000a00000000034002680000038f800010104050000000000900009ee000000010000000004324a002a7000000304de000000008ae00000938069e0000240400018400002801c800008001000080400000040f00041200010045b000a000de401000013e0008080000008000000015c000001dc00e0a80ac0000000a0214580000400000200800000001c000000c000080000520c903f0000000000280004054000002008450006c0081040008008610035c01a003e0008cfc8c001e00000010540406be0041080008004140014000000400009401c80000000000600000050000002100000000000dc2a00000200400001e000080000400080082000c80800000006002400a206401add7006b800000008000206801004000000c20100000000242000000000021e9006000000800000000236a5cb79182000000202000040080010e110241500303020028ca0000010400c028001224200904000195c0ea1050050000000004d0100000800000000b40500000007e0004a06e422091a07c0040400618411330000000131027030806005c0016200e7f000084b03aac000000000000005983c027a00082c004004e54880200015800c0001e0196f9f9ed00000982ae80c215e24020060040004020a000000026000000000305c5520f07d4c98dde04000a1444480010000239c027401108921070040020004d8002242c201101057eb39e3f80,0x400694411ff043c00186c0f7bf02503a0c0a0618000e005206a67860010c00052c4f840107000002d004008451049009c012240404427cc00041007fbde40a640830074bf8206eebb000470140011f024d800088020001b763029b81acb14469c0f28a9c3008026197c8120a00d00b30c098080e14bc05c00a24701e5be421000081108100001f1256bc04b6b84d0062001ef0002010093200a6050006028361086062888352f08332a6003082111f00020448eb712829a1b748002dbd401044000a640071fc188098070429b800085008203051000107e098fe2eb010414a43c040000ce771383080018618d7880201f0064001d841008146af00c0170010039a00060de80000063e0082c0d40000847001809200161c00206747fce00045b45e0103e7400801200941258014064580000000103ffd83b95fe007f0856a60105017624200006014537a2f09bc80000764a220018570000200800720000d2d480520000016db6623f001002033001071067209cf15d6ba0a83dbe063fd8176578e97831c194900124066bb2df16040f88b863ff353ffbb920d4bf78ed700fd692e3023bfdf002192e0020be034801837200300c001798c465ab9bb841612e900b77d63e825e3fc03ff2fa3701fe3743872ff7f99887f68a244584c03ff8886f1e801048005850288d1fe1bbff7c78196ce1436879f13f7fc0bd5f8fd027015010de12083f047e37b7df3e870c0730b7b41127300300b88646d82801e699fa66000458100010f466c26c004491a3480400287fe0004297da7f5ff8b048f000008084644694000005840abf2ec7ed0910d052382fba00010080a00200066f0b390321eea57bd3f49f1019adfeb9f7801f820791b990001f037a2d3f802402a40000200d8420100403f910821160d350000115480100038101816ca95100265c3c005b32603003ffb02b034809fe80fe0675e0c021020212f800f21001483c4a00000830e78093a35b401080c0401144688a08c8202c00f028363221c26655c80000c0200005c00850a30ed60dee0e020600000000401001006006e00000000060,0xfb7c51306000fbc3ffe793f0000fdabc09201f9e7fb5001ade21881867ef3ff0ac3b07f6c011f8d0e32c8bf7806676c5423edc83383a2233fff3e4600801be013710008b0000000160634889cbec6e0fd3019333015fffe489cf02048034efc963f000462ce621d9e6800e8010d03ef081201f1f00300c21010184fe1a41b2c08ef7ccd68fef3e0c4a001020009b0180c6e600f7b0feff6895749929159fd3c0ef794140020000e0ccd59b8ce05eee0710ca8a4040ed2d41c48834fd0c0bda009033505048c0833786078fbd64701a81844104e0c6000009e670000088a2fa300229c7a03198ec7cf7ffe79182077e27e086011e00041750001505f3fe8ffefc865d97a7217c707f9c3fe793a033ffe11034e600011e9e3ffde18bff31ff9800181d08c189ff4d02000beda0f611dbc7f6c1f920fff003c06a04bb80f78018313afe09dade0e199ebac858006023ed3f8034983fe708df27dff7c00cc00500048bade77ffe92498000d7ebe03cc1f6f80398df630000020057c200014009e09a87168648204b63fcdb7594480020b8003557140000000014832a4007128ba009011c70c00807fc21417820401c041e7c800360f3e0e8601900000000002e807ff480080035a0803d000005c86a0000bc78d0000727784970db3a001804072190e1722d17fe0797c772e00040000380080316a800080200000742a0102d18f41780200000c080018840004838d190ce4003ee98d70c0f042ab961955601600199de102198b5cb02193c83f9800000000a7dd780129a00002180a00660263d868f800018394130ffda28714022000080c107a008404197f8ff7f1ff9fff990f0c22c0e115b042c0b60e4a40002000001e078400004476c00800592c07b430c00ca82524268cb88a0f4002721e6890ca180aeea214100008b9e7e9356b8cf8000000000801c02703801807480f6000000098a011e4802020004df04005007010005bfd7c908000014001fed7f1799cebb9771f43202801000000200003819200200000005100040458000e00060018041d90799a01facc38000000002814c204068,0xfbfdbeb0e813ffffffff93f1427b7f2c2bc0bfffffb5737fde01db1f77fffff6adfbf7b4e323fbf7cefdabffcf7fbfc5de04cc80587e1433fff7f462137ffea7579700f7f00ac6cfd16b4cf9dfec7ffff7ffff331f9fffec8fff2aa48af4eb9ffff228c7afe7abfffe800ec1b0d03f4b8d2dffff01fa3c64a903abfbfe41f1c9bffffff79ffffe0c4a08106b113f9180c6e7fff7b004fffdb436f97975ffd3f2f781e7688a35afe0fffffb8fe07ffe0758eeeec0e3fd2dd6d5dcbffff43bffabb5ffd1904fdf72bff61ffffff5f01a04a5c77cfadf559bf7ef7042eb89a5eed5be29c7a0ffe7ffffffe03ff43dffffdfe086011e1f810f5014750ffffffffffde45fdfcf3d90700bfc0fefbfa293ffe95774fe32411fffffffe18f8031ff9d7ffdfd18f1ffffcd5da89bfda0f6b1bf9ff6c7f960fc001bffea007f8effdad8707fff7ffadffe19862ac85acb73ebed7fcaff984fff68df219fe7fffec04de6d12bfffbfffe924994bfc7ebefffc1f47da7d8ff63f57e40a9ffc277014613f79a8736e62a215b7ffffb71945b5f36fc1fbfe776bf17ffffeff7eaf64d331bafff995cf1edf7fffd66efff8541bf4c1fff7affc5ffeae9f8ff35fb9fbec14fa067ffb7fa57fffaa5ff3ff7ffc8ef473ffffdd6081e1fffbfffff7f84d83bbffd93ebf73f1ffe5feffbfaffb043ff83ba117b16ed7871e33e7f87dfa3fbfd18feaff020ad56ffaf81bff7df76a8d187cee4b7fe9deb2f1f04e8fbadfdf7e5ebfbddde167fe9b5dbf67ffeaff980f1a3318e7dd78013fa52d07dc17c27c3ffcfcfff03077f7fd530fffa7af36dddeffd85c9aff334cfc00238156feffcfff9dcbcc62d7691de8ff78b7cb4bdf4fd31f78bfffaef91bdd7fedf8377baa1f9c34da7ca00520ff1d309a0f40527a7e6b91ca180ffeb734041134abffe9bd7efffa65c3c265bb07c37f3c7cfaf77f5ff7000c3398ff73e4a04646007ff3e92d14f3f6b6dbfdfd9efc093f77bfffffff7fbd002c07200ca228c30f821043001fe1d79da0008c0355007b3858282e0f6e1df9f43df6799a81fecf381006206efffffbfff0e,0x482003f37ec0000000013febd8fda5fd43f400000ff8c8021de24e08800003952040809dccdfcd8902edc043080003a23fb337c9fbbc833e3eb8b9de48001599f78ff830ff539300e94b30623ffee0fd80003ffe11fff337000d55b753ffba0003dd7385018540003fffdbe5ffffe44f3f2001ffe05cf9a16fdd00201fe0cf6c104e069680003fffff7ffb4ee5b6ff95f7e00fffffb34024bc904800083ff8d8607589777ca50ff000007f03f8007f8a711117f5c02d2282a23400d07c3da50da00263ff0200c4008a000000a1fff7ade7987e5e6aa640050ffbd14fef8011a43ffffff000000000000000a40000007fff87fffe07ae7ffeb9ff0000000000ea099b797e36f8ff40fcf56525013fff7b8bb01c3e1e00000007ff000fe00fa801a07ef0f01fc3ea057658e5f3f5e03a0fff9f844fc0fe4007ffb00f1002522be80008005e001e279dffffd34ac37f2803500e30f8088dff99827c0003fb7192a5f00030001fff9eb4027ebf0003ffc7a583f00fc0a81bd56007f88fff9e5e8ffffdf9f9ddea48238848bffeca0c903e0400b9d40e8000000081f49b59e6ff00967bf7ed2000003f850005afe5cb7e00005035a0015fe0701ca0460413e9ed00004c80da80005da01c008007f1eb9c88002e9f7e0c000000000807b3fc04723fcf40400607fa7848002e04ffc007fc5e687f73287861cc1807f607c1402fff5478fff52a9c0d07fc04820817fee783f5b48016200d0e1f73dbd32020e1b7405bbf5e98006de6c09800150067f0e5cce7182ffffec0fad2f823e03d81c000034007cf898802bdf001fd7bdd2001002faf6568cc3707c6800006f037867ffa397f9d2876e607004708383460b00ce0875004d506e466f6d20fc89d51e040bbe58f5ffadf06e6ffe7ffffadf79fb4ee75e7f22548cbebeec3440029356a04e59a3c3d9a4cf9fca7c0031d0880af6857f3ccffa085ffdf9999ffcd0c16d7eb7c19497d22626183f6c1c841389761a952ffd3f8dff37dff3df07def9cffe39fba627fff73fcfbff80c3ffd7dff097e21e0bc20986657e0130c7eff9df912814c604099,0x400000000000006c0000000000000000000000000000000000000000000000000000000000000000000000000000000003200001cc000000000000000000000000000000000000000000000000000000001ee0000000000000000000000000000000000000000000000000000000000000000000004050000000000000000000000000000000000000000000062000000000000000000002068a0000000000000000000000000000000000000000000000000000000000000000040004000008000000000031400000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000001b22480000000000003000000fec00000002000c1e0000000000000000000000000000000000000000000000000000000006069b00000000000000000000450000000000000004000000000000000040000004b000172006601800010000240000001c000000060000181400000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408000000000000000000000000000000000000000000000000000000000000000000f8000000000000000000000000000000000000000000000000000000000000000000008c080000000000500000000000000000804100000000000000000008000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000395c7ea9010030000004000000800000008040048000000000000000000000000000000000000003400000000000000000000000000000000000000500012000000000001642816300000000000000005800000000035000a8000000000a00000000003200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0],
[0x6070ae0004138efffc198001c6700000002017f9ff000405c020431a7010c38000c07194000000000e8000084f6e0980e0000000404436000c041460065e4e08000000000001000a1063043080000000240180000000000c863f28a4800000087bc00001a380a0279c00024144220008000878e001d03020200607743e0072001c4217338458f4029098004b000000000009ef0000000094000360f9147c0032108003c0000007003b3f780340259800c8ae2a10a3100092115d0bc2f838000001ccf1c00758118bc000705ff1e000000000301a00071976040000c00003a601380000000f6713b309405c7040188e0800019a001d80200000800fdfe3fde96000000000002c06806000082c8000000000401a001e0569ebb380050100c6000004e810b0d803c15d808010a18001bc59000000000000183e80003f0e094a0000051ff6280c1e08000000000f0000040a405a0000186000000280017bc00000000053807cde00000000c00000034e000403403f02f4a200402b004100060000000000000001317c01234000000016940788a0a0114a40002d82e0020000000000000000000000d00600d10800000801a80000000d4001f8dc020000400000017fd00100c14c8224040006fb00600000140506001e18bfbf2df75601003bb8000002e1128b00a0001730000000000000008000000071e1000038018180140000b81001edf60000003f98077e000217c10c241c95c3092e0042004468a000000400000441802010763b2a2db898f5a302040e0000117000205c415421827f0fc11d00180047800060000040000007e4000101220f000000000000e48490000000040070000580d0036004a0543c3200801190000000000000022c4020980000080a0000720008000800000082002010a18001014140811182c19000000101267c3c080000010000084c03ac0000000100000008000000180000060a9281101082004008ca00000000840c6200a508c228400754d82804e04862047001c000000000014030000c8040021600b3805213040060000d83c3e401006006e00000000c00,0x908411bb0000010002e60000000b1014000000060001215a0601980508040000001300000001c800a16c818390000601000200000000000c008260001001b0a600000003800ac7d5c59480c014006e0f830000001e80000009c004436ff4e0068400551614030e98200360000000300001248102002e00400850008a0040000000112888200700000000000000000180180010000008c268000000000183ecc401410000020100000000008ca000060010018000406c0420800204000003da07103208104800a0100fe0000000101ac5e6000480c400000080304a00010c50e006000001c0000c00d0022305b1030027c08601000008000014640000000002000019978001400914080000900fc0000100126009a0000400480000003139980018000048220c0c000112a40040a00080000600810040018100000000b6803f80008009c7120010180a084000e018202000000490000300204550000400051800000c0800008209800000100004000202008040610000c2bfd48000004001e01a87040200224a0040502190010020001000100400000028007c0a008021045149000c300000072ea000000001e0040000200040700000002330509e23c00000002084080010008001000004800000000018000000074000d2082804c0000701104110e4100058000041180040300382181009aa80000c0007800202700080100000000000c080000006f800186000000003e0483c26100030000005060100000050080000000b000000824100001031e1f10000028a0000218020064000000282070380103e4097c86d1100003800050806882040408002ec180030009180b0c0548601580c0400188057a0c001fd002000000030000c0001d0000061580ca40002d800080001000007c0440691280a0c00ba088140000c0600242806300000002600000005801001000340020500c3598217c04018000d032020000000464120006000004002d061a00009000000000400000002900000000800002d19181000088001000110858000e1006001804000019fc0002002000182001a814c264008,0x60001000000013f0000001a08b080000000000000000000004e214300928866bc436300040000270000010441e0deec320000033e37180000820000071870098400000002008080003ec000050000333017ffec00000020000000b8100300000001c514042800d8010000000840006080000000780000000000000c080a4c0440a0000000000000015fb0001c6e600d300150000147c9b0060000000283844288c00800000c08300005a2000000055c000822b4d4ea0a000000001f88001000000074200000780000000000000820800000000094040000088a008100029c7a030182000001d8080068001d00000001e02051f50000100200c02100c800000012010f028843fe602003fffe852200034011a92140400087e000000000310000005f0000000090800000000061001f964ffb002002005c000400000014800000001e0000760000000000000000ba53b006708ff0600003e00004803f7eb8017000010461dbf1fefe00001f081ec008000015c000000420000003e00000012c54a000000040000004800004000420102a21582045201000002008000200910c9c48a080001c12ca7401c00060089fc80000be800000000000401f880000000200000000002000100008000000000000801600040000001a0180400208000060964800384c002e0100000800000001600000e020000010020002000a40380200000000001802100008411880e400000000000000088fba88001e4ebfbdd8e12244c01800000040000000000000a00930000004210000088002d80f0380000047800013008320000403300108000280000800115781300180108004c0c00a1008082022384841900000300000b0048001184400000000010c106800000c000220dc4c318a4f400010000000000000000000000026128029356b8ce800000005fb17e3a70000028000a100aa6000008000c0006666004d00400500f0100002f91010810000400110d600001049393f0a32000000000010200000000000200340004100021000000000000000003ff020020080410820000000000a0018066,0x81800000000000000000000b10000000000000002140002000021209284024000000000000d021c000000a0800001c0000032000370000000000000000a650830001800ac044810040495c000205900010001e000000000028000000000684000000000000000000000010000640852080400000104049aa0400000180000100000001a008000008004b00000000000000d300000900800000068a83c0004040042802010700c4000080000006070040000040000000000090300000000011800000409f402430000fa00410000000c3008000000000401000c0000010f0040000000080c04826a00005b10000200000000000051800146400000000000000024980000000000000011120000009425d04324000000000000280000000000400100027fc045d80904500002000800000061a00400041000000000000400140000010000007c00200000000000955800000200000002000000000004824000020600320820000000000003880000000000000015c0000004200000600000000128408010010000810104800002800001102a21580080000020000010000490000300000000160400000000008185400000002a0e800e63050822040000e80000000002120802800040000100000280000000000000000200184c000002080000800000058000000080000100002181000241000000000010002000b40600500000000000000263780088000000000000000002210008042880007e589fa4400000000000040220000000000000000000000016042100000080000000000000105600000000008128100000000800002022400400080000040040000004000000800000008000040000040005400c02000000000040000000000002700a40000000d800001000000000400100000005c003201401081206c4200000000000026001020100018002850b5100000c00002002000000000000920128008004000020000000002104111096000010000000000020000100000000000281900000008c0010005b1858002e010600380020640000000403001006006e2816c264008,0x2f1808404400f0833501ec0000044b08002008000cb40400d800000065e21580882806340001c800c22c88641006300462381000587e00c0000020000000060106100010000107800020080000000000000180000000012080030000800000010130000020e50e40c6800c8100f2380800000a3501802020005580001a0012001204c0418800320c4a001020001b000ea0880024b0503400014341a9140c1300a60001008c0000e008c19800005ee800802a578000838a080a2904cfd40400000001700000000101c003800160601ac5e0000860c607190104000000010c2a0100000001f000201400404080440006080006001e00082000008000211c02d06cbfe42002012d70e3900020000000000000028000211a921614e1890100421800031d08810800400001080021b6919b47e6c0016400001a3aca00018041420030281e0000c412000000c85800203bc0020034bb0fe7740001b8afc100000003f7e0801010460000003fc00000000005780318840204a0020d030000010001e08007040200000062388340040000101400774610000002000083204005520ba0000000000080001001813da7001c000608090300804b00201802000c0381f200022405080000822401000001006ea1088460d00004001801a2c012000000000100e06609637e24010034000000000000008316000000020000064080102498100000000000c000000948044420b2144e40000e908000050c000001d0f000000000840205c495c000083c01808895a310aa824480008000205841102081480d8401040000294160282000200033000001c10120014003022500e7034bf769dc98c2290690c002078804b4a4043c30000100484011b007600083f1828000000008c00018702008800000002621e008040180a240014081036c480380520881a67c3c085f801d00000000800740e40027000008161208066660000600800110148205993608001000800402841612900c911300a0202804e048210250004000000000050030000800400004002200400341780008600021c202000200180000018066,0x4060163b20130a40c82013f1c67080840200179e730100080000901d08000230010381cb0436100000000001806002810000000000000033ffe3c4601e78b808210400084000001064df800083ec04000100033300000004018c04476ff4e00862c055521c1a70192003624044000000000c100a001e0c07a0000076004020c08c422432044f04029090000015e001804f76100000a2c22800000000611004c0083800c00000800000140308e000000010818850a32c042580020000280bdbfb801001d00840b0120000001c00000000060004000000000822004a0088a280000229c7a001180420111fa710028579d7e0819b0002000750001005d2e28d2e90001996040002061400014682821a5540002022041e040c29a100007e308c80001800000080030100000020800000000010000000ffb000842005fa0e20080000126088481bec18009800000f000024080b8100000008ff0007403e0dc00000000b0d816c9800099d80000fe0044e0005ec805b610002c0f290004100403e000000004142226b0d84000080010000c0100000a4114a4024567c08028220045120080489040a08c00600400801e0040020a0fcc031000040000000104400040165d08020c144000016000100488000001008000803622048151b08211804bf0010010060800080020302f0100020838000000000000e0c0007b80201e0000000b88001edf600800000007832084000810c27a0487f082a007ab96401000002040050080000200b021100003810601023510c9300121a0000000080006ca6f0380c021a9804be004000005000003810040828880a80000002000804b0009000000450d0000d880003780053f08303a98a2010000000000000000c50411ed804000a80c002000300280007c140028020aa0c0008000000000290100104a000000000000021422800004c00a80002050003598008044018180d0000080000004201224000c200400040a0ac60010508c228400754d800900000420c2001950038100030000000000000021001818010100400041785978a0500018000000080000c00,0x900360449bec043c00186c0e39806e7bfddfe06180fedaa521de67e08010c00f52c478003bc8272f1c137f9c6591c97a81d7effc9fbbc804101c1b9fe18641518e78ff663ff4382a1a0037b62013f1fa6cfe6ccce00001fb7e70d3b8100b1470180faae9cb2081a6197c913eabddc9b77ad36495fe61cf981601fb01e5be4d3f60a813045210c1f12567ffb4ea04fe7f2001ef2cff4d34977fbcbe500060133b9787ba1771fe78ff332a64731fa111f86f14202f1c1071d275d46b0d07f424006e4c862fb7200ec8001c70429b8fe53a193cf31f3bf8e6f63bafb53f7651450ef9d6385e0e6713830802186a087cf0003f7864e1fdf2c0afeb1afa0c017005935820007ede9180097bc0986c50400016ad8059c800e161c0027ff400ce1167ffe0e7ef375000baa27e64925e3f5e6738eff80000000fe4005ffa04f19eb5807e97617620e001e02f6537bff01fe7d280744ac04f988100d9b82fc0f23fb7c00814520080016db0624020101fc3300d78107f209cfa013d00283dbeffb9c01fe578e938b5dc9483bba48f6bb6ffef03ef88aa594ca03dd3a900d5fd7dde7bae96f6eb063b75f000183e8250be03f3e18356033f4c14179f00cdaf61983e0770180f7ad73e9a5d5bd0fffafeff0f5fffc3e7fff7f899c7b60804c45a27fb40de6f1e81961cff047ebc8c07efffcf7c7de76fe0516ff1f1fff846fd5c0fd03f8f427fde12093f7ffe50c00381678deb30b3d8112700d1c1ff0504122a081a1400222bf5fa3bde74bdc4c37e47670a4ccc04716cffec05bdcfa7be67d91211024772f8e007c2008f0005c02ebfccc7ef7af6d455d03fbe7d5d13e7bb4a6f6e23273b8e217e3275f07c832b080b00cc02741f87ffee4fbffbfffc03ad3ee100fb53357d278037b4f6d70bf81ebbf96ed754732345c43e3eec101380188141005983c3d1a04e80c00fe7b3d70000edf0583ca675e01bbfe18192f800d76d2ee0a83cdfb48f35f7affd2b1a429296faf63146a8f80b05d76b0fb79cf18ffe12e6e7edffc23fcaeff24e3a7de91e4c1fac6cb881be601a7c1c09fcfe1df9057e13d83391,0xf8f60049bec653c03de000e3984a4c376d7e861804adab73fdf6fe08114c00fd2d478003bc8072f1c13740a6591ed3a81e0113c8781c908000c1b9fe9a74150a86cffec7ff4382b3a083736201399f02efe6ccce17ffe1b7630d1b8100b1ff0180faaadc3408026197c903eab0dc7f77ad76180fe41c39816007b8de5be4d3f62191b887010c3fd6f67ef94ea04fe701111ff084fa200d76a8024506060283f18fefa1771fef81f332a64771fa151f86f14202f1c51d09731544b002bf024076e6e8e2fb720acc80ff870429b8fe53a193cfb7f39f8e6fe99cfb53f7651050ef9d6385e0e7f1b87c81dd86a0afa81f81f7864e1fff2c0afeb0bfa0c1170010367c42079fec2094267fe186c5c25aab6bd8099c180e161c04a1e747fcf2067ffe0e2e77e5000b2a27e671a5e494e64780939f88003ffe50415fa0471083dbfcea58177a721f1e03095f7a7f0dfc412a0744b44f0188200d840103ff23fb2d80814520680017df662403fe01fc331fa021067209cfa033d006cbdbefeb9c01f7ff8e938b5dc94804374ae6fb6ffcf43ffbffc494ca03dd7fb00d5bd7a8c700eb6fff346fb7fff2e99be86d0fe03f3e183d6fcbf8c14179f01cdaf619c3e09f0180b7af73e8a5d5bc2fffbfa3781fef743972ff7f89c87f64d04e45a27ff40de6fbe9112080103f97cc807ffbfcffc7de76ce9dbeff9f1fff840bd7c6fd0274b447ffe12093f7fffd0800389530c6330b3d8532700d5c0f30504133e581a7601bb21e5da334a34bdc4d3fc06670a4ccc1400287fec05bdcf863e47df33910241f0f8e007fa409f97f7ad0effffc7ff7a36f855d8bfbc6a802c00a000000633033902616f2171d0700302080b03cc027e1f87bfee4bf893ff7c022f3e8000f35335ff05801b346e53fff8389a1d67db547381b7ccbe3eec1005814881514e5983c3d1a04e80c27fffb257000a09fad83ca675e1c1b7e18192fcd0db6d7ee7ab3df8004834ffeffd6f3ae01288e86639442c080807d56b1fb79cf18ffe02e6c7efffc23fcefff24e3a7de91e4c1fac6cb800b9e01a6010087cfe1df9057e13d9bff7,0x6f37df8fdbff7100a120800ffff42563fddfe8060c4affe879feb4efbb8d2bcff71589dffffe07ff73d37463ba99f63f3de5fffcc7c5fec010184b9ff7d90bfec8ebff74bffffff5cfb4fb4f7c1391f00bfefccce0800017f18ffd5fffcb1477850fffba74db7e09c57ff37fab0dc1bf7edb9b60ff9ff3ffffae7c31c9bfbf3f7f5b0c9af5a339f3b5ffefdfffe4fe70988000084f05cb6bfebfdd068a1404496006bcfffdff7f1fcc4084745f84c9ffb7f1ddbfbf41dc20a00bd0f2d3c825f86f9147efb8ff5d76f0198fac6e2fe5ff7bffc30539ffff819d8fffff775ebbefc5d6385fd180e85c77e0041ffd630a001f787ee1e07ff8afffeaf5a11400c22340024878ded2724a83c011c1f180001eefcd27f3c0fa9616349e7b80cfee67ffe70af70e2e0073fffffe437f89efc021093e061b000ffffb95ffc17f6077c04fe89e08d82c07eff76537a7ff1fdc1fdfbf94404067f400de028000843ffae7fff4a4e893eb6db07fff60001ffcfe0885fca7c49d0ffdffff913dfffebffe1f6578e979f7dfa5bc820cde6bb7ffd9bfe8754cebfffffffb80fd15bff8adf45fd6f6e38f3ff5f04fde3e537fbfe3fbfa7f7f003f13ff1627eefffffffbfff17e820b7fd7ffe7ff7fecfffc013771fef77f9a29ffe3e60808d228a9ffe7c0f8de6f1d28200101f87969991fefbfff7c7ffffce0557f861efffff8be5f8fef670bf86fdfffff3f7ffe6f3ffcf7d71fecf1bffc476a7cf6f4f3d746dec7a9fe9dfe6621eb9ef74aa7c9eed5d01e7fffffffeb04287fef65ffffda7f9bfedc4ef1b8e4ffffe795beafffc5bfcebfccf80b7f3fd17ff73fbcea20c410408410067f4b3d7399efacfb0bf07f52fbfffcfffff4ee37bffffbb893ff7ff22fdf0ea7f3ff357fefbddff477df0bfff85c19d6e37eff5c2cb67ffffff5686c2ca946317fffffffff7fe3fd8fe7fe7cfff509f07ffff675fe21b7fffffffb2bf5ffaff8fcfeda09507cf7bfffabdf40108948663946ecfe0bcdfd7fefffffffffffc7e6dffdfffffffaeffffffa7fff1fff9ffe7ffb3ed9efb261f1fa7ffffffffd7eb3de3391,0x90c8007024008ac35ec77ff0000bda1c0020179873b5001286010810466b3c702c2a0620c00030d0002c8b94006600c0401a0000183a01ffefe3a4600000b401171000830000000000434089cbec0e005001133301ffffe0084002000034eb8862c00044082401d020000c8054f23e408120041f00200c0041a980ca124180c081a4e0650bec0e0c4a001020001b018f677e00f7b0fa3d00814002af9f8bfb84c7014100020000e0c4951b88a05a2607004a024040ae23484ea0343d0407da0490223810408002253fe60fb104501a00844104e0c60000006270000088a040100229c7a02080c468a6a0238000047407e087811e0000075000150052ea8f3cdcbfffff87212d8db51c3fe71321ffffe1103dc40e7f040829c961828030111800181508c181ff0c000001ed8076101b86f6c7fffffc0000406a003a8097807fb012608117d20817c89ac85800e023e9758020bfbf801fff27fd7fc009c0053c000b296f6f34924f80009fffe03881f7fa03181b620000000046c200014001e09a87168608204a437cdb319448002028000003140000000004022a4005528ba009011c70c00007b160412800401c041c54000340e2a0e8401100000000000e8fe5f480080031208039000004c81e0108a860d0000401700120d312001800072190e05ecdf6fe07868267e000400003800003098e90000000000740a0100b58600700200000c000018040000028e0100e4003a89083080b0c28b9211056016001995a102108b54802112803e18000000010fbd780109a00002180200000200c060b000018284150001a52b14000000080c00680004042809ff9ff0f7aeff980f4c28c0e1052042c0f80ed040000000000c020400004476c00800dd000717f0c000a801042604b8820f4000721e6090c8100fed23b8000000a967d772cbefe8000000000000007f000018050bff60f8000098001fe4800000007fd00005007010005f6a78308000014001fed761799c6b91301f43202801000000000003819200200000005100000058000e00060018004c10610459e0e058000000002814c204008,0x1c8008000000000000000020000032000000000000000000000000000000000000000000000000000600f800000001e0000000000000000000000003000000000000002800000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000020000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016200000000000000000000080940080000000008000000000000000000000000000000000000000000000000000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001154002001001000000000000000000000000000000000000000100480000000000000000000000000000c000000000000000000000000000000000000000000000000002805200000000000000801c0000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0],
[0x753ca000000000081000000008678c00000000400080000004400000020000000000000000000000000000000000000000001014700000000000000000000000000b502000000000600f0000100018000000000000000000000119000000000000000000002000000000800400000000002000000000040000000000020000115000000000000000000000001d00000000000000015002000010000002400000000002eae000000000000004a8000000000501141010283800000001c0000000000000000002940000000000381a0000000c000000000000100020000000001e00080020000000000000000600000300000000000a2d041040000000000000500000000000002e00000000000000600344160000000000008000000000004000c00000000000000084100000000200000005000005000008000000011000000000000000000000000140000000000200000000000026000004000000001020000000000000000000000000c0e401f0040000000000000000000000000000000000000010000000000005000000000080001b81c000000000000000000000000000018000000000000000000000000001a0000000000000000e9a200000000000000000016000100000000002001a00007a580c6c000005000000000000000000000000000000000000000010001008c3000000030260000000001000000000800018800000000000000000020d40050400000000000000000a00000000000193340814240800000000000000000282000000000800219102400000000000000002800000000000b40000000000800000000000000000000040000008000000080000400000030000000000000000000000000000000002000000005000000000000000000000000000000000000000000800000000000000000200000000000000002803400000000000001620000000000000000000000000020130000000000000000609a000000184d00100000000000000000000000000000000000000000000000000000000010000006000000000000000000000000000,0x6f03400001ec02800139cc000000244154c540100004000dd80ae718620b2800202c00000000000e0013782e84223f800200013c2201c8c000618b07e1874e00038000e43000080028080000002c1ff058fe6c0001ffff2007bf0000000b1b8060240043afe6a06902800c0411000000605300010650008847a98370380180600106c40001a00bcc6a442c2000130e7020004000a00008048a900406887c054046005810003c7800000001075f9001f72252000200d001800000002000000000825c302f8021006430000fa001efe53a1830800038006030004035000201a01011c9c0000060c04026801cf000040047c00064fe0c020050000104100200000c00024979e223f6e8043e030101ffffe638ad04ce01e0120037a182a0cece67ffe00000298000300278010806120541200287fe19fc8004400a002a4069004010800280104c01efc00007a8301fe0480184003b0020000300028000003eb2e00803007f8300100602401ffffff881f0800018009c080004003b00000000001fe57023a0a4041161948a0000400000280001001000803dd3800000414800100e96f410402875f0c140000200401c33f85712020002a0001e19cdaf61983a08802004000f16a37d5a29fff20b0000000028000000201eb88025201000080840fe030be932007e03835736e7a1bfcf007800030604001010fe000040000fcb580100002000013f7f81c0000008000003c050005c32000800fb09b92000081b7401bbc4000a020004000003d836670a4ccc0c0c0000000034c80000440742260d819d00c000000100681012a04040060be852d140503fbd1cc412b211012220100008002010080140012006280000000000c068400000050000800192a298240000c000040000004850f4202082d0a0d0a1805c40320e044010006f417eb0fe5803c0d0008a1c07f020008050a5040000000678000c0e6000007cf950057c0789140510860010296c000000003612900040390808020142100410d18cc610fe2660000000420000000cd0c93e4c3facccb8003e681a601008501e1c90057e13f83391,0x40ba0000000000000e39800a0800000100007a0000000000000114c30f86905110eb8800d0102c844141c40005c1c000009dba0000000a009800000150284474030ff430000200630f69d38000800000cce600000c8000d0a48034e470000baa8000010e16fc309218aad0d7571ba0039400000c10105000000000091f62091110d0000000000011002004f1800000002412003100000020000003c2000041a00773c200e0c40006f00025dc00050000214801dc12a00a4004040424007c0000107080a8000000000000101a0080410060c7f0868059bc00002050010e001638dc008000000002400a086001283ff80001e030c1af4b1ef00011608003582000861d8000000bc010505000001185120100000421c0000000010000000018ed4800000c0ea00664c758081020c964400000004020000000008000358006000000000010002000c84000200280141058807f989404fff83fc180010500001c20000001eff9e00000000000000f7810001b0002030000000036010000401a83c40211c884800800000436ff000000101800002000000002000005520ba00902ef36030000003800d000be03c000004025000000160100000000000407700000000000000080000000004800000000000410000000000000001037c0010100e000000b01047c2889000040007c05e76800716f8000000042007c0000807a476fdc0000000000004003c020806000a1d8000000d0c10400000202000002000021e5d1b1846000000000000000000000004ca54c05890000180000000000046080000f80009f000f800192800000008006148040400220ac45a6c8d5480010f00240000100000000000001000000000e0700200ff80fff000009000001800030000000737426230bd80a000800030000020000003aac0000003e81470100000100004480c00800311400102005583ca007e012000000008300836802e02020d84848c8028600181240d0000862080e00200201840001008c0000002800000039c23b89e9c246330c20c00040010004088090800280400ce0010100814c004008,0x90f80004000008435ec620000001c041540542887300001206010c0000e010d00e4324a40001ff21902c839000000040000000001a3a00c001e204600000b0012004000000000800284b5eb9ca4000003f6bb40001fffec0084002000000098002c000040000010000000182fc2238a77ba37c000020001010000088020070808cf028ef2e4ea40000000100200800060111a20002a2c7f810200aa917003826b1804100000200e0fc151a08800a21f05a880200002e22485ee02fc100000004022208200fe0a29b8fe7f05d640f1f20854d4000000086c23b0000002000400e020000803f813fbfd9602000086071000001810010820300200001c2e88f3c90a7c42078010c09151400a8aca00000000080fa41de008829c8400d2001310000001000c000033120066a79a6e4041a06800001e6008027800000000096803fa0926c6fef920ff00090000000c001057e502004804504040205400059c0001c0008ff806cfe00422000c00000074000021300000208030000448036000000a00000c00011e8ce806171700036ff269002a44400000000000400200000000000006420400000073e8001280000000007a8400400fd401640000004000004000145d00000001c855a14000094807e01081460d0100401450500d3021010120000000016cdf480000080400000000000000000098a9061300000040080103400000000000000c00000000000894000000e1003a18083000a000000011050021200225a102008102002110803c180000000107100000010000021802000000000020200801028400095406d400080014008111020000038011801000800080100e4028e0e0052042c0c80e9040000880000319000200002603f000c40006159cf130280040200000000002004212409cc0000a1bb49c00000029f9084000a00800001000002000000203003241a400a8000098001e2000000008826050800c0000800a401032d049127081338400d6bc4b00209f43052ab0eb00c00800000840264440000020000080100e8d64c538d4c40818000059c2e0780c01c00000000400091,0x4003021ec3414800013fe3982240620d2b4000001daa001942060831deb20f0905910d04000de4e1374002091c03a01c0013c0000013fee000007e180000090288b64300030200000210620800000000003330600001370009118100000080002aaa840000080017c901c030dc1100050000bfe01c38047a87803c5ff84000108040051a009f12563eeb4ca04f000466601db6d000803ee8005568800008940061a50003c781f0302e0002025da0f0054a84c1400d400a01640002bcbda00000006000001042430180fa09a10e01a183087ed380800044003803fdca01e00c02007220006c040268003000000000000000001e150c000cb00040011608003401bdf00c2500002e001450300000010000d0402001821c4001e72803000644b40eae71601fc000000000000014a041919b80618000fc04535fa1071003dc04800010010200007c00ffff7c01fe43a81a0584000180bf800000000000100200000006003000000024020000038b0008000e7006140043900007f88fef9401f0000383cac100000020c8ffb8800c92be908b14d4c803dd3a001dfbd788c700e96910000f875f001407ed0500003c4185716207f02b4e80000800b61983a000e800bfad73ea12001e8fff8600001fef76b9f2fe7da80003a5d20ec0000010000ffbc080000000004000007ee0fcf0380076ce0756800c3fff801bf200fcb6700009f0000013f000000c003400b4c6020a3d8020f40000043250410ad0818040200000190316a0889c4d5740e000a00480000b35ab000000606260bd8308002400078200853001d0080129e2d0cc0201224001100bf8200038819007a019e23030920416f217190724302880003000274ce27bfce444090007c022c1c002430403d7d0180404300200190111803460054735c04b630000000006c1a81450101800011a00080c00fc7824850a51bf000000007e001f9818192100910052c00881400020034d0296c00000c018040043b02002002048400010490e10ee6006a0403800000041000000021000000000020b00030401860100024200169057e53b83300,0x37000de00c1282000000000040030892808678cca0000200000000400040f00040200000000000000000000000000023ffec38581c800101c7b9800074f500cd074000074000b5020000000138000000000cce000000000004000000b10011910000000010e0002800400000000000004000000000028005000000000011b20004200001150000004000000000e7998880c00005d0004014c900000fc0010004000077000000000e804f75fd000000002002348d0000001001018003000007c01c00ff00000000000000201e0000000003012c4006031840035000250000039d6385c0020000000025cfa001b8e68000664fe0c0004af00000a2d0410436400000000000000680000105050a5aaa62810000021e3461200000001ce001bb4a00000085800c00000000000080180e0000600000040000040000500000000062d9210000c10081f600000300000000004060000228000f8028001a63eb0000814001f9000100000001fe01fc00008000000e49cb000040000000000008100000c018000041162000000004000000004000200000080000980000000008000090000000000000001800000060033e000000000000001bb18000000000000001a2000000002588001000200370000008000000020000200200c104a27e006fe0000000000010000000000000000007de00000000790000000000002600000850760021208007ffe180000001431981000005c0000d5c4b000000202060100080021e00a020197340820000000000084038208254e8834c98000000000110000000040078021600200000000000084e00201c0100005e800400000010000800070000000000000000000000a0044000100000000000000000000000200000000000272400c88f6d70a48080008000000000000000e3eec180000000000b00000004000881c000000002003408000583ca670160c066000000300000000000000020130000080000000000609a000000184d0010000400003001001181201e188024004400630000004000000000000015001096001008000060000020100000000,0x6000bfbb00138080000013f1c67201862212a5100001ffe001b610679c0200000108804b043600006fc0006bff7fffbffc00000060443600060080001e7800aed12b8b18c00bc7f48594804015201ff040944b330000011ff7bf2dffffc0000ea41455385018507ffd4f6a41000d0008040883fef9dff347a806fc07f9fe06601201911080000033949bd2df95e00180466650ff5d00300360036000608000890a3e04a88c01871f0000000020400208a02155d0a30108b700098022d3c3dbfb818007d0001e5540401800000a0000c562820800000f19098443caffddafaee1cc200403c0580000001d8105f79b8e97c0001a00024d3c4094e10010020003680019960000200002e000020000000008526000b0000c0000001e705e300e00000707bf06bff0005ff991000101fa60003d780000033fd83ab5c5d0bf694200496d90000021e00000000007cf001c32800b8740000070010400003e00004ac3f7e00000000000005dbf200000003e0005ec271b6005f8fbff807fc9feffbf40000f06434213201c02048c0089001047f05301efff5f422c727e1ffeb2ad6451600a1089048a0800067e07ff01e00c0000add8ff001fe804e732509e67c1f000200bfff0c1400225c2000d0b3781fef7439f2808017ebac0820081efc82cba01004001320b00f8002889185fb03083821894e200000e0c01ffb9bc018000277ab88003fdf600007e673ffc368b4e041b4c2400703c223000f646dc40a3e489f444000e45c46a08c9e6e2883018f5ff33ec0cb35aa1604231dc59d426cf6efdb99d7f3fe0049e000022001e6d7ff81005ec680b6f4000a22264cce6b4d4d6ff0b8571b1efacfad3f37f14f3fffc77ffff0000ffdffb02f0007ff223e19e8030ec0d7d89bd800101080007d15c1356205e7f00048431c113e560002000000026fc3c2fff31633807dfce4088003ff027c350080801f19fffff20006af2811856c3204a48fcc25002c0e5a4418040043344410608cd2914e04b632e7339c711d999b9bffbb829cdb1fa7b1709b38c72330e7e49b78203c1f82b19e206f800a0078c66,0xf048f8b441302000139a001c67441b08b2810000084254df828d31f780000205120884b1476000021c008001a0800003c3ffec340443600098100001e7800af4203009bcf8bc7d487949040160c0000000000000000002000002c436ff4e476c4095553bffef080000360c300d028a804088060018e3c47a807077400000a04500600000000000291b8004b5fe80009b8881000805d0400055fd0006003d5408c79a4a88fc1870001000100000004008521559cb70001250001800bd00025fb01dc31c0001e590040000000000000c562820f8503f7190800bc4ac0010e01e10609c321c0180000001fc205f78400b83ff81b00022d3a1034fef00000000000182000861c83f6800bc14402015a5549c742013c0010100037e0005f00c000001f00103126000edd8194865936a00340c20000010370183aca3fea0e0042003140008000c1f0003f6f30100f001940002b81bb400060020000003f00004d03f7e300000001efbd9dbf001fe0000e0005ec00000007f8c2ffbb004101067e00e570185d4a03201fac0203fb0100d944104ab8a2b37f422c527c0002822184516008cfbf478a08c03e0005afb9e0080000a9da80000b0000e67ff09e67c1f77000000528c14002240200050048880000000001efc1e00040820001a5c004bd00fc17e0000000fc7bd73018104030fc0218930000000e0c0007fc005d80009884f800ddeffe000000273ffc37f4b39fe50e2401403c2a3104d242cceda5e489f444840a0444100040220000007ff5b333e3824480116dcb365a6793f99d48f03c60871fe057bee2682d800192333e1017082e8eaf004241011000400600004c1804519090848a03801c1053f4fcbbfd8a00000011b0b90fc003f0045d068000acc002aa7d8c8a918c0007e2c6c0b033ab8c20400001c113e5600080280000277c3cae5f75633d80184d948800400527c350000810001e7e6d4000a892833876ebf8808000085202dcf7fb884000010008580600ca7abdfef8630e7001ed001814463dc431c63fffc4821621b3a0529302264606000041305301e2fefa80ac07cc6e,0x90f88fcf001308435ec64c01c6718b8802000288733025520621180718e010900943a4ef2fbfff21a1c003941a0800403c0000004044373fe00004601e78b0ae64970018c00bc7d4a5df8cf094000000a7018000000000c008402e436fc0020686e0551410195f000003634144220648040cfc6001ae3047a806048c020072809cf02aef2e4ea60eda98004b15f300060111a70000a2c2fc14336aa975002a3639b805a88c018700391d1808800a2000d8a95790a32e22685fe5afc6fc3401ff01a209c00f5ff39bcfe7f05f700000c5678e40080007195622004ac0010e50f104000001ff233fb7d95da005f78071d000019a00158d380014e00bc2e88f3c90a7c42001200c0915103ea8ac800000084240fa319e00bbe9c8018d7e01f11800071010c02603015d819a30a1c0a018160001f9e4ffb01bbf8005c00e96ca3f81526f7fef13ee10009000080fe01a842a4ba104bfff6bf801fd7ffe79c0481bf7e0df806cde00001dbfc00000074ff77fef18000245fec2ffc4804100063ea01a80004142236a1c51f16004010036d41feee6b2b35fc22c457c200287730ff160090089948a0f3e87812daf41fc0807a8a9fd80fd4b0040e632509e67c1f88145d40520e95c8224160006b480e601089460d6080561450787f303a5c013f800000016cdf4fefb800046f8100030800218900d8a80676c0007ba4083f0340000b81021edf6c00001a73ffc3e800207c10c27a0c0bf223a08dafbed50f1e4ebffdd1a1a244c844042330803c198f5b333f07100000170423079c1b821acc9f07a02071ff02cde00fd706d6000333bef0509a82a2f800014dc032259042a214cac06ddd680d78e278c9cb957f4ff33fd8a31d80011b004000083fdd04167d84fbf0280883fb3340908f407c46524192c0a0c83bb49c1c113e7ff934156b84efe7ffc2e5f31633a70184c2baf4a800aa7c359801fc0001e7e6d04d62e92d11f57c325340703255093e3eda020361798c4b06207f4f82814e048630e7001c5001812003dc034100db1c0021601b380521342a760060d9c6f378301e206f800a0078c66,0xffff7074dfecfffffffffffe398efe7ffdffffffffffdabfdfdfeff8e5f6d7bfdaff7fb43bc837215e1373ffe577ffffc03ffffc8781c93fff9dffffe187ff519f78ff673ff4002b5a631eb08233e00f270183fff80000ffffff43bc903ff6797bcd006fefe6a1fffd4c1dbee7ffeee798037f8afe71cfb806017bfbfffe7dffeefffdfffe5ff7fd6f67ef94ea1fffffffffeadbcfffc6fb7bec9ff915ffffefb587bb5773fe781f3af7fdfffffffff87f9eaa6f5cffffdafefa6fcd07cffe04fe7ffe3fff400edb8ffff05debefe53a1d3cf797fff886e3bfbfb53ffef1ef1efbfffc5e3f453fb7d9403ffa087ffe003fffe5fff8e002efa01ef5fffffffffffffdb67ffefffffffbfffefede000017adb0fbc1bfffcc3ffffffd00ff3ffc4b58fae7ffd9f3ffa27e6eb6f8ff4bffafdb39f9e4fc0fe38075fa3f71ffb5bffebffcefeffe0ff83fff37a7c0ffc7f6aa747effffc58bfbf9ffffc0dfffb7d80814df807cdfefb9e040e000000771ff7a03ffffffba013d007fffbefff9c1fffffcfbbcbdfcdfe3fff7effffeffef93eab54f5d4ca03dd3ac83ffbc7dde7bae9ff7ef36bb75f7feb87ff850fe1ff7e7ab56037ffd54ffff184dab61983e0ff17ffffad73e9edc9bd4fff8dfff6fffffd7fff9f7fe9fffbd78dffe5a2ffa41feff1ff7ffffff07fbfffee7efffcf7ffde007f98a87f1b3fff847ffdc1ff43f01400ffe1209ff807fd88003c03ffd9834f3dbffbfc3ddcfff2dbd33bf5e1a7401bb3bf46b8affffbfddffffffe70a4c001ffffffffe97bdcfa7be67de52360f87fff82017fb61ef97dded7fbf8cc54bfa37d765d07ff862be152aadb0bab7b3b7fbae277f7a75f47fe3afac0b00cc02743190bfee4bbd9ffffc0ff7bef95aff530fff77c23fbfbe87fff83fbbffefdff5f3a3ffcdfe3eec1a9f914104b9cfd983c301a04e000277e7b3d7240adbffd83caff001d1f1e1819284d6d56d7ee7a134dffffffff7affd3b1a4ef7bffffeffbfbff9f73553e90eb79cf18ffe02e7c7efffc23fcffff24e3a7de91e4c1fac6cfdd99ff9f7ffbecfa8de0c68077f53d83391,0x2000000000000000000910000000000000000000204000800209284024000000c001c8de802c8c000080000003c00003383a00c0006200000000000000000080000038000000610f69cc7fffd8fe7c001fffff0000009000000009800032aa800000000002b0802018001110e3f000150000000051f88000000180000100000001a0080000001020000000000000002430003900800000068a00000042004000000000e0c400020000000007004000000000000000001030000000000000000000a0002430000fa004101a0080410060000060004040000000000000000003a00080c04826a0000000000007c00000000012c5104b010000000000000002498001000000040001012fffffe0100f040e4000000000000280000083b4a0050800000c0000000149060014000024c6061b000004400a0000800000400000000010000007c000c8583000200955800000000014040600000000000024000b207f8320104602001ffffff88000801000000000000000000000000000000003040200000000000810000000002800000000000000000000004100008000000010404000000140000200000000185400000002a00000018004000000000e800000080021214029000000001000002800000000000000000000001000060100e00800000000040001000000000000076816757800000000000020000bc0fe07e000000000ff80004000014000600a0000000000000000000000000001000000c401903100000000000000000000cc00000000000a000000000000000000000000c008000010000212804040000000c000900000079d41ead5124b4548004000000800000008000040000000000001ce6f4000044260000000080000270000f0000000404040700000000000000000005c003200000000006ebefb4630000002d000809cc58800000050b524000000000fe02e0e0000007b29000000000808000000000800000400110840000100400000080284021100000000003818200000000000000000058000e00060018000000000000000005420119100800c204008,0x0,0x0],
[0x800000200000000c000000000b104154c5400001000012240a3c0508000800000000000001c800908008000000000002000000000000000002002001000000000000803000200000010006200c1ff0d8fe6c0007ffff00004002000030e180006000000000000002800040180000077bf00000000000004000000002000000000000000200000000000000000000000000000000000000000000008400000600004000000028000108000000002000000000000000000000002d60003000040002080000000000000000a0000000000041080800006000020000000000400000000320000100000000200000000007c00080000000c010030101004000180000024880000000000400000001ffffe42800000c0600000088000280002103b4a010008000000100000000004000001600040001000000400a0000000080000000000c00000017c000084830c000082000000080010000000000001000b0000003007f8700100002001fffffc00000000000000040000000008000000000000000000000000000405020000000000000000000000000038400004100001000048000002800a02146000000000010000112000000000040018004019800000100000008000000000900000000000000280000000000000000410000000007ff00e010001000000000000280000a0000000006716800000000000020000000000000000000007f80000000014000600000000000000000000000000010010000008400000000000011000081800000cc10010000001834c800000000000000000000c0000000101000000000000000e00000d00000079c4002001003080000040080000002002004800900000000000000480000044000000000000001254f13c200000240400070000000000000000000000000000000008022007a0030800003fe00801c0180003000000500000000000fe00c06000000f80904050000000800000000080000040011080000010040000008028000110000000442180020000000000000000001800060006001800000000000000001d400019105820e006208,0x907b40440033004352c63ff01800818002000208720200000295006080c010c00c432ca4d04000d0000c07842091c06a01c000000400373fe309809a1e78b0004013001bcf941044834241094bf3e00027019032180000b378009118000406768693aaac40000100017c8001a050104884007c4019a02c403004008800007884ccf028ef2c4ea40171a8014b0a0df1860001a29300a2c3f810034aa97300282039b9adb863f3d760c40007f0200800005c8957e1480232487ee05294040424000020061070804a9b8fe7ff5d64101ac5e2a2006047ff19426001803f1c00001e003f380000803fbfd97d80020860709000013e01f09007ef081ef0c2a88f249027c420071d8c09051bfeacaeae00001bc700fb01d80088294007fd5e311018001f00404605ff00a000404101808018800001f9e6ff3ffb8275ea150e96003f86106c63ef13ee000010c017cf00000554402184404480000005403ec9c14c1ff7fcff8068ffec407dffc000000771f802133f006201c03900441788f18040801a001c1e0820ce822ba5dc0488002e90eaa44408001502ec407c2fb482a58003e9080000908a0f1e80012dd0b803ec07a8e0d180fd504007c47ff0fe67c7fffec5d7fad73e9c82a554aaa09480fd1bdb14601147c4814405029282000012f800000006cde48105f800411d304ff5ff81e76fe98a97a72001f807fc81803cbf00008ffe1208c00000273f8032208000200203a1808310cbb8dbfbed0247e6fdf5ff1871ba3bc20003800803407fffff33e07003000400080079c100e080480002025b2b882cde0d85406d7fbf0cc1401001ae220240006111e9454a4c454a4c68020808aeb0760bd8047000042cfc02013f97b80e00020000fc0ff80860583000308d008000000908f7d800002c090b000081bb49c1c030877f91ff85fe4e7ffffc00a00480c2780782c3a41a00029808018009e0000180100306294a83b1f1a2dda60737c0142600c502a1c0450cf5b46a0ff4f816a90eb2052201180703d9980000120c04300000023d9bcf92d45642a6c066101c6d3200b5486cc000a09f8c66,0x8fb09a00080000000003c6704e0e2012a08000bdffe0000000000229203f100000002b883721215370101a0800000000013c4244484000a00f44608000fe09407464002bcfb00c949ef09400000f000001000000004000006800100b1800000455000008500000000122452f2ea0000b800be601c3800fa80003c1ff86201100000001a00b7c0e47cab4c0000e7001100008ed0004036a20040608801189000000018c04001f38151808800203ffa360000c142c002000018009d3c3dbfb0380002f8f7e1564701800000a0fe03a0d1cc785380000001900000040a000e047c000023f0000002680000df78000003ff801ee006f3800b4e000000000000088399778e2000010000041010000000010cf00f201e0000000780000000080000002b70022003e5fffba30a6376e4320dbb80418000004288010003100024079c2000000e001e0208f37a0001ffd728a0000400000600000000000003e03e008000000000003bf8000200000100007fdec00e4000c30000000000006790020e5742020a400200c000803fb0000c101000208000002440000000008400000080065000040000000007e000007fc000002000a7f0000a8002200010000080000000000000000055a000000007f00000000000020000001000000000a00000000ff1c0800007efa00a88ee04fb00000061890100400401cfe0038005c00034001b80000000000807fc00004840b4e0402000000000062300124041050a010000000030a044414488844c1500600000000000024daa965c336002633181000000460a00017800082001d92800000380b0e1a50007d3ff80008000000000001008101050600400004000080040010000074800007800bb80000000004140002000000700000333726030827d0641010e00a0c7644963601c360004c0000000000000000007b633c07f84c0058a0000867c3500000000000000004f0c0900400000000100000250891230800001612900000000000054002600910c10aa4009c02664236c442120d882279c20410010a280801000005800204280012001a7d40600091,0x6f84300b4460ffbcad39800c21842a3889281df78d08001fdd40cb986536c700a0b853100000000e4e13707bc5663f95c03ffec00400c93fff9dfbbee0874f00000000640060000b50212cb080000000000003000000004c87ff02a48004067979490043aff6f0fffc001f9ee7a2e15004038380005000a00e5003743e0009dfe20fd750da1150806000040040120009fffe5d00005d18040ffcb550047fc4564001ba510008501f3af7f80fc077f8000406a80000fddd97a11e6000400801fc005ff8000f4040000000030291e000df652c6012c40086bd86fe000080a3ef103bc100023f7fc00000003ff8079f8e00000665fe0f00000040000e3d5770db6fd8200001c273f6faebc00000000000020000040023ff77d6bf80008000ef000000f800b8d800cfdd81ca30a14021a42f000002000000380200102a0069f780002f939c100c00183fe0000000c000002ba05e3b803b000000028000363e040008000020140003b0000000000028800001ecc01b01b00800003b88000800017f020100040810316d94020000000008030d1ba00140c819103fffd0081800000080000000007550e03800d200061c200800000800000001fe1800020c039000003a280000002122240000036b0002e424001feea01a1ebbfaf84d7c40002d00000003f1321b0002035730000000000004000000000058c300000003000fc8808400100000013f000018c0077694319bc4e1d85e7f7c0d04b6010000bd100064019913044b826bd3359936acb980004c000f8f44801a8208060626771f53370fc19d0202805321607aa2000040f33ebf1002010000004002281400a48098019394c8a527114a01f427e08fac0b9001a800000007c040059000000006b4990000400d0273400c88d08400102fbac3e610f5f30800200e0cc0180000000001818000c0000004000007c04c008000000d40000670000000000000000007c028480f552249f8c837ca91fb3aec5629a8620a0b95f003002954804000000000200200001c43043c0630004400c4050201480a15592f99ff8382cd80000000000000180000,0x907800449a1f004352c64001c6708180020002087240000002a1006290c010ff5f47a4ef2fbe3721002083801a0800683c00013f81810080004004401e78b05049537418c0000fc4814252495c006000270190cef800008008006c437fc000068680003450000100010f60010050060880087c6019ae305fa00604880000700000b028ad204ea60f9a98014b35e100000001a20002a221f010034aa973002820bfbe05ae10078720c50800003f8804005999579eb70222685ee1800210340003fc2007c000be029b8fe7f05d640fe50002821785000000423900ffc0635c00014000c4ddc0803fbfd97d8000086070903f00800010ef3800b4e00142a88f249027c42000000c09051001fafcfe0000000030fa01c400882940018d5ecf10000007005040040330000635cf5e88041800000201e6033007b08027c00e96003f80106c63ef13ee00001f37a000201805545fa18400441ffff805403e4800001c0000ffc068fe00007dbfc00000074e00061300009e03c1c7ffc400770006be00008ac3c1532f4a10012150007ffff7d432e447f6bf35022c4000200282250455721bffff178a0f1e807f283f400007e7a8e9d080fd5b1600003250926465f00144001520e95ed94016000c9480f401081460115ee5e144050092838a3fd20000fc1406cde4800000a8c81810003080f80000098a9021200007c000dd903400000760000000000000273ff880000204191c27a08083c00a0090428b0041e489f4442890200804244222080340000580214070182540100001f9d980208c48f03e62a41477acde8285406d40000cc1400301002800000000120188083000904c68375a988094fe0b881c7053f42c30018a31904033bbb86fff83fc414366da80ac02908c3fb337260308038000040908000083bb49c0320c009f9000000800000000005f000000000001972c1afff28034a00001e0007ffe7d0006b80ad59650820034010100354a00c50020161798c4b00201f435400260094f16200385601c1000000001c002463a0c0000200c2001a0a0d004007c5c202b4ab6023800b1079d66,0xe000180000000000402000810000000000000302540000000000000080000000000c00000d0000004000080000001c000007a7e360000000001000000af96288b00100bc000000000000000000f0000000100000000000090000000000000000000000000000030802000000000000000140000000051a9f800000180000100000001a008000000300000000006000000f410000000000000008000020000000000ac3008800000000000000007004000000000000000000d4000002400000000200000080030000c2000101a0098000808380f19000000000000000000840000000000004000000005f000000000f81a01e000000000000000000000000002480001000000003e0000000000184202000200000000000002000000e44b40050801000c002000000000009000102441f80000000000000000c000004001c00000000001e7c00000000f000280000000007f80600007f83fc000014823f7e000000101ec4000000000000031f0000018000040100000007408f00040800800000000c084804058200000000028000000000000204080000000255a7ba200e40000000020000000000001e00810000400000004a8006200080000000000000000000000041be0fff00000000000c38000000000000002000035c0000000000008000000f804000000800002000238901004000600000007fc000000007a400f03fffe0080018000000000000020020000000022304042004440ae0a100022400a044400000000015006670a0012b00080000160000000000000000000000041290000000d000000000000000000e4000782000060848833414c232c20020000004000000000030000004002540000000000000000000000000000240000000000000000010800244005001004000050001201c113e560200000164e58000201804080c0000000000000000027c358000813f980018204f9002000018000050006000000040000000000000000000000000000000004a028d0004201c189a188298029c0318000000800000000000000600000000000000000000000000000,0x3400001800000000008002980040000000000004000000060008212092000400000000000000000040000000000003c00000080010040002000010000000020840000001010002208010000000000000000cce00000337000045b6fc008000000001010090e0000036090020040000004002be60fd30000020400000000000c4000020400017284502ab480120ff000000008ef00c60be0000000000000004040000443c00040000007f01f80000000100061480000000000129228000000000001df8001a0000000000000000500101090000000000040027fc0275c100100080001c000400000024002000001680001000000100000081ef0800000000000000000200000000001000000000001850000001800000000000021fe0000001802a7000000000000000000000a0040dbb8020000c0000d00000071003d800200000000001000000000000000240001800000000000000000000101c0000000000000000000000000000000100e07f80000e49c0207deff8000770006000010042020a44f00101000000077ff006a404018a2b320a48000000fb60000045c1210000000000000018005ef000003f802092500000b1601844da9600022088e81d005200023780022000400480308528000c00000000000052001b5ffc0000003080000007f00040006e0000fc50178c7680000078000fe0780000260001800076021ec000000000040780800000004e1d800000080c00908b920020018020a0000a0000000244022000000000033000000892544078100000008002080000000041460000000001d803fbf0000000000000800ff80008400320100222200033452d140258800701a0053f0438a558a8000b831b0059fff03f18000000090ac01618c3d8000000000c00400280001000004000000302002004c00000000000200005f0000000000013c03600000081800001600007e7e6d010000305006000000000002000020000000000000000104680e00c800000006faddfbbdc06004022434e9c239cd8000173200b1801231e20610020060311200200000003c00000000,0x8180004c00000000400400002000000000000002000001040000000000002304804b04760000214800042011c0100000000039ba80800040000001000100248400032fc400302c9ca00003f38000000002110000000000000100000b10000004550800010e0000401c00000d9110000400140000001f8051f80401fe062010000000000000800007d40037e0000000000065100038000080000608800200864610021008208000000000000003f8a2200012a300400000000004ac000000038000007001b5404000000000000020000000000000000000fd0000980211e08036fcdc00008000000240000000016800004010000007ef40000000000000000019977800000000000012525000000000cd04f0000000000000002100000000000508022210000278058e58081040c024420418fccfc01575c5d58000480000000000100010000000c00000000280003f80403f809ffffff83fc1800002c0001c000000000000000000000028800800000000000c2e20000020800ef9be00000bc3c15390000000800000800010040000135d4ccac013000010003dda6ba00d0050542900800001800000000000005516240002a440000000020000180000000fead716800080000000003708128100000018216000008520004000004000000000000000018000010721b00802010004e00000001c01f83800026003677bf8800001f600007e400000088b4c001b1c2401623c100002240412000000020a00600190318800000000000018f000000000325aa0004231801888002c80f0380008000000010000000000000000000dfcd6017d8038000240880030009423000000402e010000000100000b8345a8004020004c4002000000001143068020403404018000004800f70818411000e60a0c08002008060c1000016504a00000010000003b633a703802680340fff01024a8001613f98001820200400008480e5520000000102348181240102008620000000000003ffd8ef000000040009c0265d9c90230000039d00009924c128444180008000200000803dfec6ee20140e00091,0x6f04303b4400f7bca139b3f810044036a9fabd778c85daadd810c3186516c70080b85b101000000e4e20806bc5663f87c03ffec3000000001c14700080074e01b2ac8b000000000b7028000000000000000000200000000c87bf00a480000009791aaac3aff7aefffc00020c008008a00004038000500c2000000373fc00015b220fd710d011500001200000080cf009feee5d02005d0004855cb150007fd5d9004002400000000002e2e0074075dc000006a80000d18d97811e00092bcbda00fc5df0000001a024001800829be000000000207283f086bd8400003f0001be0e38000000007e004026825ff0001f8f68000600000f00000000000e3d1770c36f500000061cf3f6eae00005010000000010300100201f77d637fe702100ce7c4b40e8003dd9e0c000000000003741a7490000000000c0004500082a006908007c2d939000ec10081f600017c03fc17a80005e3b003a00000002800126000100000000001200000f80402000000000000000e71b61b00600003b4b000100015fe5f01c1a00001163ae068fff000000009519b000000099003b83c000400080000002afabc67550c03980d200f803c0005400267f02a001b818000001980007703a200000c140000080555b6b0000e424439f2e811a1ebafa7d2c7c00002db8000003e1320b00047b5730004e40007c00000300000018c300004003027fc000840010dc0001ff00001880034834b19bc000005e1d400d0544000000ad0800020a0000444180319bbc4cf6ac38000000000f8e40001280000006004cc763b70fc19d1000085320606aa2128040f306b40000290480800003213444a680d4409010c82060110901d0036006a800030002754e274000000060007c022aa898000000080a72400c8890840000239ac3e610f5f32044843008000800009a81418127fc3c01200000040807802853c00005000007f01600000000000000120022202020dacbf8fcc2c000c020aec7c9e0043a0b95f0030000000000000004002000000002001001c002460c600000000c200005582799e80380c000000000004011001100,0x6f04bfbb64d3f7bca139b3fdde7765f7fffffd778cc7ffedf93ef71f7d16c70083bcd35b1437c800ffc0086bc5663f97fe3ffec0c245b6001c1670019f7f4fafd22b8b98f05be07fddb48006200c1ff0d8fe6efce7ffff0c87bf05e7effbf18ffd2c555bbffea0fffec37e4d188d88af7bf803e0015e3c7fa0060777fdfe077b320fd710d011508291bfe54b3decfe79feee5d43025d000405dff15060fc15d9083856eccc0baf0003eae0075ff5dff8a227fd92a3d1cdb7811f802bc3fbdbf8ffddf1ef80001540401800029be001c57ac3381abbf0603d84017fffbb5faeef3c363b21c07e0000001d9ff7ffff8e97c0065a11ef00c01003010e3d1770c36f501996861cf3f6eae400165051fffffc6af001fc201f77d637fe705ecece67ffe7e8103ffff0c05e798000003741e71900040001033000180a0dff4e6940007fed939000ede1e81f600848301fd972801fdf7b003a60000002803e2601fac3f7e3001f90001000023f3fffffc00e000000e7ff9dfdf1e6ffbb6bf70fffbf5fe578d3c153df317fae068ffbf7ff1044955ba0aab3175f2ffb83d0435aa1145964eeafab2efff8c14600d02fb9e3dbe003fbdaff000b57b8ff800f93fc4df7703a290528c1425c1a8b55576b3780e4246b9f2e993b7ebafaf80c7df5c02dbfff00e3e1320b01fc7b57301adfb03afc7b5894e671681edf01ffb803200fc02701b81fddedf73f7ffe7fbfff777ffdfbd11c245e7f7cbf3447f646deefa9f589f444a46e45c439bffc6ef6ac3818f5b3cc0f8e6a7ff7e876f9de59d4e7cf7ffff99d1cd46057bf7d6a800000000006b4ed1879da7f3fbf9e601600b4839004df18fc73b0bf8c8bd3837c16fbfffc33fffe00480075f440003f7ff223eb9e81efbfcc0efe7dccc890f401e7fbdedbf6f0ffff20448439fd33fd6002007a01b127fc3dff7fbb7f39803ffe40000500053fdb567fe00c067e7e6df8006a9fa3b070aadacbf8fcdad402c4e5bfcf89e0053a4b95f00b02a9549144ef1ef441dd0038119bfdd273c00ff7d1e63661b3e053931f7ee79fe803c1f0574aa59325ceae07ee6e,0x90fb4044bb2c08435ec64c0221838a495405428873380012268b3c658ae938ff7c432ca4ebc9ffff90bfff943a99c06803c0013f3dba49ffe3eb8ffe6080b0500d5074e70fa43f8002437fffffff9ff0fffffd0307fffff37840fa181034eff002f3aaa44000510003bc81d2ff7277577ff3fc1ffea1c3805ff9f8880201f884cdf028ef2feeaf7d6e401ab4c21301860111a2bcfda2fffbfa200eaf9f03ea26f787e91333f450fffc151ff8a00a20075dd8026d5c2e32487ee07ff41404240700220e107ffe4abfbfe7f0fd641ffe3a857dc7e5440fffc27bfe800044a04110c3c9c7fe3f81ffffffe0200800007007fff9a5ee10fffffffffff1c2e88f3c90afe669f9e30c09151fffe9afa1ffffe7bd0dfe0fdfe08829c8018d0031311bb4b817efc0000f3fa1867fffffc8be18a6fffffffffc0fffe2fff200b196b7ff80126c6fff120e17e09fffffffe0268d7fe02084ffc59ffffffd7fc0d9feb53c081fff9fefffffffffc0dffffffff1ffffff18006202081900449408f00040a01a872c3eac20ce8051f970040800efbb6aa44f554ce820d0047c2ffda55eeba69b115054d100073ffe7f2fd0461c341ffc040100fff4a84701fff46c03b2088fc5d6fadf3ebda3e57daaa894c87f1bdbbc60d166c481450502d3820a3fd247fffffc16cdf4fe0384a8cfe5204fc50384a76b0fffffe120fe0047fcfd903758fe47e0221208c07f8180400081c002642ee3dba1808340cbb809b92110560b7401bbdf91ba3bc64003910953c7e70a4cfff0719580081dbdce21a623181000000662e3eb9fa84092957ffffffffff94bf2e786f5804047fddfebff5b7f6ffb20e7038c0f4072742c7c83e9040000cc0001ffffff8a0fffffc0800ddc14617d5f53f3f1018273776f7bfe18042124090f0000dfbb7bc602cc029ffffffffe7ed803c1fe80c49cc7ffc03197fcbffffac024a98fe9ffff818192ffff95655c4f8f5d253407032d2bfd3f1a5138761ffbc5f46a0ffcffd6ab7fbb10e10bbe3affe7ee64022d8c3ff0082f99c9fe4c7fadece081186017fc3e0ffcb55bfddfb35ff87399,0x810000000000000000000004000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600f00000000180000000000000000000000000000000000000000000020000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000020000000000000000028000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000010000000000000000000000880000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0],
[0x90034044de0c000102c640000183afc1560540000030000dca0101788000300000000c004041c0de90a080042091c00001c01ec30180080000c00b0000801010000300030f843f80030033437ff380000000000108000033729510bc800f1e700433aaa440005000013c8092ab505400041b800018a000805050008000000084c00000420d2008600e40100002020180001000801002000880000c031803c020863fa01213c05000040007f000085805014000615c001000368042a4040024030000061070b800000000000001e01020855dc060440fbfc200fc000000a1a1100000c4dc0080000002819c00006010103ff8240010ff7feffdfef00000000490afc429f8210c00041bc000020000001a5a000002000000000001801e3000180000e808000000002000358e5e888400892043f800fc3fc7a0f5e20080003780000000400013e0081f10c7b7cf200000158001007f8080000005403e80015920001c0001e801ec4fffc00000000031f8041018016012080000000008c000008000800c1e08008681848a0004000001680280080140e8001008fc2fbd8008e0001b100000f801501ffb812a004000380056f6000002a409a700ffff7e0f9008808004ead73ea379c17caaa890480201089c00c006c480003c0200820200124000ff1c000004800180000105204fc50000076b0004002123fe004000dd900818844010221208c0000000800080c0320420020000008000c18808b92000070af8f1bb5811ba3b8011158810044847020c33e382100012810100102600200048000000032b880020e2856212fe6dffc154020086258040406187e8ff4b7c67fa008200000000000004f803d0040000dc00010e0f47800ff8600000019800205e0040f80051803fbfffbffe180000000007000000003200020c00000dff97fe4e5803c1fe80008cc67fc05c0058bf0002802401800813f9800182ffff132fd84a0e55240007022523483b1a4010601af20104680e00cd16ab6fb800c00bbc22fdc7ec000001803ff0080c0988964c1fac6cc00000000264320a28b55a6cdaa95df559dd,0x6ff4363b2000ffbcad3980002004003889281df78d4a25521534ca027537c73fd3bcd35b3fbe37214e00087bdf6e3f97fc3fe13c000040000000044079274e402dc47484007bc03bfcbdccb8800c1ff00000000007ffff4c856a6f436030e189f94c555bbfe6a0fffc43610054af23177ba003e4075e333fae000377fffe077b320fd710d211501c0007c0007de00e7067667d47025d3407657cb150047c0656084056e8000faf803a1718088077a0000017fd8c002dcdf7811fad5913c801fcffdff9cf8f46154040000002900fe01a00002797b800003d860235ff00025e0e3fc003203f7f0000200663fff79f8fe80006dbee0f00001000010fbd5770db6000200000c273f6fae401565051ffffe000f201fc27ff77d6bf867fe1ceef644b401100bffbf1ff5d860a30a04031ac660404041903c000400a1dea0069800007ef939c000c1e1020ef300800c000802a3fde3b803b7ffff8028001363e00000803fffe17fe13b0003f1fffe0000e0001ece71a9da00000003bebf70fffbf7f000ff3e1f7df317e7a54affb0000c0000519a000000000003703c04005520ba40067afab067400e00000d000061c000000002c800000a058ff000081f04007717f300008c140041a8255536b0080a000001d06b93b7ebbc2fd6d7d883fedb80000a3f9321b7e067fffbefa91b03afc000004e000005ec001f800032260376700000fddedf73f0001fe1ef8323fcdfbdffdfc5e7f7cff3404660454bd1000020a00028441803deee877e7f8b798f5b3001c0d04800010800024007f1ff3b70fc5fdbc1477d79f1d7a80000000003eab0c1a7900003f8396681600b4839800120400b567594b02f007e80de0abd303fc00000000000000000003f222b499000000072aaa578000000001e7f8c718b0f0ab8c0000000600401de040002801b1a7fc3c017f000001800000000000000d0000ae701600000000000000c4800004000002dbf8fcc8009104001d461fa0010a4b95f00b0269549041a009d0005000200101002c00000021000044610200400200593f998d8380c5d34aa492200000000000,0x898000000000000000000000400620d2a0000085daa000000000028808c008000020000008002140008000000008000000000001b6801c1670218658a1ae40000018f00000040042000000000000fffffc0010000000000000000fc000000280000000190e0000800245000008e00044780000000c400004000000007000007028ad204ea483f1b0254b000000099888800000200200008342ace2002800400009000000000000e0e007400007f8fea80212a3d0020808201002e8000000002000000001e29b8fe00000000005c57aa2000003f00000000000008850000000000001c0000047d96000000800600000010011e000000000000042a88d200f501bd6071c800900003ea8aca0000001850d0001d800800040000000011000001f0000000402008279c0000100005000000003e60000381f0000004e96483f8010040007000007c00000000000000040002004000000000000000009c006dff7e0000000000000000000001fe0000002030000020000000000000000000000000000000000000001215000000018041800000000000100000010020a21100000005054010007000000000001e3c0000100d00000005600000000000000000e00000000000002240000000037740000200000000001400000000075c0000000000006cde000000000400000000000000000098a900000000000000000008000000000000000007e0121074d0000000000000000000000000000000000610000000000000002000200080100000000cc0070605aa0004a31825980c00c00f03a0200c00000000000006d00000000001100000202003c08000000000000008858ca08088080010b00042208002c200000000000000000003f000c414b06a14f13000000004040000000000000040108000008120889c410821fb00000000000000000003f633800000003a74000000000000001e00000000000000000000000000000000002c000c020a289804004300000000000800000045f3624438000000086c90035c00256d024020030000201050000006010080004000000000200000000,0x780000000000000000000fde78500620d2a0007200000de88a351d08010000000000008000000021400f000000002002001ec00001b600000000019f78000000000018f0000004000000040800600f00000000000001800a9580a480000006000c550000190e0002001e2d00008000800004500000204041aa00080001877b318cc0005080030000040800000df00f98892030000000000083400018800000318014a8000a070001e8e007400058020000000000d06020400180000030000000000000000000001000000001f0000000001808b80040005901ca00ff5da0ee00000001c000000004001c0000000007c0005a11e0008000020000000000000f50199e0000000001000000000e0000042000fa000000000000000040000083b4a7ec5040000d0000000000000000081900000418010000400a00150000484000000003e80000081f00084830001a000040000000000000000000000000a003f7e00000080000000000000000174000000000e50051d7e9b2c01400100000000000928011200000000000007eff0000002657febf15afefc88010022000000000000000008ea800447e058001e3c00000001000000001a0c4000000002ff000804b1520001c80000100000480095ef7006239400000003900100000000007ff004000000000000000000000000003f80000167168001f000787fc000037407a07f000000000ff8041900340000000000002a18002000a00420045000080000000840000000835542a100408000033000000605aa00c34c9839880c00c00f03800400000284000001d800192000014e0e400d000003b94400200100300008410c9428020004b000010021b000000038a0040007ff0000fc00000014b0684b0ac00d504280c8890c4018380000000000000d5a94149c410956006004000000028060000e35228003fa0000001fff00000000fe00c06000000000102802590d08a0124000102c000c020a020000508c4b00201f430000000001001000008000001e388000000003183800000006001802f0600226000011000000101050002002200,0x6f84383b21f3ffbcad39bff00004003089281df78d0000121574ca827536c70080b85310000008004e1f707bc5663f97fc3fe000fe7e017fff3df0b800074fae608400e00000000b70290cb0e00c1ff00000000007fffe4c856a02000ff0e1897940005bbfe6a0fffc436100108d08e77bb403a0005010200001fb703e0008000601111082115000412bc0000010000000105d00005d40000f7cb150047c045600404a45ec3000003a1718088077a7f8a626a812a32d8d97819e2002e80001fc005ff9e00f41e8000007ffbff4000a00000020120000003d8600350000005e00b83f3b223f7f0000008263f00f9f8f68000001e20f0000100001003d5770db60002240000073f6fae400000001ffffe00000000c01ff77d6bf86702100ef0000001000b8d800c10001ca30a14001b4660004000100c0381f001dea00698000002f9f9c000c11f000e0000000dfc0002a005e3b803b000007fabfc1363e00000803001e3400100002001fffe000000001ecc01a03ac2000003bc23620004000ff7000000000116000000000000018041d19a000000250003703c0414000000be48a2089040000e10200d000b800000001006c000000005819000000080000003a000000c14002240800076b0000a000081d06b93b7ebbc2784d7df5c02d000000a3f1321b01f8035730000000000007f890000007d8c000003803226fc00000000f00000000000018217c0c54cdfbc000005e1d400d0410000002ffb000020a00236e45c46382201126a8b1a00840000c0d8ba55fe200000c017c0773b70fc19d00000053213d7a80000000003ea01100010000800002281400a4809800300400a560110b00f007e05da000130000000008b8000447903f000006a099214f1308027240000000000000208200a010a1800000000239a3600008002a01b18000000000000401800010288344000d7fdb5000000000000000f8082c0002212120d808c8c8181c2704c50ecf89e0043a4b95f00b020000100200000000150238120000000000000010523308918012101079c7d59003c2e1d00000900054a00a8422,0x6004400004142c6000000038049540542080085daa00201000002081000000004002b89f721908000001a0800400000000000000000000200060000100192398b00000020408000400b00000000d8fe6ffef80000000000680010000000042000040000010000800040080000080040780be021c0000e00048000007000001028a9204ea404000002b4800000006666804befa000000000000501003989000801000005a87fc00000003f8000005888020400020040064010200007da0003a00000000015644ff800400a0fe01a00410000000020422000003f00000001400000000000ffb822180000002010800000000010804000010000000002049027c42080c20c0904000001010000000008cd05f1c000082940780004011000000002a70701f23edd80004100b76a0300dbb80000001000000000003100003ff800602017e04007e01000000000257fc00001c400440000000000044000101c0000000183fe03b00000e0001fc88e07fa002700000000164d0029c10886bf7f0000000000c0220d8523500081002693e040000000000000000020001084045000000000001007100000007f000417e00009037f001b5600008004000000000000800008000000008255509000f0000063800000040004008520020000120000000006cde48000000040004e000000000000098a902120000000008000088001b80001edf600007e264e8033003000111c25000081000063914288000815051444081020080000000000004018f580cc03f20000000000066000000000080002023cd460048040800000000000000b000100287d0004080000000800000541213400180634b4080800000054000000744020000000000000fddc4000205a0000c00000004040003000000738e34e00547322568cb0000000004000100800260001ff7f1c2910000003d4000000000000000017e0007ffe7d000600550000000000920134c00000000011000200010000000000008000010000c00004000000001836d24a000d80200000600000000000800000000c04000400000000820c004008,0x8180000000021000000fde78100000000208004a2540208a340508c008c0244320840000000000000380000000480200000000004000000004462000004000000020000000300c9480040000600f00000000000000800800054370000000028000000000010002001c28442282088000040000000c000004000000008800008206000080008bb098254b000dfe7201000200008009f4020000006100000031800000001000004000000000000002000000000002200000000d40100800000000000f8002080010000000000002001aa2000003f040000001cac00000000007c0000000000000001c000000000007c00680040000800002000f42a88d2000000000071c800001003e00000e000004200000002600082900000000ce0083b4a000500024000000020000000000000000000000000000000000004e960000001000000000000000000840300018000040000000000000000000000000a0000000000000000000000000000000000000000000000c20000004040007794000000000000000480040502000000066900024440000024000000000000000000be4880000002000000400000002080000000000800000200022000081f040077f00e00000001c800001000004b700442443e238000000040000820008000007ff004000000001f80000000000003afc000000167168000001f8000000000027000000dc000000ff81800000002b0000000001000001f2305391428a42e874050444a56a04440000020008030000004000100000000d787ef84880000080000000004000000000000000000000000000ec1b08d000bf8000100100000000054a20235a90acd46c03001c2053bdac21a800004000000000000002222000400000000280000200000040000010400000600204100000040040089fb20040000000c432000080100000002028000000000000000fe00c060000000000005002212128da65300100001000000020040508c4b00201f43000000005ef3ef443cd0218101836d24fc00fc621a400002060018110a0e04c1d984c2400000101050002002200,0x8000001f3000000003ff00000000000000000720000000040008000000000000000001436000000000400000000200000013cc644017fe3298098400000019b7aff44007bc0000100000000000000000003fee00000000000800000000006800000000000000000000000000020000000000be10fc00021aa040fc0010000090000000000010000000ab4fdf0000400010018ed008000180002a88200118908200005ec20007f000000003f80000000115588000002084820000903c7da00fc00002000000000201fffbd6e100dc5600000000000000000020000770e00e1403f3802000000000401000ff040001000010008000000000000000000000000000000000000000000015650500000000032fa001800000000780f90000000000002a7400204000000000000374a0300dbb803e602000000000000310000407fc00803e8e08fe0000f300000002572800020c0000060000000001001c000000000ffe0000000000000200000174007f80000000001d7ffffc000003000000000000000003f00123a048c0081000003e04000aab315b8ca400000005084045400640000004000000000007f041007ffaae9037ffd5b800000000000002ff000451000000000041a00000000000000000000004000000001001000003fc0b80000000800007e06780006fade00000007f8900000078000000000000000000001b80000000000000000400000000000000002a0e23e000a2000000100018088a0000000000054488844c150062008000000008f2540068006110000380040000000000000285e000000000000000000000070080000000000000000000000050914000342209000000000004240125474b190000000000000fc0000040000b0ac057d8c3d8000000000644f3cfb5e805c7be7edc57039a3620000000000000110080000400000000002c0000000007fdb50000000007ffe7d0000c0002594d08201000000101c2600c5000010000000000000000069548042000000800000000224410c3000000042004401020040022a06002200000110034aa402200000000000,0x4250000000200025800200000000000000000000000040203f7f47a0ef80000000001f70000000000000000000383a0080000000000000a000040000000000004000420000000000002701900000000000000000000000000000000000000000000000000000000110000000140600031f8001f80001fe00000c600004000002100000000000000000000002240000fff370000002008002204010000000000080810800000000000000000000000000001000001000300000000000000084029ba00000000000000000001f8d000000007900000000000000800000000000ffbfd9608000000060000000000000000000000000800002000000000000000000001000a8aca000000185000002000000000000000a0000644b58050000000800027c00410000104010040000000020038000001500000000000060400001200000000000001fc28001bf800000001ffffff83fea000006e00000000040000000003f000000200000000000e49c4000000004100000000000ff7f6161e6004800000803fb7eff8000000213540c000635800000002f731ba01211df762b8bf800007e0580b800001fa8128000fd40000000000b1204000000000b15200000000000000400000d1ad3000001000001400000820000000000000000000000000004a8880521b00503f80004e00400061c0007bffc000fc0007a07e00000013f0000000000000000000ee1d80100000000042404100040000040000080000000000000000200000000000000000000000000004003000000000460800017800000055ded019200000000e400027f0000001001000000000020400000040000000080000000000000038ab190b87ff0079fc000000410400000000000000000000000000000010401080000080020000000000000000000000000000000000000003f81172400fff00000ae70000000000000000028000000000000000002000080000000000000000000000000000000000000000800000000004000200000000000523108818010100000180000000000000000000054a00a8422,0x900340449a0c00000000400001802f800200000000300000000000608000000000000800404000de002080042091c00001c000030180080000c00b0000800010208700030f841fc02308334017f38000000000010000003370001018000f1e720413aaa040005000013c8092a3505400040f8000188000801050000000000084c00000420d2008600e40100002020180000000801002000880000c000003c000866fa01213c05000050807f000080005014000615c001000204042840430240300000610703800240000004000001020851cd868440f9f8000fc000000a011100000c4dc00800040000b400007e001783ff82400007f3feffcfef0000000000088000178210000000bc001030000001a52000400000080000001803530001800000008000000002000358e5e088400d02043f800fcdfc420f5e21580003780000000201012d0000000c7b7cf20000d140001007fc4800000054015c8014900001c00000001ec4ffdc0c0000008b1f8041318e46042080000000008c000008000800c1e0800848000800004000001680280080140e80625807c0fbc8a29f00009000000d08aa80eb9812a004000280056e4ac0002a40807007ffb7e079008800004ead73ea379c174aaa800480201089400c006c08000040200800200004000ff1c000000000180000100004fc00000076b0000000000fe0040005d900018844000221208c000000000008080020420020000000000c18808b9200006aa725bbb50019a338000018000000047020c33e000100000010100406618002088000000032b88000082002212fe6dffc1400200860580c0406187e8ff437c67fa448a00014000010004f00380040413dc00014e2747800bb8600000019800000000403000018033376f0bfe180000000007000000001200020c000001ff85f64e5803c000800080c67fc04c2858ba0002802401800813f980018207f0112ad84a0e55240006002523483b1a4010601af20104680e00cd16ab6eb80000033822fdc7ec000001803ff0080c0988964c1fac6cc00000000260300a28b55a6cda2951f519d5,0xff8fffffdffffffffffffffffff4ca3ea9fabfffffffffffdfb5cb7af5f6fffffffffffffffe37ff6f7ff7fffffffffffdfffffffffffffffffdffffffffffffdf78ff7fffffdfbfdef7bff197f38000270193ffe00000ffffffffffffcf1e7dfbdffffffffffffffd7fff9fe7fffff8040bffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffe5dfffffffffffffffffae7ffffffff97bffffffffffffef7ffffffffffffffffffffffffffbfbb7fefcfffcffffffffffffffffffffffff800429bffffffffbee7f7ffff9fffffffffffffffeffffffffcdfffffffffd974bffff81ffe803fffffffffff3feffcfeff7ffffffffffffdb77ffffffffffbfffffff000001bd7f0fff3fffffffffffff04affff7c4b5ffffffffffcffffffffffffffffe7affffbfbe6ff2fffbff5ffeafffffffffffff3ffffff21f83ffff7b7cffffffffffffeffffffffffffffffeaffff4ffffffc00005401effffdffe000003fffffffffff1bfdbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9da7fffffbef5deefffffffffffff7557feb9ffffffffffeffffd1f53fffffffffffe7ff0edfbfffff13a2ffff7fffffffff6ffffffffffffffd7fffffffffffffffffffffffffff800ff1ff1361fffffffffffffffffffffffffffe98e97ffffffffffffdfffc03fffffffffffffff007ffffffffebfff9fffffffffffffffffffffffffffff5efda5ff7bffffffffffffffffffffffffff33fffffffffff5cb379fbfe7ffdf77ffffffff3fffffffefffffffffffffffff1fffff2fff7ff863bffdffeffcffffbbf7fffeb7fffefff77fffbffffbecefffffffb7fffffbbffffffff3bfffffd8b0ec3fffffffbfbfff8fffffffffffffffffffffffffffffffffffb1ff85f7cffffffc01ff7fe3fe7fffcfd7fffafffffffffff01ff3f9ffffff07f6fffafffffff7fffffffff7fffffbffeef7fffffeffbffffff7fd7fffeeffef3efffbe7ffdffffffffffffffffffe7fff9fff9ffe7fffffffffffffffffabfffe6efa7df1ff9df7,0x7000002000000000000000000b10415405400000000000204a34850a090000000000000001c80090800800000000000200000000000000000200000000000000000080000020000000400e680c7fffd8fe6c001fffff00000000000030e18000200000000000000280006018000007fbf00000000000004000000000000000000000000000000000000000000000000001a200000000000000000518000000000040000000000000000000000000000000000000000040448010300000000000000000000000000007ffbd640000000041000000006000000000000000000000000320000000002680000000000007c00000000000c01003010080000000000002488000000000040000000fffffe4280f000c0000000000000f80000083b4a000000000030000000000000000180000040419000000400a00000000000000000c0000000e07c0000848300000000000000000000000000000000000b0000003ffffabfe100002001fffffc00000000000000200000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000146000000000010000000000000000000018004000000000ec5d00008000000000900000000000000280000000000000000000000000007ff00e00ec9e00000000000000000000000000016716800000000000020003fc000000000000000ff80000000014000600000000000000000000000000000010000008400000000000000000000000000cc00000000000a34c820000000000000000000c0000000100000000000000000e00000d00000079c400200100300000000000008000000080000400000000000000048000004400000000c400000274f13c00000004040007000000000000000000000000000000000004e007a0830000003fe00801c0180003000000500000000000fe00c06000000f80900050000000800000000080000040011080000010040000008028000110010c100041800200000000000000000018000600060018000000000000000005400019105820e006208,0x0],
[0xf0088fbb21f70000513bbffffe74403ea9faa00032cffff015b5c2827000003f7747a0efbfbe3f7f215f77fbdfee3ffffe3fe13cfe7fffffe32984dffff821ffffffff7cf07bdff4adde80000004600f270193fee2915acc8d2afd437fc02086869effdbbfffbffffe437c0f45afabf8a024787fe78fffdfbfaffc0ff9fffffbbc4ec6065186ab9ff1bfeffffdfdfef66666007feffffff77ffff0006080138908781dbdec3faffffc141808bfff87fefef1559ea30c40200861829bfbc7dbf8ff8001ef8007fd40401800000a1fefdf7fae4785bbf0c6be5903ffffff5e40efcfff3b23ff800000001fc3ffffe061f800015bffef00000000000082800523ffd0399607def0097fe03f56505e00000185f005fc09e00029407e707fcf00e7ffff07f70737fc3effffc0010337ff4360dfb8000903f0381f021fc07f0648007fc0202007fef1e020ef3840001fffff8a7fa9c400007fffffffffdf01fe06c3ffe1001e000013b0003f200000000e07fbfc271a9cadffffff847ff73fffffffff7ffbebf7df689e3a04affbfffffebfffc217febf1fffeff37fd002fff71fffe6ffffff3ffffb10047effffbfffc7fffffbfffffffbf658fe3250edf3eff770000b1520c95da67eb65557f0b78dffff438239ffe1e047c687207dffffedb801004000000ffffe7ca8cefbffb03ffffff894f6716fdffc01ffbfff82efc0277bbfefddedf73fffffe77ffc3e3fcdb81ffdfc81623cf23a77f746de42e8f4075e44a3ee45cc5e6cca76c1538638fff3000030efffed74ca37ca599bd8bcc8f03c62fc147784df0d0fddefc192003feb1fff790a7fbfb90000000000010005a311fd52976e64f9010018a25bfbc023fffe0060b87ff0079ffffff2255f4681ffbf35ffae7f8000004001e7df7dfb5ee85e7f72568cbffdf3f7600000080181a7fc3c017f7f6338083fa3ffffc0ffffffdbfef01fec067ffe7d0000e9daa7b5f1aedbd33035d2dcb7c1eda28196410c74800200b42069548047ff3ffcc3c5021813fffffe7fc03ff7f2767709b38252137a26f86e18a07132034aa4122355e06aa6b3,0x40de0800420040400001800a00000000004030000fc8000978800800000000080000000000000080042011c00000001ec3018000001c54702000008000000000030f84000002000cb1cbf38000000000010000003372d500bc800f1e700001002440000000010c02b0a2505000040b8000180000000050000000000004400000400c0800200e001000020200099998008010000008800000000103c0008607a00213c0000001e8e7f740005800010000615cd0100820005d640430240000200600700000000000000001e00000000018680000004020fc000000a1a1100000c4dc0000000000003c00000000003ff80000100007ef001eff000080000008024000200c00000bc000020000000010000003d0000800000180003010080000e80840000000000005ce580800809f2043fbe6fc0fc38075c01d80103580000040001001001fdf10c017c0000000148000007f808000000000208000013c001c00007c01ec4f80400000000031f8000018e56052000000000008c0000000008000140800000184d200040000004000004801402000100c800fbc0008e00019000000c0000400380100004000000000040000000409a7004dab120c00088e3ae4ead00002588141000804480200008000c000000100380082820000004000fc1406cde0000180000104004000000000030000002003000040005c000018004010200000400000008003c000320420020020000000c10808b920000000680199000000008011158810040847000c0003c210001281010000a0000202020482000020000820e20002103e6d0cc014000086258040400187e9ff037867fa00820000008080040470030004000ccc00004000478000006000000dd00000200040080051800c889884f6180000040107000000001200020c001fbd6504b64e5803c0008000000677c0000000000000002400000013f980018207ff0220500200000400060000020818124018601af20104680e00c812a90eb0004003380201c18c0000018039c00808090010000c20200580000062180e080095486cc00002000000,0xf80000000000000000000000000258002000208000000000040000000c128c088b85710404000000020080000000000000000000000000000800b0000075e00000000000000000b502100040000000000000000056ea4000000020000000009794000000000000000000000000000000010040000700000400000000600000002a111108231500000000000000000000000000000000000000002aa8a000444000002400000500000010000000020010006a800000286008202000000080004005ff80000000024000000400000000000000000400000000000000000001000000000000000fff800000000001f9e0000068000000000000000003d461a4c0027c428000003f6800000010100000000000000002618b3d43f80000000ef0000001000080001c0000000000040002c00000004100000000000200000e9800000000080000000000000000800e000006100063b80440000000000004e00000000000000000000000000dfe0000880000003c000000000000000000000000000000000000000000000000000000000000004000000000000000020000000000000000000000000efc00000000000000000000000000000000000000000000001800000000020000008000000000000001c200600001eb800000000000010000000a0013210000003573000000000000000000000000000000000002010034000000002020000000018000000c00003c0000000000000000000000000070a90a0220c102000218220012c200080000033ec0d00000000000010060020000000019d030b80200010f00000000000000000000010000002e010000040060000446c02a940111302b08ec059800433100000000000000000000000000000005c000000000000333400000000208200a010a18000000000000008800200400030000000000080100180000000003f00000000000fe0000000000000000000080000000024000001200000000020000000003000000000000000000000000000000000000000000000000000000000000000005005010005008100000000000000000000,0x1007704400000000108440000183afc1560558558a3000020201086080400000080000000041c080de8000042011c00001c0000300000000000200400000800000000080000020000002734234081ff0d8fe6c0118000033704002180030c10000a000204000400001bc81d01a5044075bc8038018000000005002a80000000000000000006000600440100000020100000000801000000080000c0001002800f7864000000000000000000800002001000800000021295a04882004040000030000061000380000000000000000102080518000040f39020000000000a00e000000000000000047fbe020000000000000002400007f7810fde1000080822010080001f8010000000400010101fffffa4a000003d0008001000180003000100000100870000000000030000480000006204403e6000fc7a0f5c008801037800000000010020010001007b7cf000000558000003fc400000000400049c1583c00020001800000007f80001fffc8b000040118026020000000000008c0000000000004000000c400008020000000014800bde40140c00010040020490008e00000000000000004100381080000003800040400000024080001800400001000000004eadf3682790140aaa81f80720008a07dd006c081000000828200001000000308000400800000000000000fc00000076b0000000020fe00000081000018840000001008800000000000010000400000017c00010d078000000000000108000050019a3b80000000000000000000cc104010000010000000000000000000000000e0085b4000006010be2dffc000000000010000040997e8ff037867fa0802000808000004087003000000200000010e0f47800ff860000001880000020000c20000824043673b0800000000010400000000120000000000009ab34000000001fe80008cc007c05c0000800000800001000013f9800182f800140500480e51240ccfc92c014026001d4609b2914a4b95f14b17840271080000000030fc266400000000060008040188e64c118c6c8080000000580c007c20128018aa1d95594c,0x800009a0400004002000000081000000000081000000dec0a351d0a0000000000082000000010002000000000000000001ec0018000000040000000800000000000030f8400000240000003f380000000000000000000029510a4800f1e70020100000000100000000200a40000000403840000000080400000000000000440200046080000000a000000000000000100020000020008000001551403c0000001a01213c0500003ede7f740005804014000615cd01000206040000000240000000000700000240000004001e00000000018684000000000fc00000001e1100000c4dc0080000000001c0000000007fff80000000087ef021ef0020001008027c42800200001040bc00002000000043000000000000008000000020000000000e800000000000000058e5a08840c990003f808fc0000000222150080000000000000000020081f00c0081020000d0000780040008000000100028000a100001c00000001ec4f8000c000000001f8001200ed00520800000000000000000000800016080000804000000400000020020008000028000008fc0fb48000000009100000d8001000380022004000000010020000008001e7004da0601000088001100000080100803400008048000100000000000000003802000000000047fefc14000004000180004100204001000000000000000103000040005c900000004010200000000000008003c000020420020000000000c80808b920000108e0a199001020000011159818040847000c0000000000000935c80006000000000000020000002000820102024040000054e20086c480004200000000000200000000020000001000020004a0000000cc0000000000000000000000001000005c0040000001000c889884f6180000000003000000000000020c0000016504be4e5803c2000000000678000000180000020024000009e00000000007f002205802000000200002002200181a40000000080104680e04c812a90eb00080033c0a01c1880000018039d00009880000006c2180000000000700100c0095496dc00000000000,0x8f80000020084b6a2979800000040030896805a2050000101000c200608128c0000000004000084e0000800000800000000000000000080000800b00000000100000000000001f8000000cb1c80400002701900007ffff0000000000000020800012aac7a00000007c0000020102100020300000008000001000015038000080800000000119580000000000020000800000000000000000014c92aa8a7c0476001002400000000004000800800b80000006a800000c02851114028000080004007e38000fc0029b8000000290000000050c4000000086fda60000000000000038000320007f00000000800000002000000000001f000000000000403968936080000000007ff6f80000a8aca00000000000fe0c00074c02b800000800ff080000000088d801c120000a71a040008000000004110000000008000000000000003ff0ffe811000000e0000020c000002000003b803b000000040008300000000001001e7c00100000401fe000374000000000000000000000000000000000800000080800000000005000000000000000000000000000000003c0000000000002000000200040efc00000000000000040100000020000181832500c83800000000000000020004008000360000000001c0000000000000400007c02002d000000a3f1321b0000035730010000040000000000000078c0000000032000034000000002020040000018000000c001b8000002800002000000000000000602100022020441800000000000008000020033ec0d00000002000000a00002024204839d030b80000010040000000000010000000120004000744003005004000010c4008420000a006405a04d240000000000f1b00000000000000000000000014f1330000000333400000000000004000000008da961400000001fbc000801b1800000000000000180000000403f000000000080000000000000000f010a8000000400000000010008010000386008620480020000200000000415030cc200000000000000000020000000001000020000400902908022a04280000010060140600091,0x7370044400b4958480000000030041540545a205000000000000000536d700000000000001c080de8000000000000001c00000000000001c1670200000000000000080000020000000334a34081ff0d8fe6c0018000100000000000030c109796000000000400000b08040180004075bc00380007000200000015006000000011028a92040044000400000000001099899fd000000000000000400007c0800000040000000000000020000000000000008020000000000400000000030000300000010003800002007ffbd640010208051a012040f39000000000000001e00300000000000000004000000000000000000240000ff7810fde1003d46104c00000001f8010000001400000001fffffa4a0f00000007440280000f800000100000000000c0020000003000040000100000040000000004608800220069827f80000f0000000e00000007a00f000000000006000000000000000020000158000002ffe183fe00007f80001fffc000000400000003000000007b8000000000000000040000209761852b5000000001000019a00000c00000000000410000000010000000000000000380000000003800000000000000000001800f120c100001c400000f3680010000aaa00b00000000001d06001e000001785d000000020000030bf80000000000000004000fc000000768098e900000fe00000001003c8084000000100880000000000001003040000000029dc0000080000001bd100100000050019a332182200126a871800000cc03820000128000003500642541350b400000c0080020600020000000f30000000000000000049e681600bc8098005408002560118902d08b6014a004171000010e0f00000ff8000000000aa0b9020000ca0050004043673b0800000000000000000000000000000000409ab34000000001fe00008cc000005c000000000000000100000000000000f800100500480e512008c9ca2c014026001d4609a4018a4b95f00b07840271080040000030fc266000000000060000040088e64c118c4c85590791e54782c5fc20128018aa1d95594c,0x4000000000000020400000008900000801855c8000000220a34050a08000000000000000000000000080000000000020000000000000000000000000000000000000000000000000040040000000000000000000000000000000000000000000000000000000002000100000000008000000000000000000002a000000000000000000000000000000000000000000000000000000000000009551400200071800000000000000200000000000000000000000023ad52868a20000000000000000000000000001fe0000000000000000000000000400000000000000000000000000000000007fbe0000000000007c00680000000800002000000000000000002400000000000000000000000000420000000260000000000000000000000000000300000000000000000800000000000000000200000000000000000000000000000000007c0000840200000000000500000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000200000000000000000000000000000000000000001000004000000000000000000000000000000000000010000000e3ae00000000000000100000000700000204000000000000000000000000007fe000006c9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c00010d04000000000000e0025a0004000000000000000000000000000010000000000834c848411800a0880000000000005300000000000000000000e00000d0000001000000000001000008000000088000000a0004000000082000000000000000000000000c400000200000000000000000000000000000000000000000000000000008800200400800000000000080100000002000000000000000000fe00c0600000000000400000000000000000000000000000000000000001000014010000000000080000408000000000000000000000180000000600180000000000000000000000101040002000000,0x7000000000ffbdae000000000000000000020020000000004000800536d70080b8571000000000000003fbc5663fc5c0000000000000000000040219275e006087007cf000004ff12900080000600f000000000000000000000000000000068400000000000000000000004020000000000000000000200000000000000000028111108600040000000000000000000001fd00000000000000000000000000086801000035a8000012100000000000000002000000000048001d600000000000000000000000001fe7ffbd64000000000020120000000186000000000000000000000000000000041f40000fff9ff8000100000080000000000f40396490000000000000000803f00000000e000000000f00000800002040000ff5010083b4a000000008020000000a30a0000030400000000003d0004000002200020000003f9f000000de000000000010000000004001040000000000000015000000000000ffe003fe000000000000000000000000001003800000007b800000000000000000000020136000000000000000000000000000003fefc00000004a21100fe488000000fea900000000000000000003e0fc8000000000000000000000000045100000000000000000000000000000000000001e1eb801785d000000020001004008000000000000001a90003a8000000016716800000000000000003c8000000000000000ff8000000000000003c00002029dc2000000000001bd100000000088000000000002000289710000000000100000000200002500640541350b4000000000000000fa800000000000000000000000000002281400ac8098000020000000000000010000000000000000000040000000000000000002a0b900000000822240000000400000208200a010a18000000000000002004000000000000002000000000000000000000000000000000000000000000000000000000000080241300000000000000000000500800000003000000000000000000000000000000000000000000000000000000000000000000080000000000000010000002200,0x60008fbb01f3000000003ffffe70400e2012a00000cfffe001b400021000003f7747a0cfbfbe3721215f74001a08003a3c3fe13cfe7ff7ffe329809de65821ef9f78ff00007bc0300c94800000000000000003fee00000cc8d2aed437fc00000000c55181fffafff80437c2d008dabf80004787fe70fff5fafaffc07c1ffff7b3d5eeea97086a39ff1bfeffffdfdfe766666027feffdfff77eb36000608013bb00001cadec0a07fff80000003ff407fafeb1559ea30040a51115801bfbc7dbf8ff81c1ef8fc7ffdbe01800029a1fefdf7aa20785bbf000005903ffffff5e00efc7ff3803ff7fffb8000003fff000400000005bffe0000000000000800000000f50399607de800000003ffefcf000000185f0fbf001f833d407fe7000ce00644b5f07f78727fc3fdfffc00001377b4320dfb800000000381f001dc07f04487fffc0005fefec01e0200f3000001ffff28a3f80c0003b7ffffffabfc0363e06c3ffe00000000003b0003f200000374e07fbece7009c0df7ffff847ff73fffff7fff7ff3e1f7df281e3b2ddffbfffffe97fd4213febf17c0003300100235d60ff00067ffff07000200007ed5ffbfffc7ffa809037ffd5bf600e6000080606ff770000b1520c15c863e82555400378dfef7438229f9216047c2852001fdffc0b80000000000007ffe7ca88ee04fb0007ffff894e98e97861c01ffbffc026fc0277bbfefddedf73f007fe77ffc3e3fcc001ffdfc01623cf23077f746de42e81405044421ea04445e6cc866c1520638fdf3000020efffed64ca37821883d81c00f03c60fc1477849f0d001ded0192003eab1dff780a7fbfb80000000000000005a311fd52976e64f9000018025bfbc003fffeb190b87ff0079ffffff2255f4680b0ac057d8c3d8000000001e7df7dfb5ee85e7fffffedfffdf3f560000000000027fc3c017f7f6338003f83ffa740fffd7fdbfe701600007ffe7d0000e8d027b5f1a2d9920034d2dcb7c0e5a28196400430200000800069548043ea3cf001c5021813fffffe7fc00ff7f2767709b38052133a26f86e18004130034aa4022054a00a8422,0x6f84bfbb45f3ffbdafb9bffffe74e5beabfabff7adcfffeddbb4c31a7536d73ff7fff7dfbfbe37216f5f77fbdf6e3ffffc3ffffcfe7ff7ffff3df4bfff7f7fefffffff7cf07bc07ffdbd800000000000000003fee00000cc8fbfede7ffc0000ffd4c555bbfffaffffc437e0d40adabf800047bffe77fff7fafaffff7ffffff7b3fdfffb9f2d7f39ff1bfeffffdfdfe7ffefe007feffdfff77ffff00060fc3fff08681fedec3faffff9f8f007fff7dffafebffd9ea3d6c4a59b17800bfbf7dbfcffdff9ef8fc7ffdbfff800029bffefdf7aa21f8dbbf0003ddf03ffffff5fbeefffff3803ff7fffb8001f5fffffffdff80007dbffef0000000000007d7f74df6f50399607def3fefbe03ffefcf000000185f0fbf02fff77f6fffe7075cfef644b5feff7bffffc3fdfffca30a1f77b6379dfb8000003d0381f001dd57f6fc87fffff90dfefecd1e83fef300000dffff2aa7f87ff803b7ffffffabfd5363e06c3ffe00000000003b0003f200000374e07fbece7f59cddf7fffffffff73fffff7fff7ff3e1f7ff3b7fff2fdffbfffffe97fd5bb3febf17ffeffb83d0027ff71fffe4efffff07feabe0007ed5ffbfffc7ffabe9fffffd5bf7b8fe000b936c6ff770000b1520c15c863e8255576b378dfef7439f2ff93f7efffbfd7d7dfdffedb8000003f1321b7ffe7fffbefadfb03afffff894e98e97dedf01ffbfff026fc0277bbfffddedf73f007fffffff7e3ffd9bdffdff5fffffff3477f746dffff8f4075e442bee45c47ffffe6ff7ff7fb8fdf3001fbfefffffe4ca37cb59ffdcfcacf93dfdfc1477d7bf6dfa9ded0192003ebf1dff790a7fbfb802281400ac809805ff39fd77f7ff6dfbd18b7816fbffdb33fffeb190b87ff0079ffffff227ffff80b0ac0dfffe7d8c88908401e7fffffbfef8ffffffffedfffdf3ffe0000000000027fc3c017f7f6338003f83ffa740fffd7fdbfe701600007ffe7d0000ead027b5f1a2dbdbf9fcd2dcb7c0e5aec79fe1043a3b95f0b30069548043ea3cf001c5021813fffffe7fc00ff7f2767709b38052133f7ffffff887c3f1834aa4022054a00a8422,0x907b4044ba0c004250464000018b1a415405400852300012244b3ce58ac928c0080008204041c8de90a088042091c00003c000030180080000c20b4000808010000000830f843f8002427ffffffffffffffffc011fffff3370401218003ffff002b3aaa44000500003bc81f2bf525407fffb8400188000805050000800000084c02000460d280c600e401000020201800101ff801002000880000fff9f03c000f797e01213c0500006070ff800082005014002615c293b5a64e87ff40408240300200610703800240007fffd64001020855de072440fffc220fc000000a041100000c7fc00800047ffe0a00000002007fff8240010ffffffffffff82808b2090afc669f8210c01041fc001030ffffffe7a0f040fd000880900018f8a30109bb4a01008400003c0200035cf5e08849c862047fffffc2fc7e0ffe22a8090378000006f2010132e17c010cfffff20000d558078007fc480000005402ac9c1f93c001ffffffffffc4fffc0dfffffc8b1f80413180a6322080000000008c000008000800c1e0800c48000d020040000016802a44c0140e80010047c2ffd8008e0001b100000f801541fff812a00400038005416000002a4084701fff46c9390088ffff4eadf3ea379c17daaa894c8720108bc60d006c081000402828202001247fffffc0ecde4800180004105204fc50000076b1671682120fe004000fd903fd8844000221208c0ff8000000081c00264200200a0000000cb8808b92000070bf8a1bbd411ba3b8000019008008047020cffe0401000001b35c834a60023035306c20203eb88284092056212fe6dffc140e20086f5804047fdd7ebff537f67fa00c60288080092042e7487e9040024cc00014e6f47800ff86000000dd800007f4f53f200018273776f7bfe180000040107000000001200020c001fffffffffffd803c3fe80809cc7ffc07c0058bf00028024018fe9ffff800182ffff152fd84a0e5d242406032d23483f1a5138601efbc5c46a0f4cff96ab7fbc15c30ffe3afde7ec000001803ff0080d8988f64c7fadecc080000007783c0e7cb55bfddfab5ff57bdd,0x0],
[0x4304044000000000040000184adb08be800000020000fda00cb78e000000024432084000000004e000bfbc5663fc5c1ffffff0080000000000002192000006087007cf0000044a108000400001ff0d8fe6c01100000cc8d2a00080000c106840000004fe6e1ff80b481955230000843c8004018002000205000000001f15b2000000000a6a44004481000020200000000028010fdc20c814c98000003c03200005fe803f5b800f8f3f007c077f803589157800000000040001d400000000700003e000ff800040006b5e425e0100080108012040000000000000000a00000100044dc3f7f0040001f7ff00fe001ffffff80000080800002000f000002000f40000000010000781000000101ffffe020000000000000000001800030000000079008800800010000300004080100c200440000ffdfc04000000200ffb58000000000170100101f1007a800c00000140001003f84000000000020400020000002000003e000400000c0001fc0b0000600180060000000000000088000ff7f0008415142201f6001a95000000001400000000140403ffff30000484a21b00011000000000007e00000000000000000000400000004081f19000080604000000414eadf3682590101aaa800000000000000c1f93f6007c20082800000020000030bf936100000000000040000000000076b0000000000fe000000010000180400000010080000003e2f83c11431d80000037e9dc000414391428800000060a19904019031218222812ffb778100040c1fff00000000000000000000000000000000e00000002000200000000000000001001100000294408a01104a01080000000000000000027003000000000c00000000400000006000000182a0f90000000082224000409884f408000000000500008da9734000000a800000400000080040008000100007c00000000000000004000fe000000001820000108000480e41200006000801400600100000008108121120ea020000120000000008104024040000000006400801800000006001a00000200808180c0000000108042a12951944,0x88fb001f7b49594003ffffe70400e2012b85dbacfffe001b500021576d700dbbcd77b00414080b1ff70000000003a3e000000fe7e01ffe329809de6d800019f78ff00007bc0300c9480000000000f000003fee0000000000005437fc00000002c55181000000002437c48088da0000004003fe07fdf3fc1abfffff9fe0e201c4ec6025000021fc137c2b4fdfdf00ffefe007fef023df3600004000080138900000005ec0000ff000000083f8007f8a620001ea30042a51155828903c7da00ff8001e000001d60401800000a0000000041078503ff79000003ffffff5e0eefec3f3803c00000000000000ff000000000000000000000000000007fc00007f037fdbe071cf3ff80003f57505000000585f0fff02e000000007e707fce0093b4b807f71f23f20e8278000000775a5309dfb8000000000400803fc0310002007fc00f0fe8e0f1e820ef30403f003fffca3f80c000407ffffff83fdf01c086c000000000000003b07f80200000080e07f80027009f0c21fffffffff73fff0000ff709e80111fc013fe06affbffff26bbe04003febf8240000000100335d60fffe6fddf762bfff80007fe007fb81fc7e00009037ffffbf7e0e6000f339c000771800b15200000041a8200040037095ef74382280000000039785d7d803fc0b800004000000ffffe7b5776fbffbffffffff894f6716f801c01ffbffc0000002781b800dc000080ffffc0507c362bcc001ffdfc81623fff3e04240413fff81c850444a1fa04445e7ddc7ed0048838f073800000effffff4ca37871ee7fd5d35fb799f7c1460202040001d80419200000b0cfc78087d803c0a381400ac809805a311ff7a977f74f9900a58a2dbfbc003ffff0e4fb87ff0079ffffff22d5f06dcb0ac8f7ddc3f8c88415801e7df7dfb5ee05e7f72568cb039a36000020000000027fc3fff7fff6338003ffffc0000fff07fdbf00001e0007ffe7df800c45402252138d9bec9fde0000020000281964404b0000201001069548043eabcf001c82000027c77fa7fc00fc672763308b18012118a5f0fb3804781d1834aa403200001000000,0x1200000007a20510000000000000000000000000080014360000000000042011c0000000000000000000000000000000000000000000000000000000334a340860000000000008000133700000100000000000000020000000000108000000004400000000000000000000000000060000000000000000000020000000000000000000000000000000000000000000002c4486060000000a0700000000000000000000000000000284088a22000404300000000000000000029b80014a1bd00000000000000000000000000000000001e000000000000000ffb804000000000000000000000000000000000000003ff5f80008000000000000000000a8aca00000000000000000000000000000000000000000680000d40000000000000000002000200003ee0000000008000000000000000000000000000000000017c000000020002000003b000000000000300000000000ffe1801e000f8000001fe0374000000000000000000000000000000000000000000000000000000000000000000000000000000000000c83c0000000000000000000000000000001f8000000000003f2fc8000000000000000000000000000000000001da000340000004006a10880000006c08000000000000000000001fc14000000000000000000000000000000000000000000000000005c000000000000000000000000018000000000000000000000000000000000000000e00a5a000a0441888000000000000000000000000010000003000048611800a0c80000000000085b408200007fbe2dffc00000000000000000008740ba013022b0102200042000080440012004200000000000000007800ff80000000000000000000000000080000326230800000000000000000000000000000000409ab3564e0000000000008cc6700000000000000f80000000001fff80000000000000000000000000000004000000000100000000000000000000000000000000000000000000000000000000000009000000000000008000000000000010000000010000000000,0xf80003bfe084b686bfbbffffe74c03ea93aa0000085dab017b4c2027000003f24432084ffbe3f7f4e0087fbdfee003a3c000000393bfe0000c00b00000001ff96388b030f841f800200000003f78000000003fee7fffecc8d2afd437fcf3ef00013aa9810191e0000437e0aa58f9bf0243787bfe78fd3c01faffc07c1fff084c2a111548e000193ba93efff801dfef66766007fef003df37eb3600060003fcd0001a352100040ff000007f7ff838000010000615cdc10002000403bfbcffff8007e01cfffc7e000001800000a1fefdf7fae4060f800868059ffffffff5e0f11c3c08323c000ffb800000000000000000007dbffe00007ef001ef0801960900090399600e20c00040bc0a8aea00000001000000c2fe00000007e7000ce006c4b406ff70f01fc307d87c58e5b77fe2329dfbbf8010000381f0000007f0048007800000fe8e0000800e0c000003ffff2aa0000c0403b800007f83fc0b03e0103fffd001e0001fc00007f3fe000374ffff9fc27009c03dffffffffff73fff00800087202eacff3bfe3a048c04ffffd807f8421bfebf3d8000007fdfb6b5d60ff008022089d4000000387e07ff47e007e00009037f001bf618187ff04c03aff880000b1520c94002e48255540008895ef75f8229f93f600001ff7d7dffc000400000a00000007e0184a889004e400003f80004e00000060001ffc7fc22ffc0277a47ef23eff77f000018407b48ebcfbc2ee3d803fffc00803c6ebd75bd57021000220000000014488944c00000460f8833f382efffe0000100010064044024090460ff1ff7849f3d0002000040003fe013e6860e82ffc0600000004004000423c535d2916e26f82404984957f000c003fe0000b87ff007903ffff2300000014f5335aaab55b334000002100739e34e02547372568cbfc65c9fe001650ca030500380017f000001880782e88b40fff000200ef01e00007ffe7d07f02b2afd92d08601920036d3febfd9ffe299f6486633adecde15e812a90cb0000003300703d999c7c905b039b031c8244411220e60033079d7d59727f0ef80954874c255e06a84b3,0x77cfc40000000200000000008327c156c547a2055a254008000918800000005304804b000080002140000000003f80003ffec0c64401ffff3ff4f80000000069c7747cf07be0300c9480000000000000000000000000000000000000000000000c55004066a0e900040020401000000008000000000c1fa010000006000e20100cc0005000020c412c0000000201099899fd0000fd0000014c92aa8a80003208781cadec3faf0000f00000000007fbfeb1559ea30040200001800000000004ff80023000001fdbc0000002900000200000278503f0000000000000002010ee043f38003f00000000003fffffe0000000002400007f7800fde0000000000000080001ff1c800078003f56505000001bcfff01f01000000000008f80100000001f90006026000f82780000000000400200000400000000200000200000358007c0000000000fe03f1f3817c0000000040000003f807ffff800000000015ec000000000000003b0000000000000100002000800200c2000000000000000fe00ff70928011000000005003fb000000000000000040025f25bf800000000840000065df76030007e000000000b81ff8000004000000040000e68000806050077e40e000000000041a000008003700000000004006c0800000000280003fc0b800000001361001fe780006e001b0007c07f891000007801c0000380000003c8801b800dc000000007fc1a10436003000111c24000000f2308000000242a0e10a5a007bee4fce6ba66223028a7138f073400c7d10000d64ca303000000000000000000000005b6000001d8001920cc00b0c1878007d003900030188003100905c2800056080890641812014200fff33fc000000478000002fc0000087ffff80b0ac405504a84000908401e7d8441810e00a0c0000020039a36000000000000027fc3c00007f633800380114000000007fdbf1000000000001820000c05102252120de41300000000000000000001210040000000005ed56e14fff7ffcc3e09c02623836fa4fc00fc63653bbeedd919e5c4f86082260800f102f6ab60238800c006208,0x300001f7b4959400400000000800000000080020000fe04b34a50d76d70088b8573000400000003f700000000045c000013f0080000000000007fff800000000008000000044a10800000000000000000001000000000000000000100000000000000f800116800000950260200f9800004018702020004003f83800015b2000000000a6a020000000007de000000000000000020000000000000003c0000000000003c01000f801f00000747800000000000002848d9b7600000030000000003800000000240000004001e000000000000000000000000000000001e000380044dc007f0040001f4000000001f83ff80000000000100001007fe697680f400000000073ff8004000101020000000000000000000000000000000000000000000080d800000000000000080100c0200003eefc00000077ffc080ff8000000000001700f0100000000800c0000d50002000004400000000000041c00000000000000000004f8000c000000880000000000000000000000000004000017f0008415142000001c52b7000000026b800000000000020da400000000000200001000000000000000001f8000000000000000000000009e7000000200000000000000000001da000740000004004a10800000000000007fa00800000000007fefc17f0000f800003577000000000000000000000000000000000005c000000000000000000000000261e80800000000000037c00030d4e4391428800081c6525dd00100000000000802d71068100040000000000000934cf821e83d81c00f0399f0020000000c200007fc000000000e00100c000000003383444ae80dc438010ca2806115001903a40a28800000c0000000000000000000000000000000000000000000000000800f408000000000100008da9714000000000000000164e0800400080000006700000000000000f8004000001f3f98000000000008000000000002ccbc90000000000000000000008521120a200000002000000000800000004000000000040080008000000000020000020080818000040000008000000000000,0xf000000bba0800020004000000000000000000004000000000000040028928ff00000800eb883f7f000084001a880000000000000101fe0000c00b000007fffe000000030f841f8b52634cb1cbf780002701900007fffe0002d5faac800f3ef97bd3aac7a0191e007c000002a1001bf02433f800078000c01e04000000000084c11028e9295959803a802d4b00000ef001000000100000000a834155757c00007181a01210004000070c0ff000080004014ea8615c21395224886002f80025f80001c40ff007e0003fe00000001fefdf7fae5868f80086fffffc00000080011003c0832000800007fbe00000001ffe0000005bffff0007ef001ef0000008000080024000e2000003ebc00002000000001000000fc1ffffffff81000021ff6c4b40000800000df07d87cffffb80a48c340043f811000ffb9f77c01dce00487f803ff0f0001e0007c000c000003fc00001c05e3fc00080000007c01f8e3e013ffffd001e7c01fc00007f1fe0000021f801ffd0ff40f3de00000000004000008000872026acc0208c000000040000d8041fbffc01003d8000007c2fb48000000fee9a2089d400001ff800078047e0001ffc00fc8000000000007ff04c03aff8803b000000c96002e4485553ff88f20000a07d9600001ff8048720027fc03d400000a006c9e0000184a8891bb0400000000002098e907fe300004003a2ffc3507a47ff23eff77f000000000008c00227e002000000000081384ab9640006021000220000200080000100000000460f8833e00000000000010048c11802a2ca048660830b97849f1dffc2003e6d00381413028726827fc0618461764304666200820000080000000c400100040000c00000f1b0000000004000000d500000214f53300001003fbc00000210208204a11aa1800000000fc65c957fbd650ca9b1d00380000000000188000003ffff000000200ef01e000000000007ff292afd92d0860241340013febfd9ffec7e69a9ea45046a0e00c812a90cb0000003300703d9998388058039b03188004411020e60027520d04472a0522800954874c255e06a84b3,0xf8b400400004b686bfb80000103004154055855ba00001004000000000000000000000000008000000000042011c00001c000000000000000020000000000000000008000002000000033423408000000000000000001337000001000104106840000200000000001b882000402040041c0078000000000400000000000000002a111148200004004401000020001000000008000000000143022aa8a0000008e7e00000000000000000008000000000000000000dc02000000000404000000007e0010003800000000000000001020800000000000000000000000000010000000000000000000000000000000000000002400007f7810fde10000000007f027c429f8010c0004040000000c00001a4a00fe00000000000000007f00001000000000700000000000000000000000000004040003d00020080000000000000000000000010000000007a000000000003f810000000000000000200001580000020000000000000000001fe00000000400000000000000000000088000000000000c000000440000800000000001000000000000c00000000000084a2950001000000000000000000000000000380000000000ffe0000000000b139c100001800000002000010000000000000000001c0000000000000000000000000000000000000000000000000004000fff80000000000000000000000000010000000400000010088000000000000100004000000080000000008000000000010180000050000a020011141810048800000000000000001290000010200020000000000000000020000000000000000007e00000000100000094408a01104801084c4c0081408083022184825900043f300000000000000000000000000000005e00004a005002000326230800000000000000000000000000000000009ab340000000000000008cc00000000000000000000001000000000000000000020400000010040000020001400200010000121002a984d01d258402610c15430cc220bc026000000000060000040088e64c118c4c80000000054000042c20128018800d004008,0xf0000000000000000004000000080000000000004000000000000000028928c00000000000000000000008000000000000000000000000001c1474600007fe00000000000000000b50634cb5c8001ff0fffffc001800000002d502a4802080097bc00047a00040007c000000100000079a0078000000000000000000000000000d522eab215958000000000000000000000000000000c20c80000955157c00007180400000000000070c080000080004004ea8000021295204882280000000030001c000000000003fe0000000000000001098080400007fa6000000000000000000000000800007fbe00000001ffe07c00000001f00800002000000000800000002400000000003e000000001ffffe420000003d01fffffff80000001ff0000000000000001c000003a71a480008c14000000100000038000001d0000007f803ff0f0001e0007c00008000000000001c05e3f800000000007c0000e00a03c00000001fc000000000000001fc000000003c0ff00f0000000000000000000000000000800000000005000000000004007bde4000000000000002040000080000000000028fff81fc00000000000001ffff2000000000000018000000000000e3ae4eadf16a2580109aaa3ff80700000207d1600001ff80400000200003d07fe030806c9e000000000000000000000000768098e9079e3fe0000038000034000001000000000000000000000140003c000000000000000000000000000000080000401b031000000000000000000004c00000000000834c800800002020204820000c008000000ffe0000000f30014e00001f0000003000000000003000000000000080000000a000000000000000000f1b000000ff80000000c40000020000000000000404000000000208204a11ca180000000000000001fbc00400981800000000000100007c0000374bf00000000000fe00c06000000000f100000480e41200000000c000004001c6609a109400000004002000010000080000018402400000000000000000180000000600180000000000000000050000100042a12951944,0x7000000000000000000000000810000000000000000000204a34850800000000000000000140809080000000000000020000000000000000000000000000000000000000000000000000080000600f000000000000000000000000002000000020000000000000020001400840000000000000000000000000000000000000000000000000000000000000000000000001fd0000000000000000000000000000000000000000000000000000000000000000000000000040001d400000000000000000000000000007ffbd6400000000002000000f7900000000000000000000000000000000000400800000000000000000000080000000000f00000000000000000000000000100000000e000000000f00000000000000000f80000083b4a000000000020000000000000000100000000000002004408000200000020000000f0000000e00000000003f000000000000000000000000000000000000000000ffe003fe00007f800000000000000000000003000000000000000000000000000000000080000000000000000000000000000000000000000001000000000000000000000000078000000000000000000000000000000000040000000000410000000000000000000000000000000000000000000000000000000002000100000000000000000000000000000000000016716800000000000000003c8080000000000000ff8000000000000000000000000000000000000000000000000000800000000000000000000000000080000000000002000024000001011102400000000000000000000000000000000000000000000408000000000000000000000000000000000004000000000000010e4f0000000000000000080000020000800000000000415800000000000000000000000000000000004200000000000003fe0080000000007c000000000000000000000000000000f8000400000000080000000020000020000000000400804000010010000000000000000400000000000000000000000000000000000000000000000000000000000081010000000000,0x20000040000000000000000000000000000000000000000000040004000000000000000000000002000000000000000400000000000000000000000000000200000000000000000200000000000000003000080000000000000000000000000000000000000041001200000000000000000000000000000000000000000000800000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000002000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000200200000000000000002200,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0],
[0x7000040008000200043ff00000420e2012a0004095daa000000000028928c00000080000400000800080042011c00000000000393a0000000000000000000196388b830f840000020000080008000000000000056ea53372d502b49fc0000000010047a00000007c081fa8bf020000000000200701d3200607fc0400000004c11028e92c595db3bed3efff801df1066667ff5302023df3f4302c04617c00000001e010100040ff070e0ff03f880000014eaa615c00000020004030040ffe0000000000700000003ff94a194a00ea1a9ab3b87afc000001a60035ff0002011080008023c08000000400800000000000000004001f8000100001008000080000983bd600e30c0007f400000200000000100f0003d00000007878000001ff7c4b4000500101f3c0000000000080009c140003f810002007c088003fff00027ff8000f8000e00e07c0f0c057c03ffc0001c0003fc000800000003fc08000013c00000000001e0000007f3fffe00001f8000000000303c1ffffffffff7fff00000080000c081f00123a148c047eff00000000080aa2b5000000003ffe0000400008000000c0000000387e007f400007e00000037f00000000004da000000000807ff0000000000080c255500008fb5ef7c38000000080000578df0380003f400000e006c9e07e00800000004e4fc000000000098e90000001ffc000201fc080004000200001ff0000004078002bcc000ee3d801623c00800c2cbd31bd500000000000002000000001000000000600080000009b25400001002580640743370fc00000000004be50f002003e6d0cc00000008724807fc0018760fe133366f421033400104624b00c000700045000c00074000007800000003ffffc400000200040000001800c88000000100008404a02141100000000000c00004000200030100380017f000001800780000000000000000100000000000000000039210000001800000002103e2e1cd74118600e7380000001003012a91cb0000003340723fd9844410030398008442588e66c7daded000000000740200e000000e10054a10af72a,0x4400000000000000000f9071dd2d400000000000204a34850800003f24432084ffbebfff000004001a88000001fffec00000000000020000000001fe0000000000003f800000334634000000d8fe6c00000000000000f800000000000012aa8000195e0000b0800200401ff000500000008000c01800000000000080000000000000000000000000000200000100000000fd00000bcfd0000000000000000000000000000000000000000000000000000020000000000002f80001fb00000010003fe0000000000000000020054c40000000868059000000000000000000000000000000000000000000000000002000007ff800ffe0000000000000000001f8000000000000000000000000000000000018b3d40000000000000000000000000000007d87f0000700a40000000000000000383f0000000000480000000000000000001f000fa8000000000000000000000000000000000e0000000000000180000000000000001fc0000005ffc00000001e00000000000000fe0000072422a4e0ffec00c000000000d9041802100000488000007c000180080000000220891400000fc000078007e00000000000000000000000b2504c0380000000000000e9600364080003f000000000207d1006de0000008720007fc00000010308000000000104a889000000000000076800000000000000000383e000007e07e003fffe00000000000009d43198000000029dc00000000000000000010000000401903100000000028a71000f807ff3820000000a34c800000000000000046083cb9f8000200020000000f33800130000100000006000030040040000000000000800000000000000000000000000000000000ff80000000002a0f9034f13708222407377b6a70800000000000000000000000000000000009ad340000000000000009cc0080000008b7f00000000000ffe0c06000000000006002ddadec72000000007c1d1e328ac6609b108422984d05505840261080000000020dc02618388058006303180000000000000003020d044102050202c20130018001c000000,0x70ba0000000000000000000800000000000020000001b40062900000005304804b00004000108000000000003a3c000000000000001c5474600007fe00000000000000000b50634cb1cbf79ff02701900002915a000000054b603ffff97bc0001850000000004760000000c007ffa3800018000000000000000000000000000000000000400000000000000000000000000000000000000151140000007180000200000000000000000000000000000000000139524488200903c00000000007c0000000000006b5a42400000000000000000000000000000088f000000000030000000007fbe00000001ffe07c00000000000000000000000000000000000000000000000000000000600001e6a00000000074c2b8007ff80fe0000000000000000000000000a71a00000000000000000000fc00077c00000003580003ff00000000000000000003f00000000005e000000000007ffc0000001f800001f001e7fe1fc007f80000000003e07f8003ffffcf00000000000000000008000000000000000000000000081000000000000a15100000000000000000000000000000000000010000000000000381ffc0000000000fe000000000000100000000000000000000000000c00000000000002e9f9217ff80000008000000007fe000000000000000000000000000000000007e0000079e3fe00000000003c3f00000000000000000000000000000267c000000000000000000000000000000000000000000014488844c0000000000000000064daa00000000000000000000002007c34600000000fc0000000000014e00000c900000000400000000000000080014281200048002010001300000000000000f8000007f0000003a0000000000005288815800041580000208204a118a180000000000200001fbd650ca981800003fe8000000007c07ec374800000000000000000007fffffffff000010000000000000000800000000000000000000c000000002000000000000000018000000000000000000000180000000000000000000000000000000000000008000000000,0x8f8001f70000000000000000000000000000004a254000000000000000000000000000000080a17f7000000000000000013cc6c401ffe329809de6d8000009407400007bc0300c9480000000000000000000000000000000000000000000000c550000000000000001855f2270080000784000002c1fa000000000000f7bfc4ec6025d000e0c416c00007fe00009999800000000c20c80000c000083c00000005cbdefca170004060800000007fca671579ea32040200001dff000380000ff80002000001d4040000000000000008041878707f0000000000000000000ee043f7cdc008000000000000ff00000003ff804000080000000000f800000000fc00000071df4007c003f56505000000185f001f00000000000000000000000001f00000026000e82780000000800408000000000fc000440803fc00000020007c00070000001e0201f300000000000003f800000007ffff8000000000006c000000000000003ff800000000000000000000000000c2000000000080000017fff78dbd15b00c000000003fb00000000000000000002400000002009000000000165df760300000000000000b81fc0000000000000000007e60000a060400772000000000000041a00000000770000000000000000000000008202003fc0b800fc1400000001fe780006e001b0007c07f890000007801c000038005c00000001b800dc000000007fe73f84b6000000111c24000000f2704391428a42a81c6505dd21ea04444a2440a201500639f07700000000000d65ca37823e83d81c00f03800000000000082001d80019200000b0c1878007d003800000000000000018010c80006004001000000820c0bc00ffc00f1b0000000000fc00000055f0680b0ac0055042800000800f5efd8441810e10a0c0000000039a36000000000164e2ffc7c00007f633e70380114000000007fdff0000000000000000000c5d002252120da413002200000200000000000018c121320a23069548243ea3cf009c00000023836fa4fc04fce325a3308918013f04f06282a6880031e034aa40a200000000008,0xf000000b0000b49594000000000000000000000000000000000000000576d70000000000000000000000000000000000000000010001fe0000800b000000000196388b00000000000000000000000003000003ffe000000000000000000000000000002000000000010000500000000000000000000e0000000004000000000000000000000000000603d000001ffef00000022cfd000000000000000000000086060000100000ff000000003f8800000000000004000000000000040007da000001c00f8000000000000000001f15c560000030000f797e00000000770c0001c3c00023c000000000008000000000000007dbffe0000000000000000000000000004000000000001000000000000000000000002fe0000007800000000083b4a007ff00000c300000000000001a0020fff80000000000000000020000000000000000001e000000e0404800001800000000c00000000007f83fc001fe0003ffe00000000000000000000000000007f80000000000000000000000000000000000000000000001c44220000ec50000003de4000000000000000000308c24500000000000000000007e000000000000000000000000000000000400002ff001841b1520000000000000000f80000000000007f921e00004001d01800002000000200800000000000000004e0000000000000000000600000000000000034080001f0000000000000040780000cc00000000000000000030420045bd5602100022000000000000000000000000000080000064dab290000000000000000000000000000000012d000000000000000000e600020200001e389c01accb990a020000100008000000500f0040a00000038a0000007ff000000000000000000000000f28d8178000000000000739e34e0454730000000fc4509fe000000000000000000000000000000000000000000000000ef00013f98000000000100f8000000001920634c0000000000281965094300000000000000000000000000400000404000000000000000800441102026002800000000000200000000001072b42f50bd5,0x340004400000000003ffffff0420e2012a0000095daa000000000000000000000000014360000000000000000000000000000383a00000000000000000000000000000000000000000000000020000000000000000000000000001fc00000000000000000000000001c08009d0000000c003fe00010000002000000000000000000000000000000000000000000000000008000ff00000000000000001389000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffca3f000000000000000000000000000000000000000000000000000007ef001ef0000000000000000000000000000bc0000008a5aaa000000000000000000000000000000000000000070000000000058e583740030000040000002000000000000000000000000000000000001f000017c00003f2800000003f80000000000000000000000000ffe00000000000000000000000000000000000000000007f80008000000000000000001f001000000000703a004007800000000000000000000000000000000000000000000007800000000007e0000d0000001f00000000000000000804000000000002580101aaa00000000000000000005e000001784000000000000000000000007e000000000000000003f800000000000000000007fc0000000000000000000000000000000000003198200000000000000080000000000000000000d0000a0200000000028a714000000000009b25400000000000000000000000000000000020000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000001d0000000000000000000000000000002000000000000000022448430000000000200000000400000017f000000000000000000fff0002000000000007fffff000000004000000004000000000000000000000000000104680e08c8000000000000000000002000444100300000004025000020000001000000000000000000000000000000000000,0xf8cbf8001f7fffdfffb80000000080000001fffbf6a255fde01cb186576d700fffff7ff000000006f7f7bfbc5663fc5c000013ec6c401ffe329809de6d8000009407400007bc0300c9480000000000000000000000000cc8d2a000000000000000c55000fe6a1ff8000001500002008000007dfe071ec0061f803f83e01ff7b32add114d2a6a20c412c0000000001099898000000000000000002aa8a83ec7600001fedefca1700f8f1f00fc077fffbfeb1559ea3dec6ad9b77800000000004fffe38200fc01fffc00000429be000000010078503f000000003cac00001eeee3c3f7cdc3f7ffff800003ffff00000003ff80000000000000000007ffff7ffff67c428071c83ff80003ffffdf000000185f0fff00000000000000000000000001ff800f8fe000f82780000004801608b000007eefc00000000000000ff800007c0000fff0001f8200f300000c0240d7e002000007f7ffff8000000700006c000000000000003ff8000e000003fc00002000000000c20164d0000000000017fff7096801100000001a953fb000026b800000000000240003f83c040000000000165df76030007e00001f87fb81fc0000000037fffe001fffe0000a06040077000000000001da41a340000007705a95a1c000000000007fa00007c003fc0b800fc57f1361f81ff7b5777e001b0007c07f890000007801c000038005c00000001b800dc000000007fffbf87f62b0000111c27fc0003ff7e47b5469a42a81c6505dd2bfe45cc7ffffefffd758eb9f077000c7d00000d65ca3000000000000000019f7c34607b4082001dffc1920007eb0c1978007d003902381700bc809801b175dfeea7337addf02ff0efbb4bc00ffc000000000000000fc002200000005cb0ac00d7266800009884f5efd8441810e10a0cddbb7bc039a36000000000164e2ffc7c00807f633e703801140000000fffdff00001e0000000000000c0f002272120d82cc9c90000000000000000000000000000000069548243ea3cf039c00000023836fbcfc1cfc63a5a3308918412100adf0fb3805f8dd1834aa40a200000003000,0x7b000800000000400000048030892800000000000001b40062900000000000000000410000000000000000003a3c3ffec10101fe0000800b000000000000000000000400000000000003f7c00c000003fff80000000000054b6000000000200018500000000047600040200000000000001f0e03000605f803c000000400000000000001b3b8902fff80000ef66666007fff00340360000000000000000000000200004000000007f00000000001000061580010000000000903c00000000007cff000000000000000001fefdf600000400000000000fc3500fffe010043c0810000000000000000000000000000005bffe00007ef001ef0000000000000000000e27000780bc00002015a55401000000001e00000007ff000fe0000000000000001fc300000058e5800000020fffbf801000fc00077c000ff0000003800000000e000000000800000000000000000c00000800000000000003e0103ffe00000000000000000000000003e0800003f00fc03c1e9b2803dc17fff000000872026a4201b623a048c048100000000000bf55d2000000000100235d6aff008000000400000000000000000000000000000000000fe0001000040002ff000000fffff1680008000000c00080812810002e800800000000000000000004000008000000000008000000000000000000007f671680600000040002000003f00400f20000000ff80000000000000000ee3d8029dc00000384ab9640006021000220000000080000100000000460f88001382000000000002820a01480400501000000000049f1d000000000000000000028606020046018460760300666602022010104c04200050080040b000c000010e4ff87ff007f000000018000000004000000180000000000200000000000200000000000fc65c956001650ca0101003800000000000800000000000000000200ef00013f9800000000000002d90d09e03d33634f03c6e04c512819640843c121320a20000001c0000000300000000040000000008000000004411027a40023520d04470a05220509548f4c20140604091,0xf8f7004ba004b686bfb80000000000000001fffbf00001fde01cb186000000088b85f30000000004e0083ffe577ffc5c2000000000000000000000000000000000000830f80000002000000000800000000000007fffffffd2a001000000ff0000100200fe6a1ff83080000a0000000012307800070001fc1f803fc3ffff00002a1115482a6a000000000007fe0000000000000000009f0143022aaea003fff8607a34000000000f8f1f00fc077f8035880000000de868dbb76000404002404007e38100fc002bf8018004291e000001aa20000f8000000000000000001ee10380000003f7ffff800003ff0000000000007a000000000100001007ffff7fff03ffdbff8000bff800400a9ada00000000000fe0c2e0000000000000000007c4b40f800f8d8000100000000004001200b000007ee00000000083fc000ffb5804000000fff0000180000000000ffc3fffe3fa000407f000000000000f1c00000001f001e00000000007fdfffe03fc1f0020000000000000000004236000000000008495942000001c52b7000000026bbe040000aa29500003f83cfb40000400000000000800007e03801f80040000000000d0000ffff01f8184da0000000008180000000001da000f65550000086e52cdf800002000007fa00007c00000000000003f1361f800003577000004fc000000000000000000001ff8000001fc000000000000001ff000018800340000000000003fd623f0d8f000000000000010000005a144b8a219336193c2588800000000c7d00001290010000000000000000019f0000007b400000027ffe6d0cc7e00001000980ff800443888900780198106402ac20111a04f40fe06da000000003fe000007800000003ffc0007ffffdc00008a0050020c880000001000000000000000ddbb7bc000000a8000002000204000000000800001000782e80000000f8000010001e00000000007f0280010000000002cc9c900020018124118600a6200000000000012a900b00000000027bfdbf800000000300000040088e64c018c0c80d90791831f8cc1800000000054a50a8422,0xf0000000000000000004400ffff0258002c000000000000000000000028928ff00000000eb88bf7f000004001a88000001c00000000000001c1474621927fffe6087007cf0003fcff16b7ff7fc001ff0fffffc000000000002d5faa48000000fffd2aac7a0195e007cb0820200dd0ff066d080000080000018000003c1fe0080000000000000004000000000000000000000008000000000014c90000000000079f800000035a8000000000000000000000000000000000000000002f80001fb0001c000003fe000000000000000000000000000000086ffff000000000010000000000000000007fbff40000ffffff8000000001f7ff800ffe00000000000000002000000000003e000000001ffffe00000000fc018b3d47f80007f01ff0000000000060000007d87fa71a7b7e403440004000103d03bbf00000000004800003ff000001ff007c00000000000000001c0073fbf8000000007c03f0e00003c0000000180000000000000001fc0000005ffc00000001e00000000008000fe800000000000c0248c001000000000d904183ff7540c48bfffc07c0000cf739baff69a20893cfff81fc000078007e0000003f2fc800000000000b25b1f9f8008080004eadfffe0036509aaa3ff80700000207d1604001ff8008720807fc03d00000000000000000004a8881fb0003f80000768098e9079e0fe0007ff83e003407e07f003fffe00000000000009d40267e000000000000001000000000001e08afa000401b031800000000000000000007fe00000000000000558759ab0b8c8a02e6083cb9f800040ffe0000000f3381413000130000002e0000000400400004c880001488081020b80001000043f300000000000000ff800000003b0000020000070000000737726230800208204a118a180224484300000001fbc9ad340000000000000009cc00fc00003ffff00000000000ffe0c06000000000f020040480e412400000007c091c328bc6609a108432decde5dcf8402610c15c30cc21800000183880400063031818000000000000000000000000000007cb55b14d88000000000,0x7000000000000200000000000b35c156c5400040000000204a34850800000000000000000140001080080000000000020000020000000000420002192000006087007cf0000044a10800080000600f000000001800000000000000003ff00684200000000000000200004000008007980c7800000000e000000000000000000d522eab2159500000001000000000000001fd000000c20c0a834155157c0000087800000035a8000308000000000004000ea8000001295244883fc00030000000000000000000003fe7ffbd64001020050c7808000f790000000000000010010000020000000000041f40000fe001ffc00000000000000000000f00000800000000000000000000000000000e00001e6a0f000010074c2b80000fff000083b4a007af000003c00000000000001a9c500000001003d0000000003d0000007f80000ff00001fe0000000fa03f00000000005900000000000000003f0001f8000000ffe07ffffc007f80000000000000000000ff03f00000000000000000000000000000000000000000000000000043e7c0000000003fffc00000004a21100ff698000028fff800078000000000381ffff2fc800000000001000f139c10000e7be00000000258000000000000000000000000000000000000000000000007ff030806c9e000000000001fb0003f83f8000016716800030000000000003c8080000000000000ff80000000000000000000000000000000800000000001e08afa0080000000000000000000000000008000000000000a34c87dc17c27e3ff0fc0000000000000000000000000000000e0e400c000800518000000000000004c080001408081020380001000043f300001ffff000000000000000c480000034f13800000000000415800000731a30404406200000000000000004200000981800003fe0080000000007c280000fff000000000000000000000f800000e80000000000000000801000000000000040000c0000100000000000415c30cc200400000000000000000000000000000000000400020080c00000000000000052a1a950844,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fe0bdafffffffffffffffffffffffffffffffffff3ffffffff3fff3fff9bffffffffdfefffefffdfffffdffff7ffff3ffffffffffffffbfefeffffffffbf9f7fffff7ffffffbffdfffbdfffffffffbfcffff7ffffffffffffffffffffffffffffffffffff7fae7fcdfbffffffffffffffffffffffffffffdfff7fffffffff7ffffffffffffffffbffff7fffffffffff7fffffffff7fffbffffefbfffbefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbbf7ffffdfffffdffffffffffffffffffffefbfb7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbf7f7ff3fffff3fffffffffffffffffffffffffffffffffdfb6fff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefffffffffffffffffffffffffffffffffffffff7ffffbff7dfdfffffdffffff9ffffffffffefffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcffeffcfffffffffffffffffffffffff8fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeadefffdffe7fffffffddfffbfdbffffffffefee7fffffffffcfffffe7ffffffffcbffffdbfffffffe7ffe7ff7f7ffffffff8bde1fffffffffffbfdff1ffffff3effffffff8cf7,0x8080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a01f42500000000000000000000000000000000000c00000000c000c000640000000020100010002000002000080000c000000000000004010100000000406080000080000004002000420000000004030000800000000000000000000000000000000000080518032040000000000000000000000000000200080000000008000000000000000040000800000000000800000000080004000010400041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002004408000020000020000000000000000000010404800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000004080800c00000c00000000000000000000000000000000020490008000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000008000040082020000020000006008000000010000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030010030000000000000000000000000700040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015210002001800000002200040240000000010118000000000300000180000000034000024000000018001800808000000007421e0000000000040200e000000c1000000007308]
]

def colorPlanes : List (List Nat) := [
[0x58a86c50031db78cae001000a030002101064517610654204b50b960ded500020a4128400480b10300b08063c610db19fc14220c7c4bc6185a37e0159000028209c4c831d01010c51dc1861808c28191577c800111ca51b4c352082e41200937fd8111a009ca614014c26414e28458a32141d84857408540a595712b886e02a28028e24d5ad738eeeec690a12880008c85049a00080d704b859c202a3484c120022814161d9a4be0139518a141f8ecfb7e06987d271a35d400dbb111fc0817dedfe47d873031058a67231c46527e19d024217b141a922a1207b1d342a01921b477fac166442305073ca34c94517793cad00e36c0ac0107d001eef7d002d8e800482010540039640e94cd2525578f86400c3fedaa0da11aa220e3f97442511141e1ac29c404cbef9a7efdff000a9002901010f7f7c43d9005dce0846dc380288068f00c808e18e418b7577cd20d93c447fbfba20203a4108a54149b101c4180001bf835dda900900985736f91c6909e0c492370154821f0200b43f908b048455601e23d4a70515010802008cb2f136410a105212aa888f919400304521902440f4e4e29437e808678e0610e25aaa1ccda44ab93781b001e64fef1b9e0722bf84b0e39a2efcabae4f140602fd3010804a80669497482226972ca8000b4191b2ee5c2adb8fd5b4c8502d18b2027d138030143e571af03c213a735633f074e7680108cb8cb5c26416a040043c016855b41a2d1e94c1a1ddfd86f476f6e3fa00a300916975c05526507091150234dff1f98b82a4b42c65d8a02aa0312b829180563c8054406b1185f6250503f7cc0142c846b5c3062a2c45494642b0108051a719cb13117124b9321852225f8b2806987595d004b28002ccb0098460300801161a254b0b3180d13aa3402d6a411e1865684e040199807f7dc22d792336a653a074670011c546cbe340389409880cae85fe00a40b8014100000000d60662b9836fe0347f8026261d1dd23c12830081629f46e2e086c93dbebcd152648a70112232e2826bfcdd98bc6aa4977afabda64a35d25df7a71a739f141faf367ec203b400206,0xb7e4b720a1d64bc88b306bf000818ee4df6fabda023d0644f85832cd6b0aaec0bb2dc5a029d804d43eed3d645967f04c42d04d24fefd57ab734108e737ea2196201d4d1f9d4b00d1221467cc779a98ebf2ea1fa7d7163576eeb0067479d20812203091fd62f7a1f0ff8f2106209dc71fb0066154a565e720b469f54ff691ef0f2305180a784efebb430a17b5929ac638ef0bf5ec7d7b206bdabfc59b5d0d2ce0827a29eec164d0bdcc88499a5050b5cf4999fa9e755e17a29b2ad7cc05bef579a07e88207f516bb71c9dca31401a4da36d40a902c24ca76bb72bcb90e768ac65ed7fa94251bd20204551e7d2740007511f798437e3471215fab0088064908640c6020a7fb807ff1256365bcfe1a7d2f0486e68d3c805cfc9b0b61e88c35f315004777d935a6c616800004011ce3a0090fcf4fa80b218b8810b5228a55595e9081d703f77142e98341868691377f845431ad98f8cfe6f9d0503ed48ab48341042863cd5800185195c5692fe7770fecefec7c05ede8be3bea6807c1f760d857b654a5dfe49a6258347cc7a08ebbee1a3ac823b7eff9ebbffec06e882cf32902b40ffedc49102066fe6f7f95ef68d46f3c657035a2d425fe102923f5e20bc9307ca93f5b53f429939c32ccf3dbfeef7a7f782e8a40300140cbab4d653c96e6cd7e7225113122071dfb78b50760e634b0e53a2dcfaa19fc3bf7785ba5afbd120f9ffd8179f4bd864e906d7700243e3330bab88492cc40002fa5b2eee522a6e35d4449f9d8468a611964aefb679940b807826c13b437b6a39c60418082012009481ff6c6869645c081b7a7a7dcfe6c03428affee7fbef1915fbd2d41e285465f75ffcee91773475cb6d9e5f7f7afece27fee22079f7f6ed3dba0b526780f807cfd5057f479d839395d036467e3b370e0e41768d9e2847bb5d4b8427f9ffd13e0f9203f9ff45d970534933847c3f7bf3fdffd9dfd33b0dddaff0dd726196f55fd7b7c428ca1d2a588185dee119e608565df00b2a8a2438a6f38810d02020a78c25dc445016d40234886973d5bb8b99dfdf0da74da36f2f0503b645949f52037c66401e,0x8061c1af2039ed570c4101804a0020082483246003d29102109709a21b4c7b2ce0ca1f672148306472364b1b1d90844802203042213808030854108000aa218786398101e0443805000302020302d0a40468302959462fc6100000a8200406768516036e100047044c0aad16900289209087014c0204c520c20ab80c0168cc35a11c80030280161f4a2012f59240253080003a8f7d00e68426a5087001c6c2a2001a01c4256e03bdec4ca670c228f0200910090716004240001813c001864400840050280da4f9423274022a911125d460c9e3c30c009435217a1d00e0520181d08001154000fb990577f0391b64013b090102401c871040356df09cddddbe0ffb77dd91000400410944a02016234960001020c08a80100016279e8461a0a5b584336108209010f806c5cc43481624f0fdf2020039a4b800034824a90005600c60004024540c8404010a51375f60101a4889405c8102524c02993e01380401001434a10024200ca0461b2102932022a1e0c00000201a100400c79527598000010d2b5a600108850001000096ac806e5234cd019a045c0f000b874ec5018428321204cd948a10602028405e6000c4e4e01001c281551004002004e940e31820142898a0c10080027e800c01022a08583d7d39040f0801e40214807440120292ec300a002d820220982c081a05900002258ac35d0328e0928e00021a0c402010020220028c2f8f50204003728f6011201205179341a18c00202441bd5001001c20209d0109080800018940000c042deec040405080001500400000008000800020c7c2e110f11f01004031ca103c285975b46701659017c30256930aef678d1b849178c726d1010ce369e870160390b48200fa9102003fba0806890001679aa005410101a700910002811711ea5e0a04410c080248004010002001168790425800200247416043f030a42da23085142e31d40018109082b22002399896281108a3417c041c8cae21adb011c400d12ff95377ce2210048094003461001501d45a47d00411f2563f49409118e4a31b884846b3720f0d2d8e04400e000d7fbbb9fd78,0x40020008500000088000000fb5700a410000900480c8c880010000410080048000110000088233280540b00000004020084000030003471c2408e01880100c0009400010002040028020210034640000000000402000002820008c500612008000000400401108000000488020043cf200082282620a20143d9002a14080008004e8000101000000010800004024010f1ca40010020010001800006000011309f1c02200120004020002400008024100000100008110482004900000000031785a01820000420000000205000808080a80010000200000cc4804c2800dbc0024000000000000c9c508040404800a800644841412e0484d81ca8000201040004000000008c3000010029224000800001048200120004200140500206088800200200080000001010000000010b1402b0000081001000000b01005c11000420044c000381080002180669000000002a280250044020001aa2258024000004000000940200200dae10000a0080000860000040080dc0a2580a9800842002400000000108400000008901004800900068004c022642120028040051080328c68d384082000230008000040000004a21000200d5804000840000190000401100000494b0000100000540000000000004627000286000000001068800000b400aa2010840400c00020d0000200000000042980102000000600000189002400001920f88114710024002a5000380800020000644000003a0e0000408000000400300000304000000050060a02827b000000001800400a800248500a2001000400100400200008400000004800022000800024884008f0800b8008392100400008008001008600420004120c9204008000434a0480054c70150004f658a030b00041470020a0c020024e3b640281200100001a302240a4318000011083088148000580008064a08c80040004400000cf506200ca000004a402100d0000800100608001400001c222c251c2100c461b8400c0028000100000000021480000008200008110000000002000801200000000801005010080e080000000040080020044000001],
[0x39df70911c05b58aa606af30083404f625743da1e258242040f0b0105688c46a0bd5720c3c2801ec9a00c0325800991a5888183dec49c260d9dfc7b182809ae19417603c735c192a1bc758877cfffb5bb1effc5fef6ba0112f50383d5edfe6c09061112204b4a163b04d0016ef8ca1131f3db768d60a4c6f56131545f7ec890ca970ee5848c61b3ad8fd5e550ad15bf38fa03f30235081902dcc38bffe27bca7bebf8ae88852cc01190775831156ecff6add2f8794c12632e45100d3b7a448031ffc8b05306eea4ae0bf8f135ae04406a069e3cf1a762d9230b3e2602e2af5f2b3fad7b35a620200886160fc08e86ea2107f543007959dafee00f77c42e0ef037c7de750a006150c2055b9f276ffd2008dde81f6e9f0c73e8800f9f14e7fbbe9e6b061f52b08f01a02040638ef1830f00080281fa13a2c421500a04911d0b85c11f0f014900a5c78a6d90f817075b848060ff3019e83369f84037c3700019409d3cf1704399a4dc5edb3fefd0202d5f22cad823cf5a660021d180dfd36abd14352423f4b56147bfbeae00b889763a1b221818c6dcb3c4fdde003377dde07021eec10d8235e61fb783fa4087c8c6f10bd9434168aa004ae595df07b8269a97c9d01060e7431a9dc3050b94bed48108b641092080e01432af827e747fc538441be66b25aff6da30ec49c810061d4faff8851b078def7cb140377ca9e92c0651034ddee63db88f64020f848fab18d5cbab3143729150750e2537bbe6eded61767c9bb4d4e8eba6fbf87eff7b37d0d0074b427ffff8f009500988cc8f24370797c7aaea851410a9e6281d09dad4a07a01b44d841f4d3fe544fb63917722783d4d7a0c78d1b524d14de6b403a394002001d6607b320210730021aefc20b16687b22f791de3a051a17374b85f6d1914657b7a85936f0f3f7d5325a228b788813325afdb9067c95842f10810618880108f5153f40d2ba5fecfcd5d72c01f9fc0073dc663fa1105b90022e660186208d3636f6c5b4ccefdd67dcee51ab03cd69026be03b7d5a5d76df78717aa222a0bbf7c45a2d7dd66361258c6f40504f76fcfdbf37e,0x37854109e582efc72e6f81073ff10a4012128c500b480462a0493221400e5311f3fb8d77cb9bc80a86c005631d06360642f8f162c706794d102b8a1b10a7f241af60f502d529c2418014030c37f9982c9c622c080f4401837030890a40080e7a28309b800ca5eaf9928350d101cc8309004e470aa4612d24cbdbc90c21e9f09b8890380821d03319cc40b9efd2fae49640660b70024a24c0ac5a0c02415e2e34f1b0002011610101006880180ad8406f4893db01445012c10008104820240e80fc7eb0281168150b27e200428918752963062000200b106d342f9c100092e0a0813f89280209fdd18959e1fdc50e801183040257e7780e51cad010628aff8e20295400344203f6fc1080f6425e05c10048406c139000420832382008019fb0f280a58990800fe10101107006f1f8bc3810000a009e0480bf32014e623413965f6400f870840325a17690012cfdea12a20181be01a17a233303fb88b041003c001e3cb1204121085cd68a1875d2e82044040054088aa582e0de1c023620901144420ca601218940100174886990a7e9a616c47363c4786a020dc188c0619f08001e4408038201b806bbb8638f85e816426101dfa75401a10a0a3b4e203011006c208821fe408862bd4502b9ece30c5e6c1c11001c1fca18b734018b3dc005d7021b1025228830f4c093087c04710722b386f97e2d8080a3e94910c034c019d903d7038c0192cf682cc0008135e0310064cb8ce318e243e58418124b1253104022a501907000d1260a80440a080f8894843d00122a2a2046489890a2b4120202e47480f9c1500f0308427000d4832420c8f05e036b05623785266814fc26002049030937082802001960b02aea4b6400800f85000da83204dc080280405b69419220c8851b4d17d49802dcaed3e19a0eb7fe5da8763b96e005a349ffe10243180b980045d9405c394678188cd85a83514397c7c40012000fdd70f8013a1017b4e008cc0e01894003174119f60843140000000004a002b11818e038832401e55b00015485f200068100c0d30f104d8a1020671d91a728a026040c01504e909dbd66,0x8060008530008420508f808000008a358d6c9425e002005a1300c00180045439485048c328294d480040a116c471024a0059c70010034025855ef2988085f250494030200030c00950430c43832380000400000001040454ad38012040120013d3c002442c5245194402050eb01900a38004008250301314209841a63000e0816d50390b23d29c008102800103440200000832400031e682e00020000014006480106360e5430600ed090084401a90101802180060a3a410ca2a289424180178900028080eba1000738200040141120804c04a1a200094240004644080a0502400800160150ddfc9b373c21c90133f1000008040168e4dc2010000e207ccb800c80000404a3001290280a0201c04404040081610d0c2820017a000080360021040001008a063801106da21d000a0b8b0000000802b0040000a816e2021407f26c69080c7140cae05e01001038040003e6c870540200a237806c108280830240006c301adb8800100000200080d50044201005308b02988affe18081000052800185958030012a00000000843166020020000202100084b400180024011000800182400010207c7c02400020820802c042010823b4281b011000052240200082200c0000000807400403010002a918600a00600061ffa0817512088b4926a04080510c8c0080002a400181011928321a002c30d90d60002194882201141002004001002460a048010480340d0a5100a85028080664c00100228040000002048020000200420892800ac600243000000003e0000000200500a20010080001484025408788000410240283005001d04b0490021020000009a04846020840406200020000608000008004224000242401401918001001000100800001000186843020000401f2850af260008860ab31a1980d002020100c8090978021a40008200004000000020180001000188c118860012c4006004000000200d618024280008400401d02ac411c2281c678d001080098141c70008008000401010008080000c14400012000008c011081060268015001900018801440722000008002030000000,0x60000200080190000cbf74048820000001700000000420005600c020820801120002300011100088050081c908108000020800060000400080001004102080010d1800020002142042000404024080000010212430800004d82021f00020080c23020006040040420001003054020000108208420000010003000000002020000400210208081010a48180000010418c1002000107087000040002110b02000002661000010204000090800000001024080020091411800f10048432044e00054000000408000832880e0008128000000012440800c80001828840000000c00014081000044480000034000004c000000000800000038008142000008f00120202b10808422428040080a08af0082210000000808400080000a800490c000185000a0000ec00000008711003000004e0019000418a4c8001910c02005818600888a001000005800028002040416500800cc2000004000a00180000000001000600001c10208035e8802011c21805d000d40a040900002000002490002008415812012418684282801044000800401186080000001080000000408b83000109228200000020000718940800005008006504894e000008001801080000002352042440000042000000000072a10282c02000000000000000008028409211000a002d2001310300902011005400002004801000000c40800000220118000004001000002041c400000000040200488001040100000008000000040010000000804190140080150000040000000018400000000000840410292000000200018016042a020018164001c22a0040000246190000208000601082004100228000218600c10004000008005080800000270e002901450000f5041010010603089006020800844610d840200024008000002240943080200010029881106c090240201000080002c0394804320205000008080000002092900000800041670041000000004800c004019000008000000000000000002000040800000000020000000040000000800000200400080000004000000000000004040008000001020000],
[0x76870721f41384a0204eeb804017a5fac7bc3c158acc69bfeb75f6c9fa1ed51100d060006223762d0120527db606724470514f2d60533855cdf5639802a271bb87e3fb9d6d37f93b8cb3947203ed51b02423454d6080017d070a285a6c1f118beee7972aefba2fc9c59ee9bbc600770bc0d39e4b27a50e540dbfaea075bb4beb0cf61d024542b90034b5bfa01336dfb7e2e5b5287a4ae2c3c469ac6c4198fdb3761b0a83a3535ea7226ac6f9134a9377afba1d3e88d3be1d5b622feac096bdd31073f04e1cb28dc931fa700ac11c11402d32022d93f20f4a0d644571b2c5d024021016c4407ccfcc451adb10ea6a41297e3693b7a2dc1f533539a8e29960d4209622a2009a6b86fd3007986855fb16919ae8512e95e230dc00579e8e511d6d39685156e824cc1e1e580bb04a39062310182cfeff5f0e143f500ffb0e744094f30790c286201366055147b56bc2ad30187f748613b1d0bc9502a8c8c5c9c75882892a01a2440ed5b46a10c5415f664ad88001e5a4a1ca50d8f60fdd103c3b070ed289dcfea334509011706b42226d2e108898ecc335a99c0a50980c0060dedf8d28b7d156120522f7c3b971747e1dbc619db599452443102d10e91323bbf02065ffb7736b438d4a9148fcd2c7bd85917ea40084974a80059b00c0f6ffaedf0c6fa9807ebd19cdd3eb5b102ba722a7610fa9ad8634bd6d5c04dc00383393e170e8c0cc9e6a43382037beefd6f26517d0a43e00c07f6c10aacf6bd09c6384bb1fd0102b270506d8204402a8020956636832819f7c35da6a527e611921a25894c0b2211f16cda478902977b6a12b4dfc1cb8a845b915b2c5787ec8bcbfd189801a857180198be3f33a0800f801aa2f6fc2869d7cd490108de9af388ab0c01a2004f2308718aba5e88aae423520e9c2308e0fa74606bfc58ab9a5782f20112a315d96665da036b21c8f8fa485980edac63f9a705446b897140600d08c70a0103e817acd21e843f74386c84d662b4fbac40250d0025c208ab79ef8fcb99bd46c6c0140000a52023331685afe9824b31ec7bc7bbf73f14f0faf18006a0de890b0060217,0x480ae1fab12ba00774d0138e9d0a3a2d48905414795c212d25dffdc61a400053c0ae5d6b948dc49780332882a76046609b7fbec1600c022282e40a80538d21fd5eff96a020f4bf5f1094123208005094ac69237abe6a21e71f0821872e25eee55ff4eb13960d530f4d448b9c3b6239ab0d9125d0d0dd1cc98cdf08a3c13e1908480a360db7315035aba53ab82c53fbbe1a55ce2ce03714159100921082b140361c5b7403f90baefa132aa6032d205220bf763d608aa3a05dd176ac6422d5380dca0807d508aa6918448870a46781034601cd06f9d1aa130248d4866c43834181177d6c428c36cf0a08b0d424da66c02fa7b8eddca82da8ed73c5725c17efb8e0c00ec9890da009012bc9da60158687880731ce0da36101804f1c6ff47800cb91fc21e61cc1a31fc4275fac54b81cc498efce847f480d100f5261d460aa32918472e9728c03e0835f9a4d5cc80a0d141800bc5ce501aa7404e0b8bf048d8ca5a9f44a33804163464b188cc7228c013736587437647100523b90b782889a6a8441223285946568d43820811fcac18042433e6e8f1175249119109901708c2eff7b44804a20ededd90916060091c40a0b95f00881f3bdfb1ce91248a79a54a8281c140ec8813ee5c02dca320062187ad93d7bb783ce5a81e378c14078067f1321c8a18c4d1217d8c8307aa310058c94998df1d2b07663653c92dfccae9da2e486f8aeec11c14c8752c91010375611ceb4e80613d37b0d5efa4da917e751ec11d1397161aa72094aa73a1066f94096ce166008a668bdbde4ab0624c690c8807ee462000d16938300e2e5853344f201e599e6a450d095328a9eac416271080e2e8a4c31462e48c9b51068e0418b164388a20a1202769daf031308f5306fbe6507b4fa00170aaea460ab462b50acfbca04d44b734671087f7d1442d825b216685519bc500ba2c685b1bc770a0a10a7f438c078b42b16f50014021720bb17a39802826117cde221c0481fe20c6e092419f6297045c609048004f7a83ca01831758402d0098017f4638706bda750f1379240f35bc29490e96ca141b003828dec039fbdf1,0x3912bd024a00a097340800be9e10604409d12fda0db1daa480ae4a16d1d2abd11106c21c9606baa0f302006402eeb9e74000c10ad7f55280204a84e28192ef0196a204d222080048b09450ac583427413700c8884e5dc0c40cc5d29c80d20f2bdbd21092022001d4e4221401309840ca00245da0091b862b1403755b2b3db219920148c9e94e29c40ec014a97ca9045040ea4110657b0943485497859e08208009850e133008124000d6d1c0a2d4085f408ac399020d6521ee89735d2e4ad60503b68f1460819337cc0dcf11003c848454821ce42c0b43485650a2578b24faa2507f292942a813b0904405a04a610141035eb4de8324f401641738337962017e0c0461dd880079085840fbd9fe14701e288940c763656caba002006134df046347cd88ac282040e201078e74398bbc070113018101da0a4589734ace80001900b8e671618ac390bdbc43c8a34819bd39920441e877242b24b1d440720cb00ad6191858720721a7ccb14a122420508f0a061a1f7331c60c4309b94af01101f9f0002220683d9841bd19f136e240995018367560a007b96d9e6537484d02410384f4800918820137d013b8b58a8091921cc2003c8c0421720e6a9688dc241df06dd35d02e88913a1713138e73863fd786e7816fb6cadca000fcb1306004406c1806a712260a6542a2c02441856458b8c018439118659d800800ecd80842c034011db2261acd01a105e860c980089180eb97862d7bd12aa40c606b18f71a25c2a4a5b047c024bbe94c309ebf76c6c98040a375da7e8421081e18222567fa7292fdd54600074c16067e808b159d4062e12980d0a9b2940723d91b40c9019424765300c01603474e8832204b3ae0110604841207e2aacefb200c0c22fcf7fc01c14d8901662459a14945551d56bdd73f5628208a811ea450092b25d424b2e0d61240094c1ba877f90080820d84509040140f9120c2510f0617a1730546c0100381a042cd7cdb108b61c46029ac090c538b422a221f123d918228d2bf55d5c19f00478189ef02ec0b03a64104b0944012001bdaa9c203a4441850afa7d2afd44f9fd88,0xc06c02511104003042d680000082000312420041704814105e11001821010000378080000940095c58dc1703708184002a180034000028001a020006ac40000260101020513280904060830da042982d986016079022122302322842530000100000014538161c1011c4054e4455886044068210c0000080729800000400245484e48016008010220040e8404000a0888c0022649000d72882a2001a00460000f13091d444162008cc0d0814c8302320000008064520890a048010800180017830014020bc000080206002cc44417020284883080c00d410110c11083408001c00800405914000145498c2cba4875e8070804000404a080088200080000d088ea30018200110000160860004800208026070961080000154158060120100a184000000430800003036e81189000000c010009c5c24a024003008200001c5000083000284150c5e0006280200149080070050a4040c410000454001a4223000200041060df80008034201085860200044d80480808a2060186600206080406800050000008a02a0000202002420000a4481011504c00240600a2e47b2ac38000012648400101640000044040634a4412020500072fb48a011680e4a450102080200a0010274e0188c06000049000080800020001000300d1038c880c00020026c04164400092035c30504c448694042f20302e409202280060020447802c0a1eb04135c0181c4800008a0011302004b11018c088010a0b01050441002082444022410812c2441081176000087024110200000100200091016213009005800100400b089280a821001024e00080810c0034025005004280004000000203028000040488000080260055000213c6c18311050000842500020000481200105708205c900101000866220862a10000888010481130a0000286801074040a8828080102ba4000000010140013408f20acc000542c28803263020c80f21083450c3b4c49312045239b5c18c5c651d050ac40b00714682d201c20012d44a82230016300466610a099a080112e4a208700d90104050401200a02a044f0470400038020200],
[0x396148ca5246cfd03b3fee7e79030e64af0978348a2714de4a1b96caa102461e7fc16acb169c0ab516011ef3186fb63444cb423e2929bbded6bdf885b50bb25e8975f406986f7ff7e543a8478b17804a40c10b827097c422880a8cf4320404a9fbd2798f2fc634fd80812c2c13d889b5348ec1d46a4a1233a2a66baba0151d0e144473337390940011846e9ea48ca0382b09b6830049c689d9532440a29d205b820c32cfd0944bb2ec0bad714e79100041059a51111044a0aa59908d27146130fbfe223856856c030a4a0040184922316bb0a212f16c9db5b58320815010b1a203005178d911bddabb442b9d48fca7521d7c97417783abc717e8ea8286effa3271a1963e20c47bdb1034a470dc24c860458160d0d40293883787fae0c3e63b4a4203f1e5a2df6ee247d46191075cc0600006e9648ce31d8ec651f1d8fb854b0218708829570c4994602034fff478401f7f0b416ec33613bbe7d83e3c7900ed09058d8d2db961a6e25e3328102d07d5bf513546dc8d52aa57568656adc8801191054c03447e03c7ae960400196010403a420ada9096070010296d8a8d00846b680328208b0a08fe9515b8e78c81fad7b4f31afa6575f80318f2544403a01550354fdd9111401bb58d251939cae0e58880200fa086e759e43271218f54d23ac40a4510088fde630e08dce4180dc2c476a49832088f0292e2ca8d988f60b3a12a583c5b0283de40bb6c8933c82a91284066dbada876dcc7a4b053acb4c3cadeb65d04288017eab52786ad5080832b4692ad4e13015f91440d9c598a51db482a69ac0874d803724d4bd18a34183646121f3978f447b2fa203295f1bd921640464e05c3492804910894e04b000b6977687e2f8616e5098fc33274023f9f46ace1113dcfd0420561cf0c49bac045028fcfa7b3d82b955e04b8280a5a74deb04c898a080a6e441aecd607c9431bc2880d61013082342f06591b2da20dd36de12792c29409d22e444b41a0753b9202b18e0df03f88b9b15c00a03eb6d88b9ecdfcf9307dd83eed3ec00aa638182544509072597c0ab3bc83f9ae5edf88f00a804c218200,0x7aea1ac4102930b74580688f7ff00b57604cdbeff51040814da215d8bc7b070a0c13225652134a167693da615616f20c6caf9a07b7a89fed9d106563590b922fe7a888e09adc41744bc32931a714260ec82104e527b02a888430893f462bf5cdfffb118cb15a88c89289682bee9003f078dc00eb2e06129763e522ff40560946455097a626632e0a51ee440a203e8a097d4228684d79e70b25402846a241000b007b3399108c8a1eee4b2d6a4ac9123f11ca86f7fbf0842daa4b44bae79237839580924fe4474802697210868415a3c018fc5f3969de70d88de401644a3771a6503b9571b3519dc8b3d3d37fa21226023c6c3c836ad31d09dcfbeaedb86f9d8250a0682eee2ce0e6f5c076329eb88117b0c096e6167efe2385a034108c23d0ee7a862d44262c9221b7e7a38601c21f201939e9609103c580eff8a7cad1e6378df8f0c8be193dce1d88f306df6023e0a57422804ec29c7365de02409bfff34ba751f31c0ffdd0a6ff000810047f91f601b912408d0146714021381f0c12e1657ad78c4353d18c15464184eb7ec218805af6cfbc11f2a2c5d0f03582f0d8e69396bbb9bd66c10362d8393c318947b1060321e4689a87b62720f04d2fde12c3fe88283b4ded2cbf1d31a11c818a73f598425d7e7be8e75828680a2027d312fd127c74f6c8b500ef838bab6f4a58fcc40d68063ae520a03241bab10d5d4031dff2d6695ac3b0aebab337468a0972ae012b56d01009169d1400d242eb6b37cf15044715a90f90723517963601068b2108c891b24c0003680115ec822253be26d4dbca0a320e1940574b11310abf01254245bb62a0e68a3bffe12b0598bb3891a41e8391209187a81047fc59d205fd821434b1941256489181498985cefec39d1e6c8549e8642f4d485fdaba8b60ca81c125f3ee4805ffff3355ec58a07e807c9001c193b200128a60307ce081d252854e2d51260415b8eb898000dd9c8aed0f102a990a081c3635bda159312e3d2c1a9740ad5c999156216623e719fcffe6eaa8d081b64127354e40ad5223ade192d197e81865af8756999e40f01b8288dfb8be7f69,0x32083f6209ba109cd080698fbb21259c109d07ea7602f96194a001114c3693670004129572e200660a114478c067f134dbac1c98ced625b881030ff9c17640038722cb8cb386b8742a08025807ac6b17fc920800082051334f00256030120566391d1410d03008f293344b098027fa520ac2f88319804589c00a005804404083b00855151c73c8c0907c51612b257b36a0b7ef6002cd257c801a2278002282d29ac0ac090229b90932402296176ad618764d208e63b050a33157cf7912760180384c1ce799910482102040c6a6829101468c110510a8080a4dc08364a08805d1a95607a42a37100300861131879000c9b12248a0ebfa431812fbe51da81d488d933002310afc823597511c3c0ad11509d35e8f03601d7c63c80185000c60854319c43f106c40524cc08f924d41c4a0400003061ec06b8435db378303580f88818199c68228e330420123a010400dc0d85a6260921d487663020936f6b137086353100500056001dc210817e9031824806083565144d09d0001702824101a5f1ea594030c85c0a851475663c403c64e318388880cfb098ea9f8cc370041044473a2d25972e4e6344804022ca5004c2d17ad11081a9c49ade44da3f9605716a68200500eeec31d6d82bd81ebb795219043a766ff485885bb186f4c00393b444c6410e0d697003e1b932053f1e62367081e0c00f008098c0158009f98b0d086c5019d0e309b3f942025310677524cd53a94a41045250136530908067aa9d903a100814386920c18ee30521d006f90f9688403646ddd649a67e0866efabbb626c6ba0158a0c0c0ba0341afc88fd02430c8648a04504af328a44406caa6f0399292c743f720406ad46118809df983cca801105d424c48ae2e06742086aec22a1ab020180c403475a100582c55d0f20430d43f491b5840782304c087333e813020dc2e74287c28d2fd7935af81f000a6a8ff8435e4200a04242080d0ba0610b82d64010a080a1187efcb82c2810210120400092c90cf83fb3b4064045025530605ad410150820420040e43870b977d2c684260480d00b208b80100600d756c83d83df0,0x487400812fd004200008010000846a4854c2700500100e06010540631040040080696520a10dc100e4a0120f1d0807831402810120011a407cd8620216419358508f00706c10c08ad1c378a7d00014a80623a4644f492a0020f55a1188e0ea83c2c40107028ca20828881590039b010ba7310040110c306c34386ca18a820ba0464180c2088004c6a403bafe9a000041905050084db2ca866101530114ca4424108d06a4ba170644cc971000f014096081200408000c0010000803840488e228000048002c1a2b6df6139819112818d48000e8c60404a024023b7c1b25430a0046400044c4c0cc78bb6808c6296ca0004a5c6309942ce064210408e21020910148440180410304002800a1812502228c0a01191192e2008805380040a01804a5852800f010208d1c19082dbac0290797000809200a1002c0200664680030800640060901100c082413148a00131219008008332000118800bd5040000808771820837a7ffa100000bfd4c885cc0001468680388e388904062800419082448264502a40790834180020a31c2adc001982092242ca05fe7a060002c408110297000003841c181040052a80c2209002d088120012200227d001824a863ae1a84044002792138a40004c5aec16352a544e08008004910f4c00e0049bf8000428010200002c00a1007060010885a2d1a0b04140c507e484419025834040404c400530c2a0ec04012b0602f6d0320080000589094c04120c40f90a50000002361856025e2c00200080004f0124085021a30750c008922007816a0940000c0000012041b10509038f400402500000c491ed200121620285008551eaa0240d00842828000c080e1944890240244a243c18c7b441201993b441218583d361400042c18192a601b5ca1a504b83050a0201b30040c432c0210e00101008580d41460387401129930300010006801050050d581200845bd2508012404d252d00f1a710e08be2602411ea70125c088103d464211a9412c16420280cc089000620008c01005d2888ac18489146700dbcc4620dde9eb49ab250db408246812eede6551033060000],
[0xee8681c22d80169b479e96f186fd5b921042c3e8d1d9861dde30c820689101e72500c0670c3410d86590808e78e7444a5b96a8793038b052db6fd07a0e5d4f615f183198956b8049102835f42323a80c87e10f9691e97ed56472deec1bf8e1989c3a005db7fd9125357e810190117109a014666104f65fb47c7ad7e08211128610a78dede46013f84c463d6b015c03c00a5c3887b02a15467d4fae864052837ea7748881c89087bd2dc828247402f1586e4ac20047afa9e044e033aef740adf8cc0f2a00615bb2094f04005051065aa19c4a386af60f49a4916848c2060071d0848003b89449dbe9a23bc146f2903a838101c81c170406a2e811081063d035cda84596673f2d6d22f42800e04066e86450e044c18fccbb14caed94098540431447079ae2a6b3a25cb191484071103b98e6c1e283738bd98bced68ac37e602f95ae0009659222ff951045b80000df2465371288a2c6183643e425400800c409c7e63220838811809db700259c516205220f8baadebab77a1b7e0b8a4647bb00eee8673a6218a9207a44f8847882b6c61af757a805f03992c442a883867619809788996fe0d0064551d0d12148d2882177a4d3fcca022750cfa20b4125063cc803446b5801023321d844027cbd2e93c059631618817dc87055a50159b090b828132b85d2194e1282cf1e0f2000701000d88f1d2d88e6be0189793b028263fe69ae1ca509c40644249a5843487dae208b60c8605a0022e3a77dad10700812427e88ba12300d574170345c60a0a32f1190d2309f3573f79e661321110ea84abca9129f67249b4ed02eec0fb97b01b80d816506a2240acc9209b9224abd6df057a53496a76070a8b74f9a8dd008ea24bc1580c8430b8000281b89051c111ec188ecc810f61f148320a8914096cf782bbc78c8048390080c72bc104b8f8941900c825125e5cdec20529d0028b6fc7c22bcc09047c29f0d442550012b68d2bff8c1ae00fc2d594d2540609173a110b784ea03c0a2829689520b0573c248a38008190aa46c783cd8347f520c2e01a0505253f6274c86d46c372b41b1e7026eb0ff000c86,0xc7cdc63361d5466776778671c67e9a0a1033b005db6900162ac5204a9ba538d445e37d042e7434cc495c9e9a9a618dc8379681b9e6eb58aadfeed41e388e6e308962b100256a786cf57fec2fd7fb875d82d56b0a7e010175910eacf9202dfa14fafac0d1527b71242104334083bb3f11a529f42cdc41d064283eca00936897a32d462df7cc718f0cf602d12181c0e5364b2bbe87b095e760385126aeaf9119408e1045a1d7515545c7f3102976a8335f774e0080a73038b251102874109153f8586342a84bb2b56d10603f8adc4a473002b96492c208481a3088414162c489b1a03fe96027ccc1ddf29fa03021d174a66791a42301c623920118e590fc7046e0079bfe701e15e41a243a7357e646b3894e2fb0123c12d3344960006c03600ae08693d9e8009c245fc99011823d5ce7cea6c01d1b631c5a0f0484b4bb4b284a3e9270f02881c9b6560c24ec1421c16f950312b03d8d473638c240b614880acb728e8f4fcd708dd59d80a4c5f0ae0dd0880e19a7139a184b40440a7f26643e9bc477302072a823382800021064b2d764140090739bf77892c24308730b5719f9ff8bcb3b807808155646c0379163482876ac5ba3c89f8981ff4debd802fea98931d7531311e823a6d82cf0ba659e53a79c6797181970bb90a55b9303bca8b8f7024248eede7f83463bc49bbbac50f3778e3fc10539c68d4307bc10e08aa2c009bc5d847d68f849e38b680838ebe4ab5f850cc749822e770440b900cc2603e62aa934a8f471b111c4347863c1280e7226f882971236d22662dc4518c4c178bc28bb628e107aaf08b49b7a340111e34d65c000db3060a6d018bc7d02c454dc16c00408a61641b3aca869a42d8dab34cf4071a1e1e6f5025033f00e584126eef8333e2ed8c79f731164346bbaf00b7632b7bb0008976789d8c2685f846499ce8ada4242674633404ac3855bfe11ed703512bcb3c4a4463f86ffcd2f4c0473e7e16e21dc25944c5d42e563fec60b92965892d68223a4a0fe89115dee0225db9d4fa49c6094a2c217bf06a3fc222b935c3f4e1d9e6c4c2cf791768f047d2611cf41cef8,0x20314a16085513a8c0a6eb71e670209066640ba9040781308f1a000fd621414c5a21281ca705c9c992802481c2768a085d41e240414012274b0a0a7db0180230a8f5f4acf0253fe52482e90368ab95fcd2deff6a0e12042af53f708bcdc60b04a0064a3a01cb6634923953de8a6885a3908a137ada41a421821809651baf293109010c092c19a945363040c4440d2141fad79f10005000e806f818c0ea124000e25d53882e23cea2e000ccf002274c90b734c731da4c029c1118cc1918513a815e000dd054224c74f4003db84421208032f390f845a0ae02ccaf16100410ea09232982db699c0232e6f7ac0871404537c186094000071e9bc999e5352b90b70ef07dfc0402540d1a909643a3b77693a11443702d269c0902c81c101482a22ab89a0a40c5900f49a64e62113246055801000d196400b4230a24014438421f4bc4c48601795006ba758044d7ef36409d400a193ec4008a5539bd003e9c3978c94006c45e91aa26dd3c48c4ed67c99fd972e2c10ece85550a56417414114041e2b1227423ac065dae40ea5515005ed019a2420a034048da8ea63068b9c520002920e52e99442a1e4e906c11f953b0229aca503ce0308606c0034594810143a24fd3d0972a07f48a08e028cd1b024000082081893800035fc022053a83affc50ff01b0201e082189805e13a04fbfe3ab21a58853f0a89681f362b6422af816e0a405c6ecec210b29cb45897fbecc0c1605e385056218d0ca08b20ace02a3eca5d47515a9d46581c2024650d018b3d0622365f0d3801c320142c40488e49191753a98028f01018176d41f0d8021c041d89590b9852c0f54f556122a910f12058278cc600807809900095d669c7b2a488981656e1001b640059d07a6d8410ee78940ebc381626b20864025efc82180cc418d8580842110f39c6aa8483fc1574fb465bf4c516dd42580814f8343a0400003020b801d12cc815012ea080b1ac0ef32108442c24a2f14d3e428a284c2380d0764ac089b0274486cdea506923c058d5854c82605a001422150031e4166ce72270c1a4dbe028652d056c298744182a0258e60,0x8aa030a8e62a28008a010080008544466094a412d2a02162002600200008aa10004e55a8d8d80802291e191d0c896011a0681883392aef55206590804924d08d57810a1149d246889a1c02640b0028012d00003120db41980280856420111472100111224000820b00c02c89458302144a45a8140096001bc1878211444004c88000c10003003001801e808eac82120604202150002534910005a00a0468d21401090032e1e821041042838005909148000314d924018043200dc042c42004060382b608060d118a096840400982c10e250c2c073801315100504ba5e1ec14421c800125c823358300400bc00ab409901468c4690070084114861002806380c00100038ac008f2840141880c10910c12e0a804224043444822020b8358049401005405202100928000152e4c20e0222810060418a9601c014b20808601a09439211106908034002a88922a03880302a02ccb400bb8508b845820894301050085f002a12205292a400828028800d02499e15030315a2a84ad82080b889ec424000d8119490904401003226ab3e1012809345470b72e065d6904474602009986c01815c00d07e1802f9002080406c800808be5021a09a80e00303020c40050300c244c24101480640390300048a99a5086b206634158800382a0e5241003470080c04d0104c4640621212080500c4858003204181209100c95008401150118180001019056e08220408680012052c0b0145a0a10814201548a70644000011a090240000a12282c2192a9882658640c94120e2458a0484089127b671270cd021145c5007004528303602024161898824818941212c0230204684566d0689a28000010c0900a0051220050418415b0404a1281c19009aaca2270d0221e111020881408020990cd50bc4a90129046315d3200892b466e040011d301402480304098009a3c320b1a2a62f84009060c0020805601e0ec022ae08014d49401150081022009101010402c18d15138ec0551889c1265746800058001000011011202a0c013810002240090822440949100208041209240a102092421007002806c00b83107],
[0xd9e30d1c5dca3e6c1b59d89e3102250e00c4f00702f85ee5c8df47096603b26c0664008009b1d159e548a3c0819d4a2644a839da183a21fb97ea029a502020bf8c78bbf16046f1126054190b7db3d3db881463bf81ab2b3dfb8ac02e1de6fa0627d4bfdcc363c87bed0da996c6f5a5aa8280a2902699638c1eac5177f426770faf47571282b00462ad462cbfa30512463283b608edeef78ae11ea53461237ae1cc65d83919f12c5dcbe408aa8469d7089075dc9ea4010e83f10a07b40b15d20411ef13980e84403170100a4ac690aadb9b8a5e081c1da45261df811bf046104970804300bd093b92376c43068d7379549ffa0428fc8354a67f6feb54a84dcd1be95c0141cfcc090105d7c420b65ea007b42a600e6081759c155e704a90701013089025ad8f600d01d8054f0e62eae780dbb21418a09fc51494dc36637fa8c01870e09050ba1c0622883ca5cc08395797238fb1a041c251e807483e23f000540094dfc10fbcbc546000800a3e60e82547303fe9ac85e40ab6abb81e3809d1d9000a587c027a001461c386c03bb54923e618b1614918a1d818a7f94159a310027a137614e0580ac9f66845c8fa48f4149504293a2544a1ab099f9e6324148cf6c424e3d82c8680044ef0087937f1f9d6481c6aa00c16bb14cae59874649a46bb3b98e51246314b497fc07bee05796814c557c2d652904f00e84841794e92fe8d015121f5513330d58bcf8c83297ac23f8d10704100588b5fed7ef8b4cd842140de60c56090134f8241914a47f4f14250b38fd90146824f24023875a5363445d138d498004931e269aa5293b2246102e6ad4e7246d22586f70a9f925070cfbfc9f123177e6e380e711364944b68c220746e2ff882435150aeff5f05126842aedc3c9e5e70239447b3fe94109c02f2bd4cc922511b0e000a10af58d8a14302f40782c3d15df19d8bc6825e107859aa8a2c8608271951cd9dc2cc5d2401023aa0a39f8b36fad335ec1f41bf8e49532190088d1a1005f6bff1fd18c1bba1228c0041cdc05293c01006c61c06c1116c4026435831cce904a03856220539a56c63ba738e,0x8d6844125640b22c50a89010000c5538bb2d8689f67a2501242c1ec3068dc5e782c967f7f9c019014af550932000c44b12594e24c6ee9ce3502a27f89f602d583cd675708c8ffbfb337d18a58a2f986c2e60a08511f7ae6e280787f2a00d1ff752c9b9b608a86b9445c657245df10509e20944f34270f99854b4adc30f5c04cb49060f0589bfbdd1a1af069588951ac1a443f4d8cd6a28a1a6b3b3f9f70605da865e3a60ac99086be3551826ace55930def76f8a80ede05c7b012c612a986c04b35d8827bf7d13a1b81dfd55b66434255e0b91df0a556b178368148a3c6c9e185b5658a4df5519b033f5c32c90913ebc53fc379c0874c4d7a4010f95a32f6abc820a6bd712c39fd37a179880bc3f7862719497080530597b8201dbe67051e34c645a37bdd5202e00965bd1ae538705814bb295fc0837d9fa41f21d3597a8caba7afc48cb7c1e36e08094bfc808bd6949e42f30b35ef2006ca7c0c89186812008078330df9ffaaa82045338ed6d762de722358172b6a0911b224c34461581246448b19cbc8331fec1d0d3b306696694424103c5642491bc229c2eff1ff04520de649866f3fffe071e336d6b5200d50b8b950f823782de501ba79041d88a1cd6a563acbd3b3bf4094f623ac050a4e62f8bbf68f76a40174452416c3727ea0560d704dec8a9fe1f3844d4772256245c44b5fbe0d484b1781d5dc06967e63ac1804004119f5a66948dbd107f435d1362b1d91012b767560bae7d5452128a20222a3aaa416a87ec2081d5ffb778c7d508150f4288b76d98498da6aea3b1d4804eca6470f4ef841f92058ebfbc3d28e6e2c41a0b3b863de5999f050c2fabe364254f024ca01f3044a258410284680341ffff37d03fcff8e9c2657f55043eb1a4b4dce5eb3f9b40920fb1fef4c4072b0a6d103ad9c392065a1ea0887ed0580401f787892c77c74d05dfefbc73130d5bbad750354bfc027ce0d2914d7de76499924fbbfbe5b5f1a7a851060c07a00053949f9d2f2ca22028562e7e0303e46a1ce7d63ca0516a1a2a824848f2071b0f52546ff59d3d4270d95713baa3e158b5a243640217,0x986d8b84000c102b45d9ca6f316b7e091482429a734fa0057c810669236911000162c477088a27e21682440498984a90002638618c804020ba828764ff722c18610f4664acb4c18083c128f69f5a70453b62a7e6b654c5c0210a3a14100d09e282092b05a27f48790090a46019b6aa467840052d2180104081c313c10611c1c055f0042ff242c93583a0024110260ac0c44a68a30259e6800d4d5b8935e8021031b4a2f4881c53d00df313015999a2a0a528944434bea0c444a438f10cc2317803008243b29622839ae7f5d738c1c120023e6d61624ebcb04ea4fc244d63000021560c6082d3d27c7b57cac5d48430982c876454118604938742198ed260a0834ea3976638200001a2bad8f216b8daf001659b5929290fe1808023888548c15d48745e22aa90227cc9aa12e580804040808cf41a1dd03800902080843d5d6040420d20c6100c6b9c0b6d841820e6305010b145013b858d405e22c9977e0401081ae31f619ac3e2a29a77f0645e400a45260224de640a20b0a0cb8187c00517aeb6c4a300800c152604280cc100005e11a7460ec200c82a886dc082a01caf880080692242000000099a05a1a236691e0ac010c59432684a3025e93c3b0c6107b8b7480910bee001929bf2280260462f15c2904776dc9857a7905da4035f5105e6e2c025c408a97b032920e4090214a30240202974312b6e103bacbb68c2477a4230960a7e99c40599d84403868429d016584d60c62110b8188163e6f0102e3e0bbe10a57c181c0c1888018948fac8ce44cf3a7fe8e816d2009a8002c112d80e412acb80663c00fc14a003cda0ba41294768a2c50220ec598e451244c908a40e328d084019453006820b081240499a0089d7055444020a40000360004080c3c312201884b3540020b441037e051428917a05a1a08e1f0d7218de461cbc7c289e4939a8916487ac0101002c8703580610d9b3d7058b6241009baf60926087500967a77b013ec63dc119107064a6416606689bc548d5b009e0a302044640fc30034a21c204365d00110400041430a3a55ba74bab749021078cd1e424e08050220281,0x41004048f421470020000500088480864412107508145be89100e01444f02a83a40d0308162d7e2c4147030220010560334ac184012a5d8c041cd099009d42608940b99e13703a24cca241116021afb81017540140090013c0002989400204004c3254000584218403655a1d020040150da060000060e6b54a1d4a1a4086ac1f100e5810000002085e49b9204f58e5390bac1554b095010afaf004108a11a1e94642450724053029c40006f34202501049116a23da0211390b714002f71ccc8020cc395840689816440002284a070804a441908041a1116900132250029581a00089234f60ac00090480083b230c8160800088030028006c480cf42204905060316468082514003a116921030840040d86080400d0c2100410180455610026a2b7234044404d110216544d42187489e8264b6be53063c0ba0f8c9a6900372b440492e82523c2081b650368c74140468621003c30000830bc003d002009368440042060a06505105ca1a80a1a802fd4381419440180315b421b34295912d0e88011385cb7518080080a55730a1a3089a25089b005e1041110c01e3c342d70250100831988a5f4b680812842498914006016807c02c08601c4483692c1c10de05008a656c6001b24004509102512118062000018008823085d1821c2248402fa01092ecc3b0122844406c819a67fa304e425d808818084112803d0000141000406886e11850e3b0a0020383403ba8c406265210e38c2484146a01400026948402141020a02c3c26be04476c020003108a00005001500714456650bd929c8a024220125278ac06d03510878201f01338668a00d08bdcf220240126ca804440210884049378020800800a0a399030c004050287aa200ae8d9a8af4985d2e47592d2fd52140042100490b0128c00a6292cc85086e03c060d20002218fc7d14e0e7064c4472892385036fb6342f030252801428000aea480020300009b6d7c0530748050040201010218924c979b986e090a8164135c000200021cf518980203c5ce2012296c19c2f1bada4b4c004600c004000610002ad49c412011c8103390018c60],
[0xe505484f7588cf183530267bb97edb4d32432cf8093b27377cac317fb0146393444182b0a1f82dcb11125e752a70b04c1f5404049822b838a84102e769982150e9eafd7181cabe0d714374d67e4e886e748a58acc1937a06bc36bb164fc91b715e8b2977bbffe394ccb7a66446c3f01c7b20a103744684145ed11c06b339271561b4704158a114e3f990c40b43d33c3090085ee000fbceddb1602460ec0fa69038857c2b0666154de44aa0a32fb9002815100e72d8d2402c65b94828e016617b001cd78da1b9e505522f4f7140083916b939eb5a286fd52d9e823d013df0c103c4c0d5a8571cd25c58882a9912713faf5285062c19c9fb7421afe41e21ad2b2e492a58d58f379fc74f40df35978517c9af9105183a503008af8040277ede8c53058498ea450bd100b015ae8200a480a0200e0d7c089c597a09bd72b309c26802d8606f4c16ceb92871890133ff41ed7e251e26fa620822a6a6b501b00b43a1429dc367aa9c0b1780c184dffb287e05fb3c27923a55cfbfa680241f862810c6b19b59709e47a7d2aaa7ab0d05ec988d28a45ff3b9dbf613866c36fc9213950dde81df3ba1a83a379fba10af627c03edb6a00063029d98474ae5e0aa40c9c8991eb185f6c0e86790479366c448cb2950e2c0576670a033e0546d2349d83a39040ba49dd95d03213f93b81f805b901cd58419c4d003419bff630bc7e49b525838078ebcfd8f40e7fb4b67f3c8216e6a49cd089a3284f1c3f286efdda19904ed8addd6aaaa22ee501d9a2ee2b9c3ba0a936d826a4bc40a79cb941b22b870c88a410cae1ff7a692020a779d0840fbba01335796308a65efcdd37648d98b8ed7a29ff977755f168f02427b0bd87afcacb0206066bc2177620cee74005fa4d15ef9b72500a9144c40211b229909568e54e3c904dbb9508632540a9a96a5648d300320e8820ee75c1e6fcff084ccf739c422ba29abffcc5a2ebef28226d77c447e884d6138c8256598bdbac9c11c5002f30e440015ddcce26ff92ac224575d339ea0c67a00740a9ea2442f30433e490023f4a2c08d491568481cac95406897bf16da0ef1,0xc0997071907e1ca84d9609807902c18522d1b18fb50d8624de900e9d7cf22a17a4ce9318ac75d2e489e1c50c3e6209fbe54409015e65724169620f6478382140c0b982eae2c39e2d7d4ab65d42ef9ca88c1de51340281080a6f72efda660eef55eb6535573d7a9706f8c2e48804f8cf1076cbccf613e82ddd52a2ff0ba1180201f41f8078f03d6ad00d0dc41279e720fb2199d02127b10c2db38cf54258800f28f0bc9bf4f7b44f0c69c1032f0bd5d40bc21fa158303a23c413d4082b17f4e070182079a328dc04af366038422249a45cd37e6bb65629f909293e1a19f6b20eaad081579887e101a10007e8145957fec5000da89f8abfcfa226efd9db48f61c06fe4012809406907e01684128431814b97b19328272dd5a28d8ffdf7ab282eb1ac9ed80f5e838032e9978ff04e85d8d60047177fdcd09ba33a5de3d15d207f52d9ef1c9efb0ce8591d6b14f8574020359f6eb1b84761ffb8b55577fac6c84ebff7c3415abed9bca384d012f6eeb6a903f1ee1b8d1f7dc9fd848763c91451998208d753ce3dce8b86158a08577fef7025a44e31bf5c4d003fc8678785960164bab535d9f6a94b2e79e480df6952fbf7fda50326b174ffe0214048310281854114ad30acee5dcad1c63c8c3ac005a85ac3e21e38016835de067fa8c9003f9444186e6efed602183117241583bd819a32964c63ac72569ffb0f86ec21d9065928bfddf970aeac1f320387c405a09a6c1c5ebdf908a23fd14745fad905b5dfe11dccc780e1b4b76750713fa230b0008c9340b0113670f58dd38fbc89ea3b13226a99bfaaff8f21dd7e26ad42a0cb634502794576ecc2a828a179b2488c59b91c0e5615adae3292d8ab616d4452925b81cb7179c638f312acf80b784c73dfb2bcbafb00163b90b990e7e31c42572958ece94888280119c57895cc342ce9e5159138685dd1bb74fba635479718ba21ca83e820f3df5705b1b32e5a7602cf98e89669667533f856d8a8e0c58eee3d0f11b690b334a221a73d82453019af80ef72d89a964a15b89370447be83d45a28c6532e700c8e47858586a9900f7f76ae2b103a080,0x9202b008903ab47486017a75e571848a2600dda7c590d8a00042092604057413909a2520f201c91d9c9ddef203993cc780e8b97a666db780e7147a00cf40bc586942388f505956cbfd6a887980a10310b8772cc7300cc5d40285c470b980066b57c4424600301584e70d055eb1574ae397f74687cc30c822214502fa38015040321f32882252952330072500181290c095099025000008201c27291283807b1f02109410a0a4608dfda3e808694e58bfe72d4d623c802f98da4ead0722d4a9fbcda104001cb8810904cc30429e3790a12cdaf4e8d617f6662dfed7a1950f01c5e9400720282b2d8995d5c126c4fbf9faac80042de594a5ab428016230d9234118481ee22148c004494123842595c6c22000a61a7d08f941e1771cc08942320a0832bc6181237414d871ddf06b95907083403f1e6f20340565582219596202334238308273add00b5096230c400b2da98e8cf2c8d857c10845d6a89aa233d13f7e0bfa03cf876425d8123250dcf19790135f6699dc011b6e0c0d0a05847aa200ac10814c5b0aa0040cad3ff2d0260024952882c21e1002ef9aa0901b5687bbc52ac30503803f44828216a00d819a806348b409be0290600e53856d046d60461408082093a1f1287212c881088354c7ec27d16158d8165239e88002e10170645ee5461da2f77343a50ca324c496cf08874348923fc1e44f20dc5b8108e6100e0f80d117e1e8018fc24380b432c6012a54013e2b5bbec14473809041c787781690032e7608000882a0299144490455c239f000500046043942224112aa71340457ab1e8ded1fc15101a227f7a4364289a03d33a74f80a4b082049cda08850542145059200e4507cc10c9f0784825805cb0809c1c2bb9fa2038afd72d828532604a5c2a9010000e763050460034a11000e0922770ea58990a56d7cb99352c98b581178c31820c7a03c487401ea4613ed64d2540964704fccc15af620000309768e5c1e03e06f4459e0282ef7a10ac886fb8750bab46f5f624b05d7363c9a006bee01920261f004ff38a584e11441cc0eba45106605cc3371586149f461a030a4738e,0x780dc3002ac1088840c055000203242589ab620032243551808b028043c30ae80860121807be20d0022220855482c0205c9e841e089004981a83010390b200a686218300a002c90000944aa4975efbbb03685148e117ae5a3000100a541818900873a8b08809166010f2c93257208308a089000829810bff70aa910d816ecf0140a848f5452c08148b3272ffb521424805024889ff80c2b3421852ad1205004471ac6ac29089bc12190948191222a29000409304223d9401ae9220454f229400fc40c9b82d415eb66813ce3511096c1e82e00b0532382018006d280a4234600216be428ab7c102666e2a001589000004be7d0b92080442508450083cd870d180ab559643d9b000003b4001ed26637820104f9a8ca930690150380230004000001890216000782e1016a810c0060620c8cbf0080008641c00cc27504a42880849c20013f0c532a144e29dab38c0453561053011622084233002850004fc82a8080f404a0600a1a9026497327221e682b80a0004622088481b004cd92069bb1d555ce3e8220c04982929000062fd1164446d7498ca0416404045c0324a93845009488009497080609103ba18b54006e0812aee5c14100806020f840f3c3e2b9e9a325363d0800c18c082206d4260b381340220ca622002c469410b5067c02909e5a082216088c344ac24cd7e02510e160a811005018180054030037c201880d643b2888040434407748008b2ca8f71481c041400401328a0a34403e006003494328d511e6a5ebce5ac02c1bf00be82342043ca810b02020268d8a0404c003cba804054012841488081008010a005ca09e420891312b480bcd0842631368208c022aa2ec8c18e061ef6f010572c01ac14115638940420003d7502292396a9025a424c40bca36708006a59113c95040710325184531040434a1188167a8f160021b00018849500080036437400a1e406851507c0808010101d25006ca6d39680821982041b980e860500100806701050042081454b08001c24a0e88041459d9411b02cfe416e8d0287043298f5f08170588160098021820147da3c00844e8a3d8001],
[0x3008b1b38a3924044397540dbff1812debb9892272afdfae5a8000eeb3d197fdb71e8138967543002c32d779faf1f304a11cd0fd6f94770c9c9cfcd777428d1792e80cf62f8038f6de2b89127703d0224ac86419001fde7d67c86f753640011fd53d57633b524e0ff4c18d1039b9181864076696da013f1fd59c1c4cf97997cb449e1345500104fe515d8140ad51c174f792c887105d4026546f3edabbbbe832921963590b6b24d22bce0f76ae8675f7ef33f3e9591dad2afebf8071145bb75c93a175701ce76b09659615ac16c7d5ba78f9a8e395e808e6cefdafef7bfc0ef73c7f0f241dabddfba54fa60a01bb9e3c92fb6ad7fd495bcbf92d6fe8de0f1c81324d9fb8e034006e0fc024da6413911f76989ec0cfa0259c05f1e179b17b350f18d511ecb7f5eeb0ca258d01c895c89e0442f985539b5f15bae42319adc88c2aa96175d96153422bf449521f30f93c0dc827ccffbfa444c6201066e807c3eaba844249c3fa60ee817753284edecddf240b3e1660024c0d544811c8f9b695bd7b25f01821dff62f16de5d77d2110533ad9a901636ab8c3aefd197dd824a6b84015eb21be95547e43fcd3f663405f11a0a324b8392c09e5ef633c3b4736b9566022469cdd31f98678ee8952037ec040cdf1def937fab340e75ef7dc1c447429a03394afa692767b1bb24eacffe64ebadd5a30c0883001f7c12425548c771014245a0bef23db52432f74e8c0f8203bc61ca36e5e77e5035dd960535095ed9f3e38b20112118f0eef3a3656284efd6da5f883c960015140a89c1415070c4082a2ad855e03cbaddda9ebfe04dd727855e605aa984e2d5a2a3606e6157555349bb75a58334222c9b4ce7b6bc996641b9843481d105180212cec90bf482df07bdf1ebc0d7229e772ef72c9ef7e971e3e760837bd6b729c1d9197771e1d993fc5cbdf7ef40f52c878096007b9b2c1a16a509c345b02a6ba3a0f330a082ae8ae1236e569f9e033e92c8bec036e034644cc2959b6b4fe7a409726c49ffffd23cca6377e7bb89026dec76ffa649994eacf72ed8805818098e671898a30eb80ee312e100820d,0x51074731907325e8135f840dde7db4fb9f21125f0eda7c9217b1c67229db1e842c018eb06620393360003e12b6118efb299a93de199263ac279dfbb8a7d0112fdbf2741a9d31c6255c09a82cc82868ee061c03bec01a415d5baf25cda2091105714cbcfbbfe6f53d07c769706d464140a81b6190037feed48444533e304f607e70d495711199121e8178a7fe878154c005810519fd5d1a76d54fee31da50e0a61050660cdcb1f83c69cb48bb8b920920e6348ae98eb1c498a6d2e239cd7bc65a108433587f09e5bd0273b28ff6b5981e30f4b83ed9ea1850f9050d860908d0705400560fb780204224a29bd6e8f51f2d44803350c6f8ee58008288018f121810397dbc30e00c706f9681d3030002010489c1652244b8390f75ef317bce9089a69dc82d0729318cdea17a53c44e820809dbf0f90447ef40b1558c30e379bfcaacea8eeb596bee7267e358421cf03dad6f00a706a78729fb61fa074dc83ddc2ebdf085c8979d6e405f48c1126a06c349a53f37648ee4453c440952bd98df4a7e35e14e27d5e91144f93ad488d35fa64c089a9b8dac63c80ab9c988f20d21012352ad8ce02551f4cad13c00262f2a1fdc36101aa2cee417a311cfbac248d984e62528c33a07c1410abe13e44e8ad928547e9d0b18300a763150802be37fd2544d086fa4924dde643fbf642f9812752707c24c0321e6a13b90c4781108f8e83fd743a054937db2dbb4d27efc8e1c106d0ba0e92cee3b4ece9665abfb09dc868f6f654ce2eab37c0389d4b43dc2b8da3582e34c8680089401387c078696cb774dd2398e0b805b70e208d485823014bdda2a0d020701d2ae86cc8698101321a6ea30b44b60f598edb28a3d721856297fa0fdd8ef44db0b1561470b851514687ce7993a94980f4890e97354f41114d2fe83d3058183624190a32892e444603b50ebc24dc771303fd62cb06c3f860926ac3a12f343ec34444d5c72a20854128d602f79fba2cdd11103671c225c5fef4c7e4a90f33164f8ca4d89350ae14d5b0a708ea0e2beb7c5cd099e26dcb36eaac1be484ac437368008f7d0332f7070d02824973bcb,0x8f894074dc35cfdaa8a03bff9e740528e934347408c8d881301c3960c08e72aab75c391c4501c25a918fa09b8c16070044501c460900415a5cd67020b8176280199177891221e19070093826a0500c698134140049bff5ce592a3cc40fe4e105fbe2005a99b5e8fd0428378692955e01e041f9affbc820dfeb16a7243006812089e0d976852c2ac02492554106857107d0f6062200009a958094e01761d855fb5c349607009210a1acc9076b4073869540d006e7a94190d4630060ac220c49d8a05eadc00c15044038080042fa1621818ea73f1219a2c70960051af0860111000200429c42d432544839d1c4f09709d30104002830b04021059380740f62d3feca3202840f43ffa93093522004264d610c25813044a06004275eb11ac88451144086d8870c82112018c863da30e073883001006331b79e8a011cb414e248a8b6426c2135302215907985c5cb0f00528dda8e836841a7cdc884226a144412e8081a42c8e4411f14fd883322f45cbe0284ccc9c1aff41450807ea3578749f0fa8ac42e87e5c039df061678da864f4901e26c4581ca4152050069e06890b4d050b724d6920ea0a4d3961a8298203416ec41c2c0c56157e00218c4091a8404089e195b902311e12898fd144eca7f5b8b53085d5368b176a9e1bf880192bbf87a0019e7915b7d540c02a45a81f5a129000202393c008a363722ddf43b8770d8a092bfe90204a022600f183040b26da813543e929b1c061f24026967a8b4c004823874440a9a370dca23cc03d6b1442821006f8d091962135c000fb8c8b9f008cc833d8b16830d0c54659498319edcde810c0874011c9090601d90a4868de41204a2680828130b00a5982902074792800f8aae87ba4fd845517c3a09483499220000a241c82a4491472b2118088514bc1da28024ee9526500900199402680200d091c23f6b03582ea1f83254410db460001a2c8bc1a81830b287a20891090ac88841e200ccc07f7027f9d92d461973192994dbaa38f942091510f71a86dcc160a10846c00815c4405646e3536ca2cc92211500b7d0f12280321bbf63f10cdf2efd1df1,0x28763d020184202302062ef0210bf086100c69810205260dcf0a060e5b01855108202600289835a05d7d4c64330f381ce9c8871990f980a440688e5c43008c60204f82170d4c070a01b646c843ffb39175e2d85028000a9080405200398600820686fd80400810c2a93e5265a222015a11a68231203087000462e0430f58408ac33326883e62c407c16512b580502cb92e48a92cfda0214256281f4086262000678ff16a1b68c2429036f014e9e4a348184ab40e546e0922102d905334c326065d01d21793880b98977820200049d01a2140c1a5c61c11521e0a800a09882ff7fe40a4c3606bcfadcf4204091748b0846086f8ec0b08af9a06500f8ac09d250e65c42050caf00014a228acbeab51b004010e04c5931d97f08a2040641742265bbf216338d360621335b21033891b0056eff81cfa6648a16ede10812114353649a581060e8c8ce18804600be0777f6c0037784c05781a303e208881fb826405456d81010a2660e120f7c0150120300c02d1c229101113c43da0480826240501801b81400a14ca305148252179b0b6ba13b7ec746190049514125993685bbe844843086d815e09156165fd5704da2103a0fd3522800a57f8e503d6483b05681196904e88c6000760424019a0c0a2a50c77401861868103d60226de0c04078569001858050000b03418873e0017c00cd98846032970d948920003468b80064669f856c9ea4d85157026ce83406305869fc04c6000f8005bc99808025b34582411908ab465cc0025503b9800061b07d8d90072edefda69b59412021b0a1ad2905402345c75d4938a900845b269c84020b3760f8e1c454d5a626b151048153913c74fb45d88a5935035848dc228577930352000fe1023103030c52c4b8040591224102247212b250880bee737522c036044488109709c26863dea326016a19101243d2012f221b95d4e81a866664b1d660859701a54bc0240b800036246b4a9b73e0098013cc4018021024281a01a23606f2441540315940ac000202820349f463b01012bca2904213118cc1358016dee352040097c951820cc90108cf10009002000],
[0x2df88e82ade9813a808bab7fdef4e170d9681205847d82565baacfbf5b45fdc497dfeda44caa040d2b701194d811c299a04205a380c3ef9c2a8884790887d384595f33e0e033c6202f9c8cf1cb45e00f45821fc7f5c60d91c2a556effdd02194001dfce4c66a0ee0ce694fe897366d4fcd8c5affdba8781f0f9f72bd0013006bda27cc886cb138e624a7344e4520154637a670f319330de80a8240ba498c37cde9cfdeac634efbfb01771c3771669f6ee6a09d0126b3ade092837857efee4c005f9fed701f11741ac6e64d13eafe52e5e84ac4edbe52782c17d8fef48f9a206f827f229735d9edac72b56a4ed0e640c5e186f1d4f7878bc8127ffa9ee1c1da2f10b3d58a3b939cc64d7fb652cc365e7fffd093f7f290c87c548f9bf2dd4aa4b3837a187b6ade7fcf012fbef13e617321206b1881573c6040abc7cc3412280ab57f8ea0e16aed224a1bf20b2341052bb16d80c1506427bff6f9089d3e3807bd408dbb4e7c4772fb20bf3fe38977480bb20118c0fe9df7f5e981fbe077dffaf666e883c3cfbc884fd6045fffd553fe13b0c05eafa51dc360ba17f6f57dadfbfbe6f51d72d3a4b3a6809fc7089cea26e05c6952dd111e4e16d4c8019068c99669921b9fce2da15a0b448140614093feff83e3505f04b78fe09dbc0850b4b8557f10723200462302c2141f0581d7a9b7f8e8a5f1a9ea9fde23b5beffac693da783fcb075fe6f49db2dfa2fc4bcb9b1812eb57fcfb039fe2da677c6deb48e0e877dec28b64081d16e53e7cadd777bddf47b675f5f3ffa9036ba7126672c0c65d11420aa2ae817ef3d09749abdde4554bbc91efe6efdafd6011cbd7fa1c2a66e014ff940d2c66d30897a0f39a1d1e080e3cb67b0065cf247c864f7f6b030f003100c1aacd42f508366d8c9c153c5108df632cc6e6aa77984a3110a3b930886b220fe14a7f93a2138174c535b32a743572e246c983aebfb4e5fdfa08dc644089d10807f4335c439132e1f7624e78db7a02afbb7640c248f5bf17baf7b9dc6d6762fb935502c3d100471d81a46915330d2e3380660ae1580fbf014644bf4690910006287,0xe07377460f8c5b824aa89400000441f0d9ba35fe9aa0d9cf5d6e0b6d55e129d3c8bb377bd04484849db087e962f6791c12abac3ba0c0af3bdd14704666628051c6a48376cdc31810a2415e39880c6313ff89b0290808418a9c3299be44010002261d027401081ae2e68152a0161c9c1d3df29b48652144803a51cfe23f7a1e05da3902a744ec44601b5c314f2a8c3db24026e4c01b04df14b7434749f6f88a40e98c00f160001403112fa89cc38fb28da77a8380a14cd8e2488509553a360882cde10a30b3121ef5050c1db7f752e52063e9fe6241ad488b04309421e0f78e1eabffb6a46ca2dda64419e8685f06677f7efdfb9cf330238d244412dec08400c00c98422432200068b9523ede72623f6420de1930b9a726548a09ae93374b610c7e54c24c16421e005a2ccc9f08ad907830601419c6f7615f6ec3ff09423f0900021e0751a01f4c7d786017fbc9614d464071c1723828510ba05a89e3be2077fd61b92e0d9f22f35f1e400690934e19541ad93b621698450020802128a2408a58f724b1b4ebccd4953b568400213875f3a97c0304447dfff191d20d0a09e40f0a6c0a0b0a7ef9204900477189180128bcb6bd7954c2305fef3a226614a21019d0705314c0317f7b40425b203fd214889c409986e489122e35f954098347ff5ee478c1da0955b60204a0cf3a665b5c8821bf04569956bf00243246f82c6d9f75f848d91daa38647e65100f47d213e1600cf94e509cbeb0a000004252e220ca6d01c3b0bf63c06c4a3341540760ded74d9c93d4241af349f9f0e3a0f320cb606b38009c36bb064d66c1508a3899c26ac7524be5fd07f4513b6c5f296a15fb9052032560009b13c9db2e5d8867c1b430810840ffa20ee8710f08f982cf0fa1c0ab4800d8f63424c1080886dd58f055602f0f85a25989a665d75ffc9400068123262e5886a202199bcadb2062aa84099400ea309eb3fba00382588fda75299068826663f405682458188f492110b7b9884b14f43e1305500253f83ccaa6ce7a0ef1292fb1a80dbb71c9062a44033093729029dadd17426a3ccb2b318177f5debfdde0,0x5010881a8c0a6e0f0f914000250ed48c2210d02ca200a471833003247100832c6811524bd214332a492027e9011e31af8c7fad051890c85198210e8188182c29c623807da11a26d381e8204a0325e0452601881802938966213871a0420c1007574da989f81043091397f10595b104b027383e213ea79320b8eb0aae47fc0390add274108896e219c9c3cab0a801234a0854431ce480290b4db03e008286007b001481225e31fd00c870bc9cca0110161880a1381959213519116324322337fd80600dcf5ce490669af9aa1929412a1a82dc0a60400a59e5ce972c3e1011de525200c088060ded9332135d710e6aa151527c49821f01062011660f10701e011040004001c36861506dc1800283ac88f05825041e0050d3a0472e7405437390e286c7250c0120cc7eedc80290387208c0cf97020956c81c44001340660650707a9b2e183e0fc0de5184c92217085be2804117c54003904019239514c971895140050017500328b30040e008143488080927262d0312144d0600b416108a05cd1985382078608240acb2a004421e2ec5ecd2d8915ca80c1e42105abc825b6ecc2918a20d60db495064e43d3fcb6040035722bc22032099e5cd983d04a1026557a2c42060c40e38378a398472b54c010049dc67200ec040354f51a9a60000690911c80020c9086e376f2056a86d474b8d0518122820210d4d6a42550c27ee60800147a40591128b9024c043c010fc08aec760c2dd411e22418a8821fd545b122112014065c4433fdda812877f040414ca443324c006848a8daa9a3a7bb213623a8357020037620094a827c44d22a70eb0e1045d021a6b5a09540500e3090c2e80863205ac10aaac825082d01e255208346620032100028c84f4d0052fb79a2d281a1273243f6c794c4ba2202ac9628af4356c5985d866ee782000000026011521ac2208ff610800813388d340a08a4001a3601484a401f0200080888824a0a04c20b20a32ca4681dc12d38842d95718d216b484249082f5bbef2aa129480a194c4fd1419201262193952022182c0511085420a60900d301074ba61a4b4cd30ea4a4,0xa0b47f40006b155140e800ffbf9107dbf2d0e00256a0422905dc09080e45068202220b40112004006020814e3894242159440a0cf56234c45bff9be66fd7e3809c47603426dd9832034039474821bb200166071293180b1f3cdaa0882040009f8b207781c280c097d4c24d8024fe0498003405a811e8f02c000c510f007e9b07088334be0291571360c62fed0ed1434108112aced8030434217c8ea29235106f59b12d385d20206008743421946ae09fe2748c0a4865e4ce5fa1e280c553a025e8122af01d58c19491675c6d4b6d520512274123bf1a75ae863824ad2c4210c497f3f4e80441205c96c2105e118862aa881965ce0467193cc88e5639f609a2fa55622350c0c6907003a77715041610000f1f7212c8808171141c16e2420291420297f00ff461081a005ac65401b3787dfb817f68930bfbb3360ac5af008950ec400d8c80031a0261924cc04b71a896f880e38b163722322d84de83088500800020269a198c244a31e04d9678a7005192c26c641c4880a5d7f005eee006b31e3620e8b848918396800a280904d11b81c3281121a246081ace7ac0030c60013d4e7c520120002ceb239d0c652185004091801de0e5d21b03067de190b25188e75a84fa13301874cb222059f42359cd8f63d2e90587ed809a02257a5bffe9460e793b3df90fd9834b8c428101010847390e2c001479ed0b2da7882f1c2900750fb1b5b0a30a2744ad1d83c04630d77d1409b3d252641dd6d8c51570ab21090c48afe241a0a94c1a007185a8023fbc0b08bac30ec8c66d1361d194c04043c81411bd53d290010eaf84c5d4bb34c793415124980ef051d23848172e11caa61c2f44dda272a4b8d174cbb707da9de2a4c3489d0bc1b0cb855cb0924cbc04861a8d0654b8200cb9b98b79210fef639907d8bba92203a21d90923b0e668e56930660401c09245def6760924d025483081d7741857c35f0f13a32d8202515a9d584fb7c6dd382da5018823a482015244c4c32d684a20d96b5d084010943011b4043415b2a6f82f0649100629cac40355ba6a12f0d84196392cf078944465a43200d11b58],
[0x7843bd6efabf42dcdf454320102778b2686e93c005ba249a5743d30367cd3285b02b25f29bb7b62057042990c08357668331f049f5bce85cadef478d19a00a7dfbbe37d6cb7e0342c845786740037987297c3dff94971ea32e372bbdfd2800c08c1471a44b4f50020d7f71ac8b14c430c7d9db75bafd5293fe9b90d6616e8f47c7af756952022374a3b02bcacc2334782a40257ef4c362c2b9cd653d6133fd90e50e8da29d13173004807cbafa86228e2235dff1ec050420a048893c133e377fe71f9f82fb26e774d197ef58e70be9f009449f16c83cefc03d4163e12767061de7f43b188a632560c049ccdda66814ac08f4ddee448622003867a9f311261449e719f8ad478603929fa5f2199cc869bb642093139a7ccf6da3e5e84e2a40491145d2f163bbd31926ed58e3dff5b43e6d7bf045208d42220442bc231a157954c4100f2f0e1e061f271636bf8d0466b8ae4588c621fc636b65a35207eb7abe7fd62420e7225a7ef8ba1e4b3713bd80ae0d3d00c9c750f54edfee3be774944008ba0c20194f488dc3cc1d5f7517e2e8fed4921338953949820e04f46fffe4ed37d3037d074eded8a293cbfafcfbdefe50b4ee407ac5946e4495062346731e56a301474313881407eb3162d13c281a9580922a900bfa805f02bc7820277915200199f99c7e05e144ac002b07ff860b146a24e025557d700efae342a4ed842682ebc6226e1a0b350ff40c9777bfda40a3172cfbf537ae31c0d281473e7ff317cd8cfbe4e15d9c3ef6b25278bf18e646d66d4bd69fde6691387c26783f148483ca990dd012120c3a594082d33ea9399d0906a1758f1aa513a0ed49240e4a8bc0901765a11ceb57a201a1a50d7fd573bf8b5586fc7ab0cbd6115fc7b0fefb7a45240821ac5e47b7c0fd0f153f445f2588156457bfd7c7dacc25fc086fce3744d1c49cb996b7dfb41d34107c148c9b045532a4ecbe0c801ffeefd1a807317b324285a00b607f6b6f43fe3c81ec78fe608fb32fc366183a02496010d8640143d41c15e58010365f122463866779dd58cd483c2e2f6d9837ba29e330b7c64148032f11953,0xb0700fb367f13f55360515b2418206c92201d382c793ff81a0e431b69fb9a1d04802400ce1697fe32562041a0a0137d77e0342bc9e5fa4701ce30007ee51ff003d9c6d9c9095058b5ffac9e1f4d43bb0d1ffdbffee0104f022c10671fed00fe1f7ca70544991030b77721d735cb9aa07dbef581d0326e71d89bae3fbb9fede32a327ee70c17281868633afbefc2c210687fc3037ffcce50e7b87dabd1d37119975cc84a3f094a1bf14fa17e918a42b48b22e9c783a2eaf0be4b32e655bc377f5807e9ab04ca78ac2991b7af73f9656a1275fa8b1d5beed6e5e0c17affafc0069e2bf789b64c40203ff82bc08541999a7178b6d16cf4ec224ce1980c0811007648e73dfdeb4df86c120ba524c53dbfef1854649f568c54e62cdffd10fed7a92a0b16f757e6bef60ff7ee801e57f7a57d6d7f8e97ec154baa4116827ef577f7f4b8700f0aaf4dcd3aae37de0cc389bab86a17e493da4f81008fca76816b196ed409b0216fc8087e02b8024fbe32837edf8ca438fdcecb69dbffaefd579ff94c24b55ba2bb4ee08cca8a1d371950d319f6d4b33b6eda2a2791dce1808f7cf4efbedf4e39d35920455d97a471ee31d0ff95f7fa43e800929e86807fa8326fe6fc27b078babf6e00a5803800d3ef74052a7635ffe4d9567afc7f932a25c13411328f68e9869ed5e910c10312c13b01bb117381acb19d91a40ff27b802dfef6eee6eb9704d1d63a29bff2af6cfe24cc0358bf71dff10036e95ab7156ebf6ec513c10471a16b5ec178e694167c9f7566f63faf4c36dffe4ffbbebea4733786a487eb979f5fcf33662220022b24265bc9a956acc15a971b8f19a0e9596e6f96835fbfdf61498ffa775cd2b0c14eff3548d7b7ed82f79c7ffafbdeef5dacfffbf96f2408a32b597676498f77b57543237b11d18b272713eb5a829631cfa2ca5caa3de4392b9ff98adc6248687f5ee2e73d135e0b90c36c800efae6d9d7f897f9a5e60991fd771f4e34291e789aff7db76ecd1266c8b19c830a41c95070661113dae06706baebf4a099b71b8cbd61ffce5fccebfe6fefbf36b25b032b09c86965ee36ac4bc,0xdf73ece65e560878c206b4ffef5584404118296046e000c694236c808020d40c4bd65a82200ba2a041288e448f64c81228d225d8e46e82319c20102580400b6304456001e6998408d8c5280421383123817cc4028130b0bcec702298414001220c0444007ee84e6a808d1114483144438719da88200b0081567000a50851bb5101adb5100284e6c72a3684258ab3a8f2893f4f80279e044942a91435522b11f8838d8284261c90032b4b76b0564481ce3302678ae4150c240441228040080004272216fa05868e6880434cc0ce64a5a813d318f61a001a4130708400701a1480a2f6d7199f60240003743c4b08600f6ecfce14014911196322000a103350c3f06022a3c4b0386d0a480c70d1de03685cc484802001d0e62c820007320851306204c1a118a2200034800306e7045d30428080c80f60742407e20a2c27f910244451f0221890d0025042a3500a086069084e18003046a505158002143f842c14004812071f9a040000068248d40000006c2001c0243836209000422000064840a20c60040312443822629f1401e00e00140021ac890a8e66dc0000130252af0e1e447803ca5f20006958010c352584008c80205e93b4ea929320a1a9d93864184340425301c2c88050141870284000000000890123841caa0e1020065c3d112100901181221980674500301b89720a8931215441d0000631030804610e4902c00444cf0005664406a87342804f8611f99275d0c840012380a4127e66d28c208ed60834ac662291320242006436f21302b80120002b87608149c10030503c6c324800808215c4203411583e2904094040007c801289a46e0bfbb1e815982500248e54620cb446bf7c2ac8002422c2480c7b006210cb82101f4f10c02410c1a9468905e22232726b3d711c1cc9814000000a7d17f3c4ca3f8256264022101084008c6023827a004084962480480800164c300122bfd02418da0000431653026960408021a0071403b401291f004509bd0d83260b6220f710908a546701b1012e05826d0200efb801b00a9727c0b19095000440010f022285c200e100c2023914a4a,0x8801c10990048080011f80bdbe78231712961068c921a6345ab8c81ba2175214b76d8db41dfe85d0d8cd7102c771c94808f8bd6171b110d2e7357664274a2009cb7bb8622148257d72402d29b76b9cacc2e823a6d64010743d3ca91659e0cfe5d706b2bd32530314c7672006ba3210b8c1040245bc6106628a80fff12e02004b0de020ab2f57a113a8ccd04927040cb8ca2e0a0b00370fbb6c412830a2dc8ee202260444baaa12722508e8147a1106930ccf5887c0b2a4b9aa737586d95e6d7f018184179c6e941077ec010a110924a1fa82dc04000d8e48800b7f7445b2de3321109088131034363298a2396bf15f081b719633ca5e4f9a01188a227002611b90f9f421a904702f961718f2e43dc97e229d213c1edac09c15171f9cd900a06017b2848e34ddaf9086fa118087a804791804f3ad15c01d71a25d4d2888caf4b13af0fd8b5cd29a568b95c2185f69a033099640a03b15ccca05f896bd48e02c029c7c918c44430cf45e8052729d49f4ff2dfc61bcb2541de2a5339477db0a46554f257e7b0d73b915da040a87017653b63ded21176e4c1c021661f98500310b161ab050080213c816897a6924cfb69b4082a5584562b116968dc0ede26879b1ad68a8de0b61463000862010081dbdd05fdfd75f6880343c47187daf982880b303661c82fd570f088ce5587e078c093729c5f4a822539f9cb40eee2127182991fe09830e5c888aba013048953b0ece402c7800c7df7c22d6f7be9c01120fb7e112d199ef33b0c0b881c07f00a190dc0d8a3ca9fded4040c3e9db6e767fef392e950ae2135022ddfd036a701863be2a273818346e574d703560006814b105ab19b98b3f4674b9808cb9fb3fa10040dc01275001120007c00e030221000028c5c5474ba0c4d8980000288a36136a4a6f7f49880c8143f35403881c0abdd17ee6a67663f982987813487e8f1319142a849f08fc2833aa5d0c40657d39849a8ac960a02a8c0d068f51c43e41200632a824c40181127c4152697ab0699def6643ed9d839946c03444b9a20d4661026466e2027b2319040e9cd7eddfa383f8df9c2c8635],
[0x3184ba2a19b9cbd2aa2f9480400b987a376557fecd02b9b92356eb0182c6fa17a83c053a5514094cf18fb81687118e99a3aef15868f09f053c8a87b8c0382c4809c03890830047a528a0270c35b6a754400917c6ba28e019910a0501263bfe6e05176829bd11100f13806db7217384b31042436f980f90c222065af40feacc4d2b9bee092d584c4438b2c10152fac849683b859fff840d55bea7c9ad1c964a8677972754723a420e36f6508d04878820000c23be6f4d7a1840145f4927d9c37bb27e72b7a2df96a6fc9e820a90efe124b32f3587241387245a2cf0aa8862de92fa40708340620220001f7c0b118846d61c6df355fc80a625ce9152a31fb06670d009641925b80015ef8589ad2770e8718c2568c268038200052f9e897f39784e17688618b8901d9097d080594409942baff8f72d56b3808e5e1804b9f8cf7170bc703730ed01302b6bb80024a865f93809c14c8c9983eafff885764870c289429ec01979c480295e01c0c59c4ba003a13d6ef821e21428525fb1a28951ba00af90980f5109bbe35e670f7bbccdd8d65f1dfd84ea8249078d1982343020b15cecfa761c099201869ee00261e35214c748b711814130d1ffd6078af6c04c2d6bc885a0968723d1ca72cf88ab000b58f783000f22c820140ae2245dad0b448169e757f7014049d48c282438f57436e0cb73d9ca071bcec7006ea18051cfce7e71420903013f47cf42705cb370508cf40a912ee23dbbfe2480033a0d5b39ef832f840f094451dfaf70e64adff7112fdf941a3c84260b68274046a41923a61217c5452084d7cc8d02e102107d8248a4268a42309902900024a4152acb99f39cd45c203c304e9f65c6532926cf81786d8ace4330f8fcf100b6e7002ae3e0f51a5f3dd5fb6c3c8808574415850312260408031241b4e88f97b55b30057ac960b1103985fa0a1ab86f28368bedaf00e7b02a1f7d43df47d30050027d72198682d069a592f33233bf413fdc180d779dd045f4c685008a691c801686bfea0b8a40302a22cbbe83c5c65dbd3cc159a892e6a2156f86b27372930bd6899e740c4474b30c8521,0x358cb62f02504be8faab80000080004b70117bdfff10a479be4eff09c093841717048a925ccc737aa12ff960db8630ddc12631e661f0e7c16bb67ea0911fda60708503631f5e1fc284b7a20800887bb5400020400bd7efc4dd182400242dfe6a015e29309c721fe391048437d200c1b8016367d01a69086beb011ff57ea77aefeabb11465c001c002ac651007eaa1779a9ad8f10028000c89ae166cceb83bfedfbf3d34602b4c14ddfdbffee7d46bcb0c4025ba7b5fc52b82a5cd3c1e2d6d97a83fff8a82e7e93f5a100050298ee25a95b3a556e8a50b66d00fb7ce1a5db6f53bf40700ed36b3035895f7730210a8651186fe39dfc08ea76069efd1fde8067efffd765db58c3f7d5a16d21dde6cb429e3bb1fe1b9e441d37a5102060149d344b12b1a710da1f2f12cfd52e5a8237e8a7000f1faed813980e103fd310fcdf04b03870bf55913349ba8afee61096675f7a3ec9c64ebc978c5fa708c0e0717559411cbcfe22603c3dbd7beff7e8bfe103073e6e78218005e2f4813c2b90809004f05d3b5d614a5be3576f5c0c966df8b655a00842a0310a97c51be5b6ba623148dff36c6ae12a0fd0a143f87735828cc0c2085b9f3fc9d05bde6d8d17a1a35515b343cde1bdfde4ce38bba89dc0adcd7795fc1f12cc16dc27c00cdd8d8b4483b3e5a3ff169d419a8a1c78583483b698ba16e93974352efcd08da190d170724760428ba20f07cd8c03f88a39c4bdac5c0e8b72f357a23d2affa675755b3213001d010b9e345d4df66df89b9fff2594f8848e3f04363a6de76b8c8e08638012c685da7c80fead0c9d935c983bda0c217bcf93b8528ec5012c7cbf211ad9739c30444dae27b7d3ae668db8ff97ad69501f0ae13efe7df1103a190576bbeff3db457550e7e92958594f6300d02cb10ba27132be45a6c10dd787db30a15200317e387de6c07fe76ef8dbf801112f08cf3970bea97015608c80500007f2c4c975459f37ae6ff9cf4ff151e3780eee3f8c27928a80414c014b591e63b8eddeff6611c6f9683eac08235f82816815aeefda0720b59bbdc57a1d567fecd09827210319404293,0x7070b00df19eb01594413f7040020a07524fa38a0495470100291db50f6dd58420445096224336a803728a0b3cf8c5f3af3bbe601102006784688a1f3e4001be09593802c3baf95c73485ce7806c000b44f54839f6018023604051ff5bc40ee1daa606468008410245139ee86ca87148e719001064f000429745a95e8e10655662190aeb7a0ff5a29c199501527ec4f7467631e30006181c938070fc08e8198b08686032ce0435b017d8181088240a370883afdf400ecc40a4eef39118509804900114003524f7b4ef634a3530a5af3e45a4810254042392fa20550b78b69e222d008142a8cbcde8360a340781953984cd023c200a071058356017038058900090010c41cc380012100589cf681b2104000a000857a61d6bca702178b80013462e01610b1480dc81900a01aa031f88a35000024015101f4082c8399d88a88e45438fc7e2600fa20811883d4b41060f19c92eb404b89a23605c42897646c802bcf3283084468028608450ddd81158d441e048d7be9b7395a9de39c379756bff44c0482c580ec9045033060069f2767bb2000224178ee3c897e430f048095410081004841425e06750000589a220621810980061080d2e4ac4b7aa170024390a6e98307a04210a23810d812a4810060081828006798827d22ae2d675f4ac40d6e502f081808a6184a84c281610594346cd0d268744d004017d0528b30081190744a803f9d1541002252cc1480246c26060c060a97c7260c0d19a08a44c4497b016da291a83cfe678e10283f113009afa73429b01450580e04328e79c5f253b782482570000d34f08a1303985412812000130248028c8330708e1a545a867156db30e315734345d0b20442728028804010841850300058206fe23e2e0f004477325db84f08ceca60818bc060c2a0802a8000dacc35000262c4a1b807e88a2d2bb9f010c021808003dfe21109428c80e8f2434229806efaffd055d3666a98a40260120cc07140a2e20976c6a093599ad345bbeab5c94a2658aa828000d498e0000b3916fc805e43126649bf880d38c8ca08227180dfe0ccac0345983850303660199,0x421e05b26e021422419eab71200cd4b8ad3ac001334d1afe57a6c0e63d282928df6bef65d727c815f2c02500a000080204104d81f62d25b8e2157087afd5d796508046fd0ce1a082071fd19a3fc3e042891c5f9f407c35ce817a04083dd20192286917116f0dec0118b6430d8884a2466e36dcefc198ff1d7022100a700409319d46250481f10b59c54e6afe8005110035c048600048e782641d8711d75dc23480198bc9a1d05440c803409661ab914cbe7c4400a51131665101046a1ba902816f8061f05a40684912fdb58ac65808532c80a254dbe20082250820809749402c80bf0f7526341013c1f5c8fcd002475132fc0e0f21b959a9fbe140bc668860d06b5e69b6b04468286d3a56109a04114a7bf097f3a1a160d45d884000877b4d0940da8003c95ce3066922f0354d4057145003e002280f6280e4554c666527713dfdef009c0b00dc1566131024feb890a6a4a109aa466d9d1f03250997873d66bc60948459a307d79e7a9b22246686ff440283005e6caa6700218468860445b0912813f185f10407afdca88cd4120885e14b29a3ed59b86f18f1874940e78e0b8087c8634b0311b02fae0210506d9924ea4612a0f7e0cfb030d801408592c610000f038d439ef6d577723fd4b7fe622f4023afc98737dbc998d520527fc03e211a59071220021b3113014000c3ad9f05b8b2d9d8d9203b4c82dc2b4cc72e4658bb53fcf2aaaa3375d653040f88f928f5242293d6c081593128e482e6c63a2c487135c2c1e43011071c7c600ea2d42002617c1b137ab25b9f90132251b8486029392a1241537ea070be854458be1b49fd9cce4e7ff7f0c451c51e66b6477388128200c820024bbbc012223856f9b0436f7fff7aeefeff3df10a0c141f0ede8888aa245ac30426f8f76842d1ec15b57313fefa583c743b88c4c7221d85d64d2dc6707f0065e7b1d3c2015e80c084447550928bd84b215f0d5d7aa0e9990a271750d90407c068340018e1a385b4aa1a5bbb4efe6420237d187557d74fd2a5ffeb7b1c401035fa23ce481324124f0832c1487dd8e21201212524200724fae4f808c42a]
]

def permDigitPlanes : List (List Nat) := [
[0xf86a077fa3ef10a0519ffe700089b5f4dfef1805f025865efffcfddffea329931f85c0881ffd4dcc206f336fe7e7ff5e701dc622f7fd64f6f36b8b9ef77dfff659db7dfeadebfeaffee3bd2fb7bb9cea458917b7d1bb3a75ed3805777bedf1995ec97e7d3ef6f7f9ddcde7ef4d48c8feee16c6f7dd1e7fdd9efdf6a3000729eb0de6b337d3ad74b738f8beffad8c0eb0672ff6effdfbc362caeff676e25dc2f4ff890ffeaf5950f3cf6f08b4f4f2f15f59d2af99c2a1b9dd5f98acbbe5ffdb7f32017f6f9f7a7c59737437ec475bfcffed39b4fffffc8ca695d477feddfd6039d53fb9673d54dddfffee37dfeb7dfe68d279a0ea1501b5def93feaa26eefb8c0debbdddefbf4697efde8f242de97929fff4f9ed2f978829c15dfd067eb5b6c094121f5f7cddff0926effbf8b4ebef8f8fff7edfec8f0fd8a6cff7bdfa9f5fdbfdef0b8dd7ccebe0dfb7a3bf7b7b8146737b6f99de67dfeb507ed80b8cfbfe6bde6c306affc1c1223ff04da7e6ce9debe1d34b7dd3befbda6defbbcf7df91ff6fd8d35997cd96b77fcfff7fc75e4e87ec092baef93fb5f19293ee45cd639127c4f7fb76c91017d7ceafff4e9cd2e7f91773a77b3bc2ffb532fa6af75feaf22fb69343ae2ffef42fcefefcaa7ffef3a7fe82ee7b621fffd8ddf928587fea9396023b15edd27edd0f772898f7ee73f3affefc0e8dd7e863dc73fefcc8fbb3e073063c6dfdeef57087f7ffc83afb072aefb56f8e3cfeeed7f7f71e9e422bd655b7cf851665ddb783a055bef677d30fa593e7fdfbffeb6ffdefb6fb3b7a38da76bf837e367fafaf5dfa769fca252fc1e5eeed023413c7995dea57fa7f1a5761e333b6b2b168afbbbbd6f24bfffe3df2f73f3fdf796ff347fdce03d2f7ffff9efdddd2b64ecd7faeff9c8a417dbf3dbf9c6bf6d00793003bcfeed8de9ae95eee8ec253a3fb009967bbc94a8bb73f77f7bfd1f7bbfbfb5bedfff0828f47f6ff57effb9d9e03eefaf93fdece6d7fef4ee3ec92b724b325aa2ff10917e77fe706ee3fb67c6effdfdbbbcee18b8c070b5f5f0f183fdafe9e8bcdab1d0fe4ff42b34462409f,0x8269400fa000302f44c000804082004446065005f300a043152102640431010040874843c8e889c2c0f225020410cc50142dbb4021294006a04a8298993820018fe0b110c02ac01dd1c80b31bf7380048c0120080e4110e57030047264040e7d7fc01564809da710460159cf46000ae380480482403960140a010fa1316801c10d401d8f26d28d000c10400101042288cc243300004ac600ac482a62834c423080000000f2110401cc6100a146315340081d45012023b458c032289bc2c6b9f9320015d80d43140972e830c6870b281aa20e380620058400000c76b40dbb10a0808005662249101232a200fca1957880f3788842023005e2c84018a2882f0890c2004860c9740050e08080001c088110480196192058710815500003850080b0989488800000809006ca118440a004b80000057e8c874480648e2db15442e234e29038963e0dae1413112a270821700237a6c02d8041eb35a7f8b610093008001ec3112ddd00007c800808088e882744040265dd9a2d86e0807820908690840018157a1300a8981001040887402ea5ac3df4a521421001108c0102c00105037210200921d81840005a023985c0e03a42811861fee4de01020828561d03600814031a00ec7c20c63c04005280094a7f09df9780984823d41518080234820641011080de4281000830251b7c041003a9a01ec32d3ca02000a58255403c12c6a000400064044c8b0060080001c40a100128612c433aec801002180509104192002240a0faa3088830149100864304488480c264daa402048072a581ab625a5856782194c81132050089220000108340a089002100828d529c852246206816040002008006022030084142a7d114611f8a1190016cfcad020402d2a0100006496122a008c57766c7580a28012ec956081c370025838000e2802b7a0a8de000c68012f86945c9604038761b9108477ae600b2001008000050125d7d19812f00800a210605c26ac011c2080c764b80518420810093002004001000200000009de10214410255f0008ee2040a402046002400190219088a0c970424050100ec80bdbfe1,0xc07a3884387d943050816b704085604b248017aff66f822115b202528435d66c1355809c3eec09d82f70721958e849d9b3c54280282983b9ffd776e4f7500018109a0391a04239bc7c544bbbfc6023502275c3a6800cc566aec557f1bdd2019bfad7534e801149067438e517b02409a3c52d3cadb8b0f03d204613fd7e90c0616751c95602002566b7b400012f00104036d230e30004eeb1281933ed9fa3a0028854e43158be63f3feb7b0a1ed2c1977a7b15406c7adb03b601528dbd9ee9d7c818047400cf693ee980bf89d36a9999eb2fa7bcf1c059d2402fce2e44d2d1e67bac0528128eb022232b7e0013a7339559bfac11ef68e4e01cf8fe58191324180d223ff88c3706011afd209bd3874687bfeb597e6221f3d63cf4fb178e83905050758d2033a901e12cfcf9fb20685c0cf0003157eb7705ec0f5e762ad546a6230038f7fb47bcc5a620216fc2b4064e918ffe7745d9d0f8cc3040889563187c9408ac3485fde62ef80a15328080d9000a5e6007bdfde35f6a0814f94c9dfd4c69bbdbffe6350409b06a4297fd713b0fe178922ac25214e3fffe40efcc700012fd69836d0776fe8707146028864fa282c5c61eee01682efefc66da0b4f8d16ef81003824a00bf375100b8c1d5800c462781a2c6cf550027eec74757a48017e80cec46f4fe6d020ef0c82f53b3fd8cac88050aeb511a079c421d8e6df3085ee160f886b003964704d800304f740866c47eb5346188070c06107a6c04a4c0403468022a0b7185c06541b3d1498668f0356828c07bdbf20252119be3477ecbff7b7e99a97c4805dfb207c8007bff04fddefd9fff62ecb0e515d90244f38ac2459d55b30cd0c63655f84b0e560fd0d6e8c38a41b00744f0178c9a0af2a85f07a55b4700a0e8a17b6ede3f3f930979031e61107a09a8c149c428b10b7f4b9fe711a5fc3781e3ffeebff40075bf49c5477c702e4c8410970b4d1d40228da1810888f008442603c37e443ff9280ef7dfb4e9ae9d93f5e77803590841471653248100104d0fc044300412b95cd13108d4a6a0510add202b0998b547d39f68f1a0b030200080,0x3d848fb9cc024bc02a6e958fbf789eb48b29a8500812015a8209c4a45b8a2abba0a8453401134005120d88e29f1eb606421a841bd7d61804000889190007de604941746e432dc64280230040039bdca1150a1c5171a17b0b413ad802423bf0008130aca05da4b6f9883108e84dd9b1401082434a43ce05e2cb9ba40880871f9488a26221018c5051080313f4d03bcdf74024011cff4a004c93f4c01200585fdd778f13c4a7621f0c0008075c00d2e4a84002aa613c500bc00ec8134420014203327fa827f2090d0367740760095227005401842061a040496c231c1bb290e118413febe64000fdddcd4009ccc10cc003440524c10140a1db00400a2246ddff2f2ddc20550c0f96ed5005f20207019400004a6810dda0009c20304e8012c6784a442325f4e123c1ec11306011b97a3b20fff802804908a03b8008181022159c4fc010c0218013e585796801d4d70212e000088b4000a02224596540854e0836bf643ca820201909035ea01767502e0e00182d84202000000d5e342336002f398002400194a69360b91ad40028ec8141e2421952da8600000033c00a30dfead009664100800015ae8029f8d68a258fd0a01c11072909001038005f0a07361547efd434b13f40c808cf473e29026281003c00280022bfc800300080093fc0100800b10001a2fcb0ca04d2ac4402930377bbe51056c5a8e0b162719008f080001c03934a64299810285cc8300073d1118042438c24f8f0710c041132522028481598919504580498b64c0814080f208281973f802408f00384001808002400800024540137e0404d91000a0400c018201240b0df016f52e8232cbb0ce515a800aa4cd00e19c9a205b4c0a9402601162475884ff8b903003124f4095380405a2410df4b135680800180810476843ca19082847e5f2ef63b154e548125200980101980640c1820400b4f82603e6a3883875013300968f0b2a2bd2002401eb3001f3682d9f83c8089800216d288307b1a51426c8a189354809682a009a45874ec2f72503e93c7d34d06b120c8a27e211f8ca7624714e6674a802e40080c55030b464019],
[0x81c345bb1801028408f9580408bda718b68c38b7400a05a0622c4c41e208757803d053408c948804f7220029e00ce939719cf8209019b1ca4ddf5fa1807d3ce49c03a704c20c750810b53c07703a7102615c01011a13b2363fd8e52e629f0100936bca01c8cbe1b200104e967fd49418131b80a641e21a07ebb04594e9000814a1524c4058010910906d6b48012d808dca4020cfd4e0818804803f9def8421484416b4873f5210210f810040d978b60a6221d1901bc1033200d085ffac3b2033380b097804ce7afef7ffdd525e8395aa8011a04f00400ec0320d7be1db84e666a40052420ebddf981c020cfa186408572fec5f7f449fbe3fee00d230efdb890234c4a00c140007ca212a99d2448a01048b1973cb3bf0c6bc8386118840048585a4923e093238f808112302881b338afeff01000ae0386fb541b58102008940e418fbfb0090124537315a307c005592092e0f4201801eb27a1650152370827ff64006170625bec8300c0080000a803453a266cdfef73c4a4df7c229e864084142720843110f63038218608adc1d1d1f58920e4351aa3407dc180ba02538003000800048325f1a016aa02168ccd891108a1402373a04e5ad49d9806bd12e9906c0312c13c41c2b24e4635173da246270802a020b25fca02b50e567df48528000b556104800962f84882c844001c4fa8e144245450879c0023cb5461381c0709f88190e6104c3038724f840c31cbc4002c73cc0078e0011607329c008984f342ce1aa1409042f4e7bed8490e7bd4508080fee4dab50208903981440f317f11132074147ec042a5052112001004a15a23faf953eca2010811042a603004103866071cc88818a650910c74c385d5324b3e4f3f856cf115000402f2bd00007e6943f2308ca57726e03baeba01ec01a5f542be599d6b4f84309561030981611125bc37e269a28cf81f404b205a086bdaaa016a8000485020a2b0000040002b80980241b20031ccb00026702010524251122d0051444d8152e94840312440a070294313880267d420b7a6104a80244ea0f00080021d801358d8ecb40901b20044040207,0x7806045803d68090111fff7040899ff08b788c20006d021deb7cfde9fa16521397a985b42899441022407070faf6f206429cc40208015cb5730b831e2747d3d64958387d8cf2fec4a217b35a3f23844240e007b691b7af222d088cd43fe9f09a0038bebbbe6214ed914ce62991d941542a1cc02fdc0eb9a054ff140f0091c0c020042010832130b3a28a96b48292c880665b84effd312568a04900766011a0468e118b4b136055b2232aa82504eac16751c29a9ec49010c51b180466e1b996039200aa0f81f9750245140500004e19da8cf94118f25209fe852441ca5d6c60614080112a1d14cfcb8175f707900047791a7c06e315c7b783f960086237d2b040316f9602f1f0697e54a820209ca6caf4490c00c2d1a0200002efd06cc27b494c440175638fb341812110204a8616b808eff4e080121099bf21535234a9a21d8e5860f83942033009e3107f28c040a03d5a81b190470fbe7c00050800c68c26bfe64026a2241d18030097e80461a1d2a2d83412dc2b63b1a4fe8fb6474d017b251248005149962f6ec6fa086dd2c7c64409326c713aa9ff8201e8094d52802bd6918de6bd4a1fb7efa7bd06fc87090515630a8301026fb011b01005259be3007a0380851402d541c26af4eb3df6e3278122e0342717ddf8facd205974b88196e6039524df2a41cbc7ae83120c02d020c74accd0c4a0a34e5fcda9d213f0204b04b904f1427634edd7dfcbca39e31a1aa502a3b865420306754e98a449c6556acf30090011b39bbe0cafe2ff9b00006a6cbd9b13730a784c34192800f0485e8183ff627ece4e406bf6dd7bef2fc485aeecb65212b0a10d6117ccf91a9645e933b410f84eafd388d26220480443f263be2e0f836ef1454cda0a5017a0f05be3cdd2b46489580a3814804008b503b99471f2d83a3ac6409a8cc207999b516c0c9a5ba3e3008a401bc13da70a95ebd03a2f42cc347f596deff00000e601614fd8431c98023881340005d0200012c6a03890122021258822f10907033664236218cc1008064200304028c3798c84ca00c10804b0e68001e10c3c050899128074020086,0xf5ea832c74425be87aa1000fbf72048746177855fad8f98094080220c5eb2c802014528001723375542d99e04176387c4c86491df6fe032a0554788189b82c202005450e934f008f71fc082180dc58a1110a1c616000004c8c0200280004008976c00144413909e0dc0205062a06bca2908267e0bb705456a141a7a0b0071f55c5fa1fa7040c6708e5914141516d073fd84238700200d2449be4e20483051de973ea70878405980fce0307fa4861368f4891e260f9e1eb884ed03b91024669794c7f0ff07c130800100232a40e111600660ab62e11a3cd256c0baa65e205b11c817fbc58680020067e862911449bf8c6a5813214ff08483802c00a9cd00206bfce9048550c0f96c096175602030d9400006bff2a6c5a119435402ee317ff32123832941c4000407c16ea518179c88390100817ff609b64043284238556756a7182900085bc3e8b940ce906db172382c2252ecf2d80e80142fe8ac09148f0180009bf810f9cc24020de20176f5c060d40040b9321100c0609004061a0a2bbbd001855ff96e6a1c0811a7080c23e282408c21b12caa61210d2965880b28c6bd0cdee61000210145ec045fa48820a76e8f69c41455efbb0012a0067581ea6120f93fc2430073c2d9c81010aaa8248850034804e8080e023c4555988008b42ba2419a40efb0075903a34713420060384df1a993b0b890e40b15032c4acd882df74fb105a032f9000900c803880c218119bcba01024861dfa1842e126522468aa3510a17474c9044810521054004400c201174164ec8cf045142ab809230612c2469c0001012530489249080625c00160040342ace15dbef0aa2c910e4d51b804884bc10691c300352e8cdb27f394843c4191d07cb10210312af48fe29040040c162dcbb352a3e4cfab6e2eff123c060a8a00264287b1fb4d4b3cf8262488909301880406c547e0440fc05ba5221421555099b01d34a492100d000f819eb520073ec24ff9ce2b4bd1c02fdc7e690d63c56bed4bde82748416a7ed1a903cd49c0635447693d0035d8863b1aa320a459f3de53b45086eec06130060078c4da30b624298,0x5808be24dad4b40aa206bffff71200250c7205008b75f810190001201d82ba83b00b21c17063aad320f8b8d198901203a03023dd6d660d2d2230a0776e82d96309f4c827f1538330ca0165e08ac58e9110b1bc7e008411a0002710919d6010089114208c100400008bae0000802f509549e835d07c0066b9526f00880863e3e90aed2305a0c42ee5061ad4a7c6d07f723004a930280142673b7d40040049da979ae1cbc183acbfc0044475bb00024b8090025783e404b1104c0d348052840044c7f50287320795a000802284810c7e559308ce18dac628179f70901a200811915bfea91c04920044c2808126e6880030401b0280801141d313fe21c4830472f1cb3b59d063bf68129c556425b11140fb64668c00cc0a294300f9e83798436032522401f68dc306e5925ce5b7e4c4350100b0a01c1683800ce71c16a0217004004004060c6f051800cea18f0779a66c200183a5224f444995a8240ad0177d000837c880040800b207f2017f3104608bc01c9e02081ca381b2007dd61792e42cfc082018ca6055b879d0bf7002cc6420a42099a8a9db5610032164e75ac7af41b76525460580828068040d002705ec1a27caf3c005901a429fa47e84275946781fc773a0382186f01b9ca517f841080f700086b40a00419803088504b4012ba12aa9b016056dcc4605e2793eae1605655a3d45a1758c0f1043c2b0cc001381503866b88a989600a2a37f0388a5421e5568c300c80113cebb18fea522fbc0d975485d7054c860108410114801c2fa71133021b254bf59b23804212585c80a8392509350120ed1891a010cc00c458a4d824b0cf016d5aa5536b5131f703eda399f8e3177764198f649289b82a2844c0c1964078910202bda1f50d444f0f8014100d5b5f128c9930844105f60b34180ed8402e6804703b8762168525680f821259814794183107b006bce02c67100d09d16573cb83afdf4d4da282007f9c3077b48741fa04503aee1c47f389b4b99e69d27eae29b6f68f67aebaeccb9b5c001670e836fd880bef00112884337f395f0aff664d237664832c134bfe764f134f44401e],
[0x30040be989bb84988000008000872fca62d7ec20009279e381ac097740d678a880e937283f9c3a2c404d63fb051e752c7c470b1cd7d55c13a8030a0248aa2da630874c9f7d0300730da831103cac18a005691401401ed429e032fddb641601128521d092c1ace2f4893740d1de93c411641ac2400580a449de21a4078007ce2438aed6a08e8c42cc5a2ac4402edec678cc240800004a34c9b3fcd062604e42f2f3bc8cbe281a964c2024e033a47963584800a69f261059d10e904006c280f005ec01c8b833c1784926680268111aac5edcc8cde18da232c805d45591adf8203811bfee9fc04912164c31ddda5fecc1b87e7d362b09c71478f86fea1c410d49502dd4219cc770005179c0d6221a3bd87bfe4a08184840209c12780007af4227553d20049c6420d10278258e19c92840781003008159eb20b5c73bc928821788810000781106f344301efb6af41741705a5a89b96201639990a3e248844173c0020340290004a103207f933ae6419e0940c0c3e4dc8b6b80b080b863303405398e82ca01dd87241c110a57ff3dac4f8dae0939e6e91ffdcf003256474011000f5a76d794755a0c06a68bf8d0e4f5d6d5a3b5ada160705e0420d85ae74261f567debfb63b3fc000ec8c94087a3fd0c3273d22886fc54801f1ba9889d14b505228f7308b056f75fc0af4a42fd5f39363567abec40c933860926db9935ef0f01e1d021f6c94a8ff246407a7b3fa82ae10e53cc53fb499a3dc02099acaf66d869b1f4691fe054d071a06498396ff1020e7ebcf8304362d620fc5b05b0a59d8c8f83920a35f4960a35ff0a11f35ca049c20f0a8040513c7d9003215b6e8b091b4200000c1a80683600124e0292023026cfbcb1640fbe7f207b1350a5546eff7c1d7d120b2069550932090512df42237100ef836003728863bd7ea32824cbb4e8006c01bc66d18a947b087be07b4ea5b5fa97f85341da00680400022822017b768a7338008001c51bf6e1fd76289a6b91e502224840114a20f732c080441002f1027bac826d3c5d32b46bb62d39afaeb1fa8e262f2d10742289c232e776d5a937446429f,0x806403279044040090016af000050a0974079004822506631010022480912d809b78a5a001200144240f010645f18440004cc020f7fc3bfe5f3df81ca77a2c1009597502c123f8cff0e00c7f8bcb98e805081387c0011055cc30a82259c4000973e087ec8095af105c89a5de6c9580ea000e26f7f9285654ea44f3a0300628ca5df21b32588c65222dd2284b011ec6b0332672e300cac6ab6aa7e404014ec2b079c86084220544b3ce4140b15830300f099161014591a9094490e084052c4978320195601c330c1176620260531574a1433aa62a31abbf7c1008b4508091101d85ffe92c880010167e0e20ddc11fb844c1852455f64849de039002e2c80f0800fdf79414000060000612d24246051004006609f208c2b39c157fb003411920400430d09748fca19106e80183cf2c803010001d7e6810783538cdebf75457e23446004044760c7e20196812d437b8344225163c1fa47c662607e880a8003408028c83202d9c634020de8012fa0c580ab805c09700108c3a1200339e71499042415a15ff8e84808b178d2c007ade212fa880194a88045220c21600828731112052ee604022581850404c4058000de6f856704b58244281a122227a520723130fdc9051213b7e307f0c2cc8c2c20c1480ff804e80000825cda0790981bfc27a96083e90fb0056903460ad1b661f718726b48eeb0d0dde40d0343d3ba8e003e178fa01596e2e8840b2601840808a80308b85492c0cbeee12e1b8344242225024b5009594344984d9364e015488030f8091a3021b254a6591b22a20112062004a44b9092801653c0f92c842c8050440a408074225e1479c15ca4272332243658711b1a219e62639ab4c9e3bbc7aa888408110c0fc0902103d8501004010084204120282c2040cd916a734027c07340a0818440035aa87fb1d431afc426488928300096198c555805400369b352f9c23c3d06bb3df0b09cd1d50800f01f7961047b8c50403d623c811c23e4d6e298896fc9bb761e6202004000057f21aa7ac003737f466bd9ddb890ec119cc832b51df9b183f4a321f8a8da73601941650a300644099,0x4a0f4bf1b990b037c48e940040889a73c96fa4217112815a0620c4e41ea47cbbc03f2d63e9c9c80684ed749287184e121033365acfd55b09a4547982000fdfe7c6a1cc730d51064200a3110034881ca48d6930395fe4fea9713afcd2623bfef68020b8825d84ba1d0a3114e1fdd5ca008052a2402597a5c0feb8a805817ece0578b6622c29ded8d10b0296f4821aec701434000cfd4a200817b4ca10c2596296f5ddebce2156020c202ae0140a9aa148000e3c1f85b21d1084aa4817e0c35682a001a22fb1c9680927f637e6855c3c5af8c5d72491a222d80100d7bffdbe40fc417ffa8ce240dfddcdd1c8eb510e81145efd2cb7e0fffa58fae0124047cdf9802fdc6a34c500002da212f2220221597448639f31b93a409c0230606b8000e9ecc4a529f4e32381011032305dc8ba3ca8fff010007b0ca4bfd5189c002235940b2080f892081044007a7841d79f40107848a94c420163881a01757e94078826bf70003802215b415f5e9b3ae283ae2800d8e5a4dd2b6384f4fe7803b686048484020885cdc61e3039088608adac4781eebdffe7b97cab5e50bb89800253840bac6e448d9792018027ba42e76def87d7a01541a2b3846e1031985a063aa0f547ec97aeb1fb40c4187e463c003fa34e7f3c7fb9242f1fca316704885bcb50bcdbee350505ad5cd0308080ac4c029147da78c42424711e4092abf3567aec40019dfa4358872882bf701247bbc937a3108120638dc7d9a251164732dfff7985795feed11ccefa0e588e5a98140e50208aed8b7ce0feb9624b905885808a905a901340f4d5fff0020d90207237ea109f6036ea4414e1c7510a06813ec098ada2282207d0c88808e211b68d7943a6d737037f1f5fffc5ffbd333f0ad3f500005d6f77d032869573b7e8fbaf0675b0f7e594c6b750152b87bb974750820cb348904580189e6f98ada00f76cb0436eafbd3b97f49740d5050a0e2a27d72381692088f30e0920434c9bd0007766298627f6f500b24c14415a006e31940112440ad61ef3bc02f9187f3398699f4d1cadaad9fd8a262621c864368882a041484524ff4d9fd7f,0x800002069142050c001800006210c2090400172c8f8a104850b13847002000044529c144432b042300309586089302ecc8004080004260948809859a0200039463080b03ac0a5ad1c20500b57800000000000001b01028c0001090404010829114530800904001106081802020d50e408002ad83810290043050a309001e100089c858400230cf4a840002cc402084852096000001481a0481264a306202000200411c628854002040023a4210227088150804220400000100859024284055e004090001005424000308c14008104220a10cd2c05190000f8026400401040108005712800000200841414aee040e9210092480a0003a3000fe83e903200d002004bc8084400508d400400041e800bb601960a20d831001040000c2d390601391010080600108269079e400080c0d000030001867304002222033cd4020284c09000a00ee1a0240583260b4001a0021220c020000832ada28200100873c8000d00002044a00a202100000000100704000212010008060020c46080b200840a9086221001000c000021f7d052a06c00000000000354809284164f00000004528092106048183041440210801058005780bc015ef20004014000e1795102201028100a048001e4009000c380100000010040cbd04003c41ddd01803480422410008a32008124c820270381f500a0a9810ac9580a8080001402458418301e4000882470826d008e41280032c048007e91a4321024410e100ac00400044282600020e35181018228151382f14b00650240c264c894000041a0c202536a926a6ab8030a0004f11263c90580050001404000b2431230ac40011400042000140c0002016006020010082040238154888c800110002a000280000086a06fb7869880228028402364c1085a29890e08040a3a000828014040288023214104a7000258026000454227e08875330800000446001640108c06000010028080012d6030030002000018026e18810011d48051002000041000020900240d065124029c00c4180002400002c02203221024460065400090c801000014052a6b61089000040280],
[0xb7e9c326642f7fe7eea06affbf74248c34811855fbeddea19498023245fb29807b46fa4bd776b3ffb0bf8e6d0197b97c68ecb065f6fe60c45a68889df7d00c11bf7ff58eb33ff82edc740e7f8bdfd8ed990a3fcfee4900d49000212919c00f6d7bc1476c803145e0ce8ab51e0802beead4ce47d74379465f8105ffa0316f39fb95ea8b3f785ecf2ed471294b7d69253763407a930280d6e7eee7fe0083029dc97baa14b5da08d8f1cc4547fbf2603498411de3601ae3ef88cef2fb99056e49fd5e7f5d685f230c50508032aede15d6a5673eb4e73dadf6117cdb2a248203b19995bfa971a20020067e8a0125ee79f8028101b8480b30019e011ffafed82206afdeb3ddfd0a0ff6c0994556424711950fb64ffec16c98f39425479e807ae6b6a3a1b6cc1f48dc70ff4eefdfc73ecc47c0100b0fffc4647c002ae4a4fb54576a74e69000c7faefbba40dea14db3fbaa6c02536cb1fa4b466fd5c1ab6b94847d8009dbf902ddda0025cff2817ffde502ebc05c8812110843e5b2043fce1fbbbff4bd8d77b9ea409cb879f59f7924c262e0076dd1bcac74420109e5746b5ac7ff47366735960c80c4e8051fa79831036ea4058af5d9e9d81a52b6267b85b65102f93f8592ac7be394bb1b9ca68c24d99d8f7dd1fcb58a027dd152001823fc254f310aa9adb00769c0e047d13abff6320af96abd323abd840f1c436ef0cdc83f8b003546b68ad99cb006cb840314e1431f452ac306fa25f3cf9bac5674b3679049530e5d6ffef8c893855111480470fad1537437bedcaf59127c2fe9bf26e92686e7d09a881319d5a9088684800d043e4480500ad015db6f7eeefd11f677b6f8799faa31777e719bf4c93cb9ffa3c09a48181d078390eaabf81f58ee2df4f861c300fcb7b42affdd7cc5a01f70dfc4e021441266285b03ba76a1ffc6264ae82d041807990455227e03974db2527942547d03773dbafafdf5d5fdfff99ffb93067bea74fffce3a4affd80fdd7fed88d7edd2ff2ebaa2568914b6baeccb9b5c8dd630fc77ffd82bcf88610ca4732b155f0e5d3f4d2a7fac8727154bf27e4dff8bfffdf8,0x5888ba27c295b606aa1010fff732007508760517892fd800480003205e82fa82894521c17463aad562f8a8d191909303e03423dded663588475788158880c2030874482331d00320da80444009c58a9110b18416008411a8002510900120100881140004108480008b200002a06bd09d482235823d0066ba102e00880963f3fc0bac6a5540c424c5161694a7c69057f19104a100280100653bed66282003d8971ee74b48c3f8b4e0044075abc0166b8000035603f604b5104c09b590642c4044c7f50b87301095a000a32ac4c12c72571009ee50dac402578f38a25a200815c157feed3604920044c8828006eea80872481b01cfc084a3d029fe21c483047bf0e906bdd0e4f9691eb5756424319140fb663ff282c9a829420082e8b3c8436033d22001c624c306e5927de5178c843c0100b1a01e36b2400de23404a02150041849040e088f1c1840ceb20d3779b46c012387e6020f0409bf80240bd0943d000013c880040c24b007f20177310460d1c010be02180800c0b204449a0b22e84cac0828584a68150811901f7802c86400ac219928a85060050b216cc32ac7ad4096e521042101028010042c002781ec0a0bce53c5ab91004294a47a87e76146781fc673a0380089a01910a11420014807600084bc0e00210852488008b4038ba18ac0a012255bcf450522481e2e124df19b13052136ee0b1003a442cc8111f14fb867b0aa9c5401a28203030425c31e556ac100480117cf982a126522638aad510857745cc044808531054004c2fe71113c064ec9cf5833388c2125b0c92a03a0400150120c1189101008400c419605002f0cee16d52e013691124c501b80a884be347b140081724dcd993abfc04cc4191507c910212b120f58fe04f0f841c122d4b9b52a7a4c1ab6f2ff7083c040280002e4807f1bbc7e3348125600f9211598304149835a7b40ec1602c62100d05d0bdf3cb80a692400da282007e983037b4c343f804580bee1827d399f4394b416b6ccf5c92768d06a6f8fcc99bd49c06716836f9880bcf8013388e335f37df7ef7624d0976640230036aef674d130b404218,0x3014344383d280989151010000004f8040468faa06000046e84f3b0de006d34484a825b4221004080b0240727c66b485c308c9800900dc250188847a010a018e09403a0dcca0c1c4a280f2c04343a31266f4c40000179503cef5aa86c400000a203e85b322e7e6f6b1450ac8d4b941542b31d82adc2898205e62015e7e91c0c03a05084088a121802e8e84000292d00080bf8760007f29580000018f7de86252021088283aa1350233d0f800015c4837f6e1d39f601c00e63b05446418102400b38098080194e7a7ee61c85121a221400ec24118e2532aee8728155000d03e422a00012e9db612300015f7ce910407794906456117c713c334200523a91f08402144020232800902542889bda4e66ae40198001642851d6bcab0011f025b0154025816801620cf80a1000028c12180270004e0801a10037521188a14dd888b84596f07290102245b9104c0044044191dc84101825b4a733401600942f00009420c0067f00205bc8000d7e0846109d243e2d01e024552431001b4021800413934376c226819e4045063760068d3f771b90000404418a9ceaf4460390811000800818da61c37e637ffcdbd00700588155d0210802402104ac4959803a51a8b904e008045384102228c0401adbdd0a100082040b4050810372ac77e7574bd0196e75061321fa04bc39f834844041edb20e3140dd488b1bf0e7801929323ec004b04bd84f4523224efe78f87ce00e4ce0b89514fb03de002020112c8a4c9c6016a451a09100473b667ac66eb79bbd410eacc010000110828cc05186c04b32507c19a8242004e50e56f7e9fb1df2b241b0130bf421e2204002111a6881090007c44000c68009164400960248000428020007620820a0040405508200ea0f06382880214042c0451200000d00844020065610c899f784e04da3880219116916d283e6c220867411840810b3458980802ca2fe28c2428000040100000660042cf10411928001905b40027d0200010000412040010004ca9767948052210242b0221ce93804025d420778c43598c848820c10080b2d0001238c8e4901c08b20074020007,0x8ff1fcdddff9ef573f7e940fff7ff039aff857fe8d02207f7ac3f4bebb1dd47f645208cbf427c5c3dd90ce1be67807cba57434c3312a83390d957563d815d3efd6228be16e8607a87f4bd8b1c8006717fef6e8583fecfec55ffd53a7c23bff67decf6847bedebb1f76711ff6f76c72a65ff9bda0bec7d99f3ff80af44f68d030ef55e5ca25f3bcd53bb5d7b5ff21394f18afb57cff7fef952c10399d5cfa5f1f0457ff5861ce2e41ff9dbfedebbf9e87b6fe087f5bcfa62ff17f37a83a150bfea1fe65d7ce9fe2e5bbf7cd5bbbe5b24418cd63dbde54dd93ebd3bd5a1293cf86fac006851fb6fffbb357c2eb3bf73fd6e882cbbce0bff86036aff5c127edff3fc00821ab308b9faf0f7fa9bda1fc6febb7b0613f97276c6befd86f903c9dddafdbcfbbe0b1039e7fceddefbc3173ff67effff77ebdf7c34a91bd7ead29caf57b3b6f870eb3cd0febf007c10488673bbded4736eddb8a00c3fd7dbf47b60bf7fd70bfdeddff7ef7dfa17fe509bf39f107fe3e1f227556414d5f30001e10fe00beadbbdc62385fe8f870a7775213581df3f6d41116d9ef4eef69a7f4bacfefdc73893ebffeefebd97ebc05af7b38a13f1caafcc6e12f805fded5adbac04d8ef8354088cee8fdead07fd737c43dab2c5809fd777ffffff9e2824377fec03f6d4deed5e1e8bd896731cb74dbedf19cff04686ffea762071f2fbe4811b3274ec7e3fd62b286d703bfd19a67877d3539df6ed757edc35fbee70e0d33b9add9ade32afd4a2aab337a6cd1a36d2980b4f07dec983c840005982e99cf66e7f5dda56fadc6d5c8b69f81b70ef7f231dfff3e1b53734fb8ec0ac2ba8ca82fa2d5ec1e70ee4d1c069f5ae664910d964455839bd8b4eeaf06100dfac254fc281d5f07b9322afddd9d2e80002663b5fb0ac8c2e3f5578df7e5d4b9c42815ef58f212367df967e51a08ba24dfbf703e4fd3d8a4a6882f4c0c30c0f232b2af7ffd7f894a8f284c7af5fde3b6f5bfff68bee78df208876dc9dfcedfdffbeddae51ff57cd173e90f0fd90037f4663fde55136cd0a8a03107d92714e9bf7edfc9fa6160a7fcffb9bfe7],
[0x8dfcbbb46c045b60eaaeff7ffffada768d39d3dffe27a2181732c6e01fa9aaffb32de53409eb41c57b7da9009b984ad387100483eeff988272c20fe5be77fe5840194772030d3f4b516b49ebf4f87ff1331edbd7f1a06b6623cdfe70bbfff011fef6bbcc1c19110b6c38e1270bf1b9a291a71fcd03f665f6c19eb3f97e96191197e37ff70f0c5573041753f5d13fdf7f2e80309fff04ca3c0abde3f99fb49dadfd8f13c6c5e36bb1dcb957dc4587bfe8af337860387dbb2a64cd7bdffbefdb7a01ffa5f7dc6f9ba69d15ffb52efd0f9af233b42601a7e7596a2f6aae9f29df7beb3feec8a0a2ededffe200106099b883b37fe7830240a639cd0007c1c6f0f7bffffffe55c97ff6bd80857b9f3b49341448d7feccbffd1df7fd27df98d584784a5a7be377fbb30f7d87fa71b3bfdf3b9ffff8077ec783feff80c6b181745d767a839fbfb4fd0ddbc66a7db9f3d7270be2b7e64a7f9ca58c41fe8d81d73e3c3fffeaffe85dfa19ada3dee01feb1ca00da53eee89ff7e3df6bddf4f96efcffec6912f357bafb4d3e3afbc8808af8db9f2574b397ebf8410213df78038f5deebf3017660408125f1e8106242ce0ea56fe84ad903465fe9dffbfe25f75cbe367ddfe9d300e1133ffaad436bff05822e4227b482ae80b2f7ee0f2516562d0b47129a00e370dfe05f92c038dbd0320a8d088b15d1135b4919dcf103f76e49c81ee6380383ca003dc4102a18504484fbdbd5806232c00cc21cb11c360d7642a028d6559a9b3574d8c43dd7f8d81d0e6cf0d00133fcfffffef2170013a14527077f11461d7c207fe17ea8950940c810c0f9febbddb9fe0ded5ffdcb2a5957c747799dfffe9cde597c97fddd82ef6ff755721f3fc9fff955f3053d81f6faf910007c6d51fd6b5be3fbffd79c8bb877eb3dbff90afa7fd8effe7f75d67dff2bade981b6bdbe81e17fe8384b4841f8ef67fff1655091300d43f9ffbfed200f019e9c80df3c86f7fbf7af4891e01edefe7b7acffff6ffbabbfb55d08cc2a209a6587cfc1e70c7fe95b2074db95700caa25e273fec0fff452eeebdd753faf51915f5230b604218,0xc2737ba4083da01f04016a7000826042149157ae87a77e8011b2025200c5f8ec5b839a4bfdacbb66e9dd771d0189c1e1bd29fbe4e6fda0c7f2aa8e7ceef02c39bffff7933171f93bdd684feff7efbbfcab7df3afce4dc4f432c557f9b9d60ff7f2c7576e001905066ebaf50f9a2286eb45671ed741a9e65d8004fbf57f6ee8aa27ebdffa765ecf6e5674684b2f4c3678af9078830084fa324eb7fd8b1da5a0a2f9bc8494569ae2f3fcb7b092f30d7b48af3d6406a28ffd7ae4a7a082dfac7dfcdf8147f01ee69efcd889ca3be2bfdcbfd3f6ede33da9843412dc6080cd2f1ebbbf3fbfb302eb02247e3be035def9b990bb7b7b4a1eb605becd1ff7ffc1004110dcb3b5bcc130600169c05fff7e79797bfed608cd0ac5dff7df079170ed00a7b5bbfcca1f78dc3e93ceed8ff70f0d445f10030d7f55677ac0cfe425db547d6235670f3f5675ec3a520fffd8f03ffd4d5aedd7087dbd37afeca69abfee31f7c9409fc3597f9b80a7fcff5b3a7a8fc02bf9e702e9dedebdfae2a10bdc697dd442dbedbf7be7d4689307ac09ff074d30b2173defafad651c3f2d7e1f74c520152fa47676d955a7e040315240e965f276ee4ad1a7f8c474ffefe76fe2f4c3e07cff80bbcb6ac3bf368d30b8c914c20d5afff6ff9fcfdd40242e423256263fd79669f56a7edf6f579604b80950bbeaed28229cb003293be97cd289b4285fc44ffeb00242e969bc83cf4040384f758e2ae4e4389c51cfa34f5ce1f08c03eff611969d22cf7ebf6acca569e5c05d0623fbfd7d2b001f376e67d323d367d7fdabed317c59a8f4c931bfb89409607bfa10febefd9d0d240dc55d17dec254d38aeb739755b0af9160345deb4fd30f3c7b2a618b0b40e07b4dfeafbf9a0b74485f0fa35775222242a158ca1ed441b9f477f75a6b0c7b0180c0083f655239fe0affee83e6e434b9f37ff81fe030009c65e7d77d73fe87f7cb9b0fcd1d52ffff39f694b8e7b8a42407c7764f7ff90f4fefaf3caaeeb6b7b4a378035908751ac44b830511d6387fe7bdb82f9b395fcc975bdbb17f2a5aff68231e98b573d5bfe3f6e87fb0f9ff78,0x3791f041c7826fcf2f70008fbf76458a30404bda0dc87ce7e84f390d615a80446c421a43c212b6bbd9808d66240734a5cde439e51102a44208a0046318a021afa6248a0c1e860101031cf4944804631ffe96ec482e521091d2f5020ec0040e640d0e0011a2eee2f2a3c71ad04622761c3bf9d91006410a021f214c524f69301a8a0d14c8f4f38a88c84ded0a50e5330fc9edcd1002ff1dd7e44a0de97cee5f79022218292880b80011901f6b17750e90fe6c82f9184e46a6bb7797281e10a0816dfe08904004e2b5aae1c853f9a062610d0c0010825e5183ff031d1002d2af822e80041c17b63032000817fa258446aa6002d9200931106434701d1d302d0e7f0000002332cb9fd2102d8ddde1caa7840198601d4645ee6bf8d00f9417e692b2bace0e88144cee6ca000402c30610737000cea81888703440a1a0d62898a89c13d6f074b872305fa9485a60c289fbf87925083a07a901101fbf2376bf0701140113cd7d047a4b4fc006cc515f259f15f231a0c2245da494b01b06818206b39746560003039ed4cd07256801001581db176c41146daf1c02d48713338ad7ed07301892f28edfe0f9e99bd319300d0130b8a181de07d104acc978d4b840f889017685944ec410be4bd05036e7dd1b9d84b5d113088e811c218ba77f6402d47f313d8eb0010a14b0f3f744b4c117e5b046a1fd4aea0411f2de400910537bd1e83057c879c517ceb078f87848f841cef104ad97e7318b3e8eb89d3a9099fbf8382756ee08a277b2651a067abf1b4db5896d4830400059dacee651cfc8555254d8166038a801a20e76cb7bf8010fb221b013009891e1aaaa224fca30875381e72cc482f2737d32c46013184300928093880e62000320ce84244f52c0ea0f82080a82ddd3d2e8000204050f8824ac0406f7d0da7e754384440b8a600f040106f7a27ee5a1822121800b13e43d01800028881800bf624a412000fdd709e696ff700c73a69fc0905b3c026c1b1000080100364481a08ceddf27dfeb8c8889b5213e18223916a6dfce477a60e2e75215a602255809fd071361afcc0f0830bafcccf9fbfe7,0x30000722107b849090010000408425cd60870c200048002081ac0973c0867d8000d160883d9c0814045f62794176710c70c14200c6d54729ad167a0040080c001083449f610900b22cb4230034b818a001691401401e8420ac0025d12000011200015012002008e499044011b80c801164026260b900b449a041a4070007c92070b282218a0c6004b3a800402e8804b054520260000020c182e4d006200220c2f3d8e497d41c10422264e010a848614f4080a786430019d00e804002c08054058001582813d11848000a0228101e8c1ec4c0cfe94da03a3404d4c0c08d68203c117fa843884902044c35f5005a6ac17c1af9201ef58e4c18cacfea40590000400c9001dcc93400407fd252221a37d87bfe6a09224802009402002007aa7b2505012014144400500368258e014908c04810031080747020805520820c801508808010381100c280250a7a4ef81740c05848818d02016bd8d2000008804903c00002400000006242007f133ae641900c00c0c0f2dc8a2180b0808820201401390a80ca85dd850014010b717f551e06880c8939a6e9074e8fc21246c54200000f00fed79057120416e107f840e4d806c41511e5a108024e04204842a5426072278293822a0780011a809008ba0250c7273422c84f550000311ac909808b507804ec2400254f74943a84000091f303a40312a02800973e609259b082fad0e00150fa187c12aab304d425a00372422210ffb10403b485001600086842e66002303d02a11e0548054a004382d6770004a56b4f01003628620155b85b0a5888c8323880a25e4924835af2404d31cf008420e08a4604f3d53140321594cc00912000000180a08081400104ec19802282e8a70b10407f67f217b1110a5042eff781d7d30022a2c1549301b334037c203f1000203200020281bbaf4b118248bb6e9005c0108061808f87a489000424a2d35d257e7db409a4028040000282e016b148a733c108000c500c2e19a64009a60806400b24455500220d1000453651248f8c06bdc82693c0030b402953b10a8ac19f1d0022f0c107002000010e746c401330424018],
[0xcdea8bbdfe79df787bfe950fff7cb03bbfa93475f892ddfe7ec1f49ebfed7ebb2c54129c3767776d162dda9fff690f7a2a520d3ff7fe23690d747981c195de60700745e3b3d506ae7e638e65808c5cab55ea187171acff5f4d3a51af463bf18bd2d968477fd6fb1d5cf30bf6fd46bdaede8227f8bbd6dfffabdae2ac8086fe7fedfae32651ad765d7bf13bffff690d77912ffd7cfffbf3875bbef674825b5f9f75fff7f6396e8f4def0fafdefc9ab4bf10d22867ff61eb0c55c8bff12457eb7eec7f6767fc9a0953337637ec5f51e72571c1f7ff0ffadd03f8f3be7ff295c11cd57fba9d7d14ffddffdfcac85f7fbf57cc81309ce88ee85d02dfe29c67dfffafce98699f36cb9fbf8f7ff662c3b55eebb763ff32bdba829c27906ee0389d7f1f6523b1fce14fb07e5fffffd139fafbe0ffffff7f7978e50ebbae3acf2bf5f57b1ee0c0ecb8fc0fb8fcea63d7f7fa16fd7f3f4ecde3ba01ca5d6fc8bd86cbf6bd61bf8f8fb8fe5b03ff37f77b3d7fd85add3d972130840d0f7e7449b6b2be84ead89bddc6ee33e0f958a5f7d23e8049e2c20b129aa54e1ed2b3beccbaeffbdc8def7eb2de0203f9682c47ce7a3abffcb41ef5de339ba0153b426fba5afc166fa5fce5be2bfcec384fd73e83422a34807ea06e5f67bffa204769a1888b7af92cfdbd0ee9bddc9df58352bce5f7f1b7de39c53ad7434ec3bf3a7254beeb53d976ffa67b0fefc754db98603bf033752beedbef9d84dfbd7ffdceb136f6667868bd99855f65dc344088533c3400cc2ba7f99bfce0ec88fde3bbaee233728c92a6ae86d44937afc11f9b5682b7efeb1d615643f6fee16f52b88b683f82cdc5a842aa4ff307b948ea37b69cdb57febf9e8075a9df7e910352f17efd8ff15f0f9d3e1edd4f931ea3a4ceabff47ff9036a7928184fe4d9771fb0de7dcd9f7721ffe995bca041e9834e7af46c26c3ffa34a791fe0d7fefd0f6b2b2ada28f27fed23f3ffcdad7f9e6bbcfffdb2fdffffd7f6bc54bedcfce935ea986a7fddffdffd5622f7f6c7ef99fdbdf8ed9f9953fdff7df1bf77b6f1cffef6ea3094aeae74d333b604019,0x479ff449e5b9ff7f6ee0000fbf756b0e62c6a7fb7dd8d9e305870937057cd044e06e5f6bf646ba3b99a0de9b04108db9b9ebbbdd11029c1588cb86fb418a01afbfe6ba81be6cc1648c9470904b37e315be77e8682e5f948952f78b8bc0000fee0027c4b2c184e61623075cd8d4bb7e50f5f999024659800b5f210c56cf68d7f5aa0d804da2d28a8cda2f85007ef3f187c0e40910024e3c9db5481be9feeb5f1b00329c3bae99a84c3096b74ba71c0c90a62c04ff9afe4633a0671b151842a085fffec2006085f6edeee1f8dfbda0b24428c451c5fc0251c96bd71f3562d68f823a80517d62e2323000b1dcef9f64413a4c065d6908f715c2346ffd3f110f0eef234449e90e7f96d0a9c58dbd3d72ed6fb691f615261d6c6bea380ff738a497f7a3ce0a8814209feef807de2cf0e147e7000b0201186c0675673b4c38822a80c5e19f07828bf0e5f71586ec2f0846bb98da69f20019c233e459727f5339c3d142177cf17203a1a6dc21fb2501931e2641e2092c234552444901f06398b26a841eb7aa0070736d5c903007f7b8e15119b976d6d106fbeddf3dc81f75709d6edcbf10969d74ffe80836980221e3579017a92cbca5ba9d204eccdd9dabd9c589b04d6cae5bfcc10f603d9503443d910858097d116f4da80222ff82dff77495c4f3f7d0ef004d806e08c8d46fddf51c6bfde807d42636811c23ac0b55173c7c188d014da6f59167af664b2fbfff44b4d5755ef57fd339f16c1a4bdbadbdddef090a747a4acba64bbe67bd538bf977d03feed8c060c8819048c1c1c6c6defdb7a93b4483df805081b764a037b7fad4275ac5300d881e1a22e204bc27a45da88e30cc4a4d2e175064542321e40380164dc4c0d73082ba0caa823efcafac6fb7e79aa40f593576a324e9485a958354ca5467f60d27f56fbe4410b00600641a06017065af3e0e22037fb0befe44508808069e2f1604049ca612001f5ff0f80923e820072263fc115db7ee3fd1b011c485611344481e19cef7df6fffa80cc118738de18a1b914265f476f7ace671f8808e2084e580b7d861763acce7da66e1bf5cff99bd67,0x3800073000128090800e9400400b94b089394c20008078988308c4805ac678930000320021117a24401d40708306b2265c198606d6d44015800b8b180885de4069c5746f1121c612812b000003af9ca00169141151a5ae00010820880229f00200002c221c2814ed880240289b4a844100024242410e85c08098a0040007c88030aa26a00f0c5219420052f482480cb80800080cfd00304002a4c010001000c677b983c4435094002008e01600cba2084002ae06200049910e88400022014202de0128bf91881c08411c07200054040044c1cd2061a023100404000a90006018413fed308049cfcdcd71c104d4888190280132c00986a5ba0000027e47c0b0100c9800140030002c308076221e295860004a0808d92000940208400006426b0c7821257cc103408100302001081a3800fff000815403a00a4701d01020151c0e40008001002360016de949f0974140784801392201222274a0070880474826bd67400020209800035e1332e641200b00d8e6e000a00000145e00402620013900004801cc849230290ad080004c060040000982d804080f0013d000404280080076458094020586a021f846684017c400b001a2413010103008420007221007a2b882a00300c088c2423c380262810034202804b757c831820000083fd01020f4210a01cd7d9002d40080100203002692d00000d59840924a78821ec0c01e10021048602892144254c8034033290080048291a4e1431904048852e66400c21d88817c04580480a0440814000300c0690f3d84240c60010400180809a000001000d45437a00048900148b1ca040420824004140145100832019ca800953000220491000889c201948009402703526835084f7a090300311108045380401b2610f202020000910080c028f48436b1920080500200007be74e7180003a288000000120000000001b41000426a2b089037ec334096854a0e2b00002601690280f308098002cc00e4001074008204a0640222400010100009024080124400d700e38d02e91820309000b409b1a8a811f2840226005860160100e20130c480330424218,0x420b404023c03027559001800080014010502001715885046c643949a42002004c8708d7c8c8841282e035847861481002a230780801646221600082012021a7862088108cd000952214b5443400000ec88020280e5201ba3c02045420040efc011810116342000013c4160100004b1daa5080389c113a2014634c0b81f8264f0004100cf073a880a0c8ac0a00842200455bc46000b10102d54a0e66e20520208000080b0421010c032208001600416718cc1098c0a2144491228c73c4d29481000002082150611200883086c40e597ba904181c925a0892912043e56d6e00e00400100a7f1d0000008c1e330000466916780a2200311205f8301840301200c002004a22f5c00952c4280040c08683904901960320d8c2001080006c813980a080841800064c20013102104c018084980004e800021c0584281207468ba001813ce038fa0c1100088210240b6898c40712b8c080621998180290763880b00000100016820104187c000cc810a2c7f01a011152dd8beb8de2a0cc298086008464500000114b8c0440402208c532c6c0043de625217ab1d09288290b08201403ac81882f098012314f96073195824803b707001992c67e00019200453c9ae20000077d14c4000504300000917d917aff425fd130080012105df5a0524028874502080524120041cd330224080460d0d849100cf82060a30c918244c01f3100c704e80599426ceb8d8307b88b84422a1aa1280253040042f3c3428d191bd719e2676481caa23b020810b6a277d80b0a1640c260dab10fe86a5485b082105a9683e22283c81e62006b76f506253b834124a8b24312b0290215d500403828826a000262e12000081222714033887ca5034a271001e6fced426a03d3a420b804c9ed003424997326e8580a440932c1440ced338808114000ca8080039dc1516e4e9a5ade77009a2000b6c9200810c3583881804be61400004002dd709e60655790c33802040009310004c021105205710000000000048822631915c218a70203c0c420012a4828b0c020af2c45251e4043b00098c91040002800048883024cc49dbd66],
[0xf2777c861a16a09785516bf000834ec14416dfae85ef7a85f87b30486057d76cd73bbf77e8b8b772efc27470388e70e5cfa470c438299b9976957464afda0019a63c831d90d2395c53dccbbbfc042356eaf4e7ae8e44c5e6b2c5fefcb9d20effd3fe92cfa27a09e6e67abf07b2bf07a70b6d7c8d2081e83460071efd4ff9c040775945da2c738e6ac31640010352f0c87ed9bf830035ff78ac5129891ca1a0428a74e00114a6f3b3fdf3f8a34b6d1b60f77c9306a59ff4affb3764e6dbbc1df9cd809fd00ce683a69c8bc813a2a9199a94fc6b125252a66e8620e0804d2f2ee7aac0569897bf02223213e32114937f95bafe5f17fdfe4a21cfc01d9d39124110f167b622f1806943123a0dbda0e8ebf449bc01ed42076c63cfefb17bc66283e4beccce0b3ab04f1087c801f6c705040f0004f5ff33075bf5b3c5e4a109ea69303b6f7f3f732e5a4b8695d4084865e91dedc7b5ffdf47cc0aa41abf46f0c4014291837edf9fc7fddc80dfe88cef81f1a3e6d249dede35f1f0a10ff6496dd57bb13f79dc7b58488b46e758882f8191d61fbde66d65620a3e6d6879ba8f10052bf6092deb3fffee67b913bdb9f5af382e08e35ac1c034efebc725b014a0996dd85a2b9845d43f37d3b028c17d004def7f81ff97148d4035ebf2067e27803fadfbfc46fecc3da323fbcfae532a0c8e1c04070ae2f1a4179f4ecd8dab7717ceffaafcf39003541a8f79a4904fc50ceace11249071eb030d080070e441add441b648237ae9aa23f8754faae5698ea8f4586c2c031f13760a721c5f3deda5c16d5d8463a9e0c85b4ee00d97a87bfa3ffe9f3d9ffd63ecb0e117fd86c4fbaafa57d955b10dd8c6b755e8430f368c51c2216b8a70a08764fcfd4edb0a740a904061436f20a4e0a95c1b1e7765fa8071c34a63177b89baf84f841019aa5f9b93517dedbe7dd9e3baaf98143135af49d54f78302e28cc34370d4d1d427d7dff8161afd04a7d2c07db274651e1390ee61bb4bcbebd93f1e678297418754a300200a913d04987c106702410397ed473dcf4a0a0f04add20230898b557f2b51f98b8ecb0bfbfe0,0x7d96b8d05def4fc0ba6fffffbf7efeb9e9feebda0c7f2339829bc492db1a867fb378a5bc161740197f109ae9daee3387e7d2449b00029ba85f9475676e4fd3de501a0aec2e543ff02d9f529a480067513216cff6b1a86b0a0fcffb019bfbf1808537ea88dd2858ebb038a83023f5710155bdf92dbec611ab75ff1458ce811634d215e4d00d0030f7b1a7d7b4fc33d9cf7ac201ffff040cfdb151119d5cb39d4d0e477f7959ee7ffe129e574da9c78eb7e7a28a78ff5c02a22a4d53443b29020701feea97e23ce3e68d1fcd1938e483c41c310ac98c027afd6ff3894b7204ef077ac05689c8abede9814429020ae240c7248647bdf549f82137afed4116d0f73f316fb589060bf6ed1f57299d215ca40fb6bc61eed7272c63e827fff37eff5c4b5f4b7763b9b35f6fd915ee7af657fb47effb128025fb9a7f9070922c222a1c4a010fc721c3d251e260079708c007eba0804887721ccc048af8054147768ff7ffe03ce852227bef8321e00585503601a13aef5a22e552701d7f07b74f596f7b9fa7e2843872576baeb6fb7778b3d95a5bc2025856bbe770ef61cefe37deeaf49f881354e27dedbed6a5b8968a3f0901bcccfe07412b21feddf595a8c0d58ff06b4434db1483dff1c3fbf7ff3de685008100606bf2f7cc0b704bdffdc005e89e0ac7f520a0ab4efa0cdee783f98eec504763fc52c6179c615645aba1108c274df997b283931930b81ef7fcbc39ddc57fd316e0284410a70e7d67f81089acef22dc3aa30114c275cfab4949883cf07700343f9f0147905e15a95a4e555da5ab29a55d2936c4cdf207e1584e35c0789e5f76fbdbec3862ad712ec919ff16ddb1fffd5c1edffd97ccf30eb44805819eb8f4de2f84b001128cabf4291fcf47f83006fd59f53288193827b5bf0ad100a9f5d2c87ffa6c7f84383d670565002711317dac4786ba279faf47bce0ca45a88c18014cc004f7fb7fafed228080092180780646f9fa399530ae3c70b28194f7bc3bfd5aff6cfff7dfffcbe71ff77cf87018458b98466204763136b162a07468a0b1afc40527e175d35cfbfb7df8b7104f060206,0xb5e88ccc6f825be06bb0018fff70048016501855facadc85fd483208657b02282c84121400723ff112208964380f38745a810225282a20428062028390b021862084090c5e84000952549c758864400b50830c40200041560000502c04160001ffd80145a27301e0c4f24306000a7dae9a98c59806f04a36152243a83091301b854c5906522107c8c451ad0b516503470149fc1002b1d746681a2662c3041d690226180904329f01cd010fcb544054a05851d6781861e2dc5b40bff9045689784c7e0d404e02711a100030844e0343613f023016c25dc583fd2f2b240201b140848002923554200032aa031224113e03810092200b0116053030009cb03047afc2006a0330fb9f93f0ad0440d98006800109f60064d8b30035800e8813e6120220128408224c607c07ca519830c00390000cefff83804500ce9621e35dc26b701ee000edbe2e0b8984802c2b60baa687373643cde29000415e8a803dc17018000bff8e8dd88419208024c51d7c41d01e0518212111ce0f0b00444880a2bfbde448557a022885d8c05252808200e860024200904298b14110a4700af8ac7bd01311292628481e6f8ec1bf9812607829420a087c16d980010a9a25583c1f844803685304003c294481010269fdc8b180438006b000a0320405342050402a032812888bda722061c72757133000e250884323d7db9860a32d4402c5040b93d82305b20388455c600b8e87800880502b1042a83020021da8fb83cbac000fbc01c25524c1708032001010352080dc2b001014c360c8919dae2e06b8392a56120cd73e0114000b704009be988000eb19419021b0eb00386eb0a968810af5500c6e884a234737c108360850c237d87c403080a790001000404040f58ea690480408080d5d3d0aa364e6084b40830a00160e5900ae6a97704000888e79b34c916e9a1bc242105d726040017d78895004204881000be224a412100da00dc7e94c3710cc1a4ff9ca6a72d1c449bff659b0598540c98a8b96dca275aeb8c8889b500200402450281808e48850082c35753e404257590d0878ac062f00408a0b0f204f260006,0x1430001004040880406a7040874a497006e38a0635272001330240000084449b79a5200a8808086d4020840081408195430bb80001bbd8feb776642e4a00380098021000103940018845ce746023582215c3868000003822c7ae50bdc0001020269388410948022088e81122b50008012538152020220060045151fe00260e52110cd05e0001220546680a0012d008bf804183008408bb510305891da2800088406022089460bc10b0500019050b50a7214400211c10332005c006dfa8300001808090206492bc8c03c81170ac48bb8332020000093358120cc0812d281e272e404400c0e20020002808000082008437fe4517e2484c24cf9005418000001031679400c7306000229209dd7848201048b401ec02879f63c82fb113c40000501a58420318fc2f0190000062c605000f00001800200b1af15c41c04256080201050f3f504110507202159a20209d0d0080d834323c558d4aa000416a310409428a4061500263e48000c0089000d601f923c328de4eb1fab2a10b9f494d4042516724a62912601306a408083da131ba1d8920ec250042216d4400b047301023081800400335e0001042000004cd0000e8e5523844205feac52f90048000699048076751100312910028c106c00456a7c20280808040040fa02adfa580056800094e701640830a3458896412196c0c500c10210018571c40018d2a61000d270cf805910a1000403000107404088ee4012c184008000240e1b82c40108210be80021e201004c0754faac0090e20db521020001f13660790323901540d036d915019283d48401ea20409404c1004e09ea99e4900ec800505404240710202d19755b16e99e0341dca691e341809a86c4b4a502085c4f0150ca103710800086041432020c0b1585b103734be0061011861807a01906a0fc4503120264ccdc01325a43585f5e7dd98540680904005cb5060808843c203094d0d40800000600090c08044200211440100203001000201843abd1271656821540a4052d00a83a8101001a3806c280c8031063846810150e0b2b884082211509170f2b59512b00000000200],
[0x7783c003c6426bc73f71000fbf700586401608500b480046e94d3b2de10a0100648248c3c212849b90829c626476340440a470410102042001020201110800218620800cc2de00842294a20000704007dc822c682e5210815c30000644000eec2c08011122e7e2f093455ac0440032143ac041209a6118020b4009023169115088000809a2f3a900ac89010050a12187007f8770027b01440400080621497f5902021021b8001c0203420f680270449750cdc3e1fc4206c49b72172800100480207e1a004211100122e0004289022200060e001802554827ec0f1c5042d6b180000010461f143012002437e82104066a41008a001730044000001000b82f0e6f000000633abf9f8254ad800099860784010860134400510820d00ee712ff90a284961c800400c06c2000404471608720000ce2808894010020080e04dda08bc1b870400b8003858c90000e2c080292850000038042c8500959703601c88018001a7c96824504105c002cc505f209f406001816200000034920b00010002b392010442200690944d053740040122825a876d61142e00091820c6901788d6ed0e591892b0890061fc95dbd2113028012550a1004ac0f300009000d0b008c020017400804e8400d02bd0502aa8051a958085d519008a811c448c92802002885d70090043252a009031771085c041293012a3d19a6ac20232df000908027a000c2057c061543308b87ad80080344141b1bc3410e731cb2e20840592109106b00203160009a27390a180026e27184040886d4010000009864cc641ca880060046c0de0282801e10456a5eaf8225fb020184000288121aa6e224b8a30c4d380a448848002611c320040a6180800000c13400b00000120ce8424ef40802a0f00080ac0dcd394e8440094000400a18c850002505a64716b00048288420b00c906c5803c0180a45430040b9025390180002d400f0c83034a012000f5d709e084a4700453b49fc08008180028090000004200140480a19827ca41493a52a903c528fe18600114005f054468087206400400005050097d060260a800040048805cc8b9bbde1,0xf5fabc8c6e6f5fe8fbb16b7ffff465ce26901bdffcefdaa4fcfe395be56b826c37c5f29c1efe37f93b60bb6978ee79fdebc04985302b84a27bc004e5f6f02018301e039c32cc39a97e54e9ebf41463537296cfe6a01a41662ec5777dbdd60191dadf525d227241e2f57ea317002a3db6ffa55dad9ad0783f014716fb4e8111319749d1578821266ef0bd01017de51347e6dbbcf30235dbf5885933efbea7bd698a26143388aafff3dfb75fcae5445df7fff082e0fa6df2ee7b457ffbd9febd7d4dfe4f404c7683e69801f89d3eab8b9eb43030df4e56ff27eef36ae44f6daf23ba0012dbbdb62020328637102e717e6b927ad30a1d000001cd0fed9d303047efd223fdcbfbcfffd3dd6d0d9da1d6a69fff9df6c666dd0c63fd879ff4fbff1613234ad60b3c905e7eefcfdfb237c5c3df000fe7ff81705fc482e6a38d89e869f09bff3fbdfdef9bff8696b40b40268b87b7e6c3dfde8d9dc15e8a8157f8f7d14081bfcfdfdaa4bfa0a164cd8d7c91d4e726d81bff5e3df5b981cff4c9ffffffbbadf3583b79e1c7c6f679ffd71390da174b223c67a354b0bfe07e7dbd8c6bf78581bb724925e67fd907bf8896b278281f4ba6451adbffefce65a5fddcde6ef8036b004e04bf3f0581b9c3ad005ce3278082c65b40a0360b5dd377a4002fc3be11c27eec32222fcb3f5a50a3f98eb88d07111adb8231bf6d5186eec51bbef86205bea611d775008d8db04cb6c856cf7efbb45238061f2e187ac56400842a1420132a436184f12741b1f6eb77ecf0350274c17bdbe29a724d97fb6f760dff37ae872a2a480feff26f568d4a35ebf9df7d9dbbea1eb86bf5e93ec15fcf5249d1ddfa0db651f515fc4362c62fd014a8a70ae1b00176f047cccbf6feaafff7a4d9cd0d6d79ebfb3fdf1c5bd18b7b090e6b2b7aafcad5784448b88c5ffb81576dbefffe81e33aaa7fa08940e8495547743400948824b7af5f1d4d228dc7886de7f04f1e6ffbcb3f42fff8899ef7df34edafd4dbbebafa5ff91ce7af0ed33c5a8e10c48fd046700456f974832834542620054fdd95ea69bc9743d1df7af9ad300b220000,0xcff3fbb64c2d6f47ae2efeffbffdf07cbda933de8d37073812b2c4f21b89a9ff7bc3e84bddafc947b9cfbe8d8399c3c3b17fb6fbe6ffe0d4faa98d7de655de59dffbf7f2636fff2adc634deff79bfffdbb1ffbffffe96afc33cf7771bffbfff5d3c77e6c5d10150b6eb8b13f0960b2ea55e71fd743cf67df819cfaf1cf6e3fbe97e3e37b795edc7710753bfffd293d772780729fff84cab75fb7fd9b1cb39d8dfd8f17d487db6afddcff57fcf3a6fdc8a73e2d60be4fbf7be4fff382fdad5bfe13ff776fff6f8efcd995cf3bfaffcebfd13da4e32da8f6117ad3688bff2fcfbbff3fbbe3c2e2edefff4a0824ca79b802967b69ca0030a19ecd5ff7e34ec0f72fdcbbb5fdcd0ff6ad69457bdf6751351bfed668c59fa5cef7ed4fdff0f884fcabc7efeb77f9df3effdefdefb73f5f7f4ffffb0f7e416cfacacce5f4db227d747ee71fff56f1ddbbe66b7e91d0bfbe0fe0a5de3a5fbcb5eeb45c1df7ef3f8ff7fdf4bfd87fbf38a7dfff681ffb9ef62eb93feda9fe7eb5f8ffdf0b9d6f5dfe42dbedb359aff65bf3afbd897f176d169e577fffbfbfe544302d7b8f76b5eefff7ed667259c1a5e1c8103240ff0ff227eaa87da77e890deffffe6fe7bcc3e47cffb1d77ffac3bffe2b73fbff04422f5afff6dfbf4b6ab7eddbc022d7ae3fc7d44900eb74cda25eb6044878f4abfbed287394e9122373f97cf183fc2a49c40fe0b40342eb69bd89db0078787c357f13f5e4761ec04fe25c35edfc05735bb2395c95bacf96af7bccade1e5c81d0627ffbf15333e9b376af7d323d367d7fc2dedf13c657cbdffb18fba9400604e30d4fabe7fdd09bd0dcdd3ffceeb5977ef6feb93fffcfe97797e9feff7d38fdc7e293fc77fc8ef79ddffafbfabf779595f0fba7575dfeb53f3dc9b1fd4919576f5fdebf184fb77c0c4b83f87565cde6ee14e83f4e5b5fdf73ab81fbb7e80cb6767f7f537d03733dbdbfbffffffffff19fe9090efbca7f5ffe7f648bff80edfefaf7fbeefd6ffbebafb57d98ed3b2edefdb5cedde30ffffbdba2fdf3955ac84637b317f0ebfff4d26fffdd763dddff0f6e5ff8bfdfdf8,0x3800005981820088000f9580000a94b28b784800008078db8308c4845a5202130000121402117228420001629e06b62e4e18cd0611000006000a831a09a5f3c66944386c9c20c615810b12100b2784000400041011a13b03c138000a422df00805102c209cacf6f9800344e8474245410018c00a440e01a01eba0008008100c0080c3480078012994800d6b480440a088834080cfd4a144020080070405c627406210b6a3f6191020008000704d3823048028a19008040800a0800402201a6027e00289780087503637c0540014031400c010800b00000a40524151a10906000408005340009ddd9816021df85840081600012e01d01b5e33020003e06dfb810000800000270003c1080a4001c08000400080018d16020081010400007424a18780125e88103c0800110200800323830eff000810883800a221a193020029c0e400080210622241075812b24c00170221200012000002324a3e70000467826bd6740012020980823000000044028034018264400a14a00045e344016200139041040000000b6283802d6800040c841e00000005018b1410001d00a4043800012100104a0480da687a9b8160800d91102800802617010101090084205138000262810802840c0e4ce46347b3de2810009002020a25fc80000180058748002b213118b00c02948c234068b5404124324e356c45cc08080006640910420901e01009400e4005c300a56cf8008b14d000008c3bc2078e38906059a98000dc4c302cc00e100140280a0040940801b00408084bf840005000c8420180801700008012055003680604501a11a80000000008260b053002208083100aa0830141420220411000e89a2009000006005015238b40e0f00080100000400041780401a2000f210040400002000c028808600b19e5a84582f00400040ac62010108010002180262080000400b413e209a08208a8a01c28000685420a2b000000001062018000098002880b2400641200010c2100020000001058002f12c080124400070294210084007d0200682000a10244a0020400002158003489c0c200b090a0044060207],
[0x8a614c9c0800200f840f9580400b9130cf3e5004810220181304cd811a01023b40022857c221c14ac28004009a0882420638fd4238280414000b8318881dd241cf60b1604030c608d1cb282183238404880020181ff36bc691087020023bfe65d3d02c741c1855094734512e034803f22040048a408f41b4009a0aaa01f800801540658aaf529c51001852b5818028488800300cfd00c2000c18287020100004040503600f630303cc09408446839230001e18800003a409c02a60c02205abfa120025d78c0a15025194050282450100100520026002a7340024200a104340c0c00047a88200cdc9b3623424809138a9a0000ac01430a7a3004010e206d0f150c00822200270003d008020001c0a010000000009912040000508400f0400c8b8d885a960a703009127d821d440123c00eff0057e0307c00e8087f491a04074be62008026300c6a1161012920c82100203706306f8040332ca41db604060826bd76c3192db918095f800800888e2023401ce60100300400547e840006009400800811580a01baa428008000024080404a34c401104000810029810bc04285002010a009809001e0003000bf0920292a01a00042c1249011130020112512044820001880c03ce08072423401003b085800dd3700aa57e8018884080a34820449010100c8e00928c050029038008000248150027160908000824802000432c6a000ce0470046c9b0c51480083354d00010c028253624c0104040851091003c240a840a1aa360982b8040ac2710b20480640be840014000240422481a120000004605682b69140006101650000141a009241b0731220401a8d900822a06c12082204106008088220902102445541534834188f000a0da8020100001130b01aa0a0f20000000011064081280084c0f3902481580882404040a4685903080100c0180b78001821401bf001280b40a4a0020082c004485020b2b27d7d598000401809209405e2a34011c0880ee619721c84208180831120048010000124400a71c8c09449401220004852060a4074220060025990c4888944130e201d01006c80bdbf60,0xbff9fbf67f92ffff6ffe948fbffed5fbbd697ffffd12a53cfe6ffdc97faffdff6c570843e9fbc5c7ddefedf4a30ffadfc57ebdfbe6ffe74f2cfcfdfb9835ffcfcf61ff7f4fb7c70bd36bfde5f78bffbffbfefc597ff7eefc33cf56f4a63ffe77dfce3c777f7a1defeff41b3fbb64fafebbf3ffd267dfefd6b5b8eaf7cf6ffe9fe7f777eef57fdcd1035dffffd3ad3f7f9d89f71cffb5ebd75fb6ef99feb61deff7dffbcc03c73a0dfdf9bffc5befbfc8fe7eabfe196fbfaeffffbfbbfed77bfa93ff3dfffdceeeb4d997ffb7fef94e7bfdcdf736a3fcd583ff03ebafbf6befbeef7fefa077b6efefffdbdf36f09bbfbebefbe9f6e1bff9befeb017a36fe0f7ffce986837f58b9faf923f7bffe7eb7ff049fbff2dffffcef7ffc06f9497c6f9bedaefaf74f54f6efcb6fa71fd39db3f9ffffcfffef18fe7ca999435d3abdd7dfe7fefbfdfbd1e6bfaeb7dc3d3bfff0fffedff4fedfbb3fb3ffe9dfffff63837fd74bfdffdff7ef5ffde7fff7ffff7fb5fff3f89ff7fffcdefffc809ae86ffbdf46d79dde7bfffe4e97bd208976d5e9c57ffed37ffdcfbce7dfbe1b3baeeffdb696fedaf9fa7f7cfbeb3ffff7fa867efab9f51ded3edce5bff97e75d9f2efcdfb3d7fdf4c33deabef3433f2e7ffbffff76ffbf34aff7fbf20fbaf7feffff7f49efed61cdbdfdf337af70f42813ef5cfad2c936abe1cf5fbfcbf2c47bcfefc7b7ff7adffa7dbaff57ffcfb74fb73bef806a3ac3f7e35cb1ff8f23bffffbbffb9fffcfbceefb7fe6f9f6febf77f7ffda7f5f7fe4feadffaf7e7fbdfda7b57fd58766f6cbffbb22eafc37bdb5dafbbf7b33fb4dbdffcddbbaaef99dcaf5fdba72ee4ffea7b9dbce77b5bddff7ffbf3f3b7fefff7fdffffd7370fffbffb0f83feffbffff9fbbf7a6e6fbbffe77eef7e7fdedbbf7c2d539ff875ffcdafef358ffffa7f4fe75babcb80ff7c84fe7f277f12bff6b7ffb68f0b2f2bffd7f3ffedcdf8ffdfbfffdefae7c91e5eefffe6b7b5bc76feddbcedfddf2ffdaf0f9acdbd773ceb977ffb9ba2fedf95f7e9f6ffbfdff3ab7fbfdccfffd767bcef4810ee7effffffffe,0xc00082079903050c0010000002b064286a421701081000585093384245200802c45bc344400000230439958708918220a801810005c27014a8298412a202019423081e038c0f5ac8022000333800000600000001f850a0c0289810004010a0031c4b24100040411044c0890910951e400002ad81890294042000e8080c7e5200090058200200432aa00002e96c280000201600000200811001204a204002200108412d228014c2204a000a00800270880008642b0000000000855004200049200c008239115424408308c0404910420c059cd3c00085800f4026520400000100001616809020000b5dc159a6001790c04044900c60583000fe062011200c0234449c80c3400008dc000201c36486fb6019602205800001220000729190545010010000420118379079e40c080c0d000030000147804312120031c82000085c09000a00cd0a004010248234040401a48294000014a32bc028048100833c0020640202000010a202193200001060600c00152018008040020c403809200840a928a004003000400002177e8f287400800104000011c8f9280064d4010000c08909690541210306004020060154804b704b4801ac21004014010e1595003204804a41b1080002400900091001000000020404f550002302fd1880134900296e40000204d8024c0b0822491e400a0fd8930085806808002180344920860004c00892470822304ec41283372c0e0106f9124039025424610020804b44042082800100b4180019a3e1d1282794b00276a484060c88000004180c20252a892a22a8082430044e11063404535cf000540c000b6421220084011110484008080000002402800004010202060238016c484401110828a000280300883a06fb7c79a80020000502324c1080a0509060a1408a80008182bc600fa000101051a27000258002404000167a08ec0240880880c062e964400880200401002802000044830010002001018052e19900011d40141100000041100220d020005065124238c00cc180000000002c00863518884840085a000b0c900402000250a6c60101030000000,0xfdf6b897ce064bc82b3efe7fbf78deb49d289bde8ea75edefa5af68c7b4b817fbf28d72002337fe939129866a68f36e7d9110fa7292ab8c0d2a00565b7d7d278609c036c92cc3f4c5243ceafc054675b7697cff6b1a07a55c3fdda2edbfbf089feeeabcd3ef7f3fbe4fba3e645f334ae1ba55d9502e64b964b9c53f07e11315a8f49695351a1177b4c573bbfd173d9c7a3adfe9fffffdb7e481325991df9df5d0e271360f9d3feb1dddb1fce51d69c90f773df619c5de2be7b4db7ac3d3d2b7a6dfebf47cc2e82bdbf75cd516be162a117332012025dc54bfe0b3c1a5295ff43ee0012d415f6fdf9b34a03c825153e02c106d5810b40a2440550059daeefff2ff16fb6433a8fffaf302daddde1c02680019c60d4d7259f6bedb7dff852c65a5a665be7ebbbffef7c86d861b2b6773b27effcefff8f80db7beecc38c37de8ff7b9f7fc74df12f9fdef4849104a0be1fa5a55603ddfe9445415d6f816fffcc3fffe9bfefdffa9db58380e4c51d7c69d4ff3f3c2d2274947b0f5f33de5f69ff7bf17f757a227873f3fef7dc802a813933f34202d856a000302d65f830bdfffbf0850129628825e7cf9869bd8e1a67b138484a027e2d19a1fbde2fbd1aa08c0dd86f6843c5387ffe03cf6ff72cc06eb180ca80269032bffc0e6026762d002f812811db7edab02a0b070fd9d8660cfe1b012e451387dc411f6d6245b805238ff82a0537830d55105021bcd04c047995ef004adbdc285abfe9edf4953000867844c0991e403014f035c7a86c2908a4ff1090b43d9b01529df6ae07387d2c072505d41f5c3436cb1ce50c1e8a4a30eb789f1f5509b80c0a46fde86aeb1fcf5649dffffc3f5f79fdbfeedb12a6dc5c69123434e8af801001404ccef52c1b904878200cdd4d596e8c481f04c1d082d908abf301ccf7d7fc3e44303ccd7cb244b06fb827e4019a7f70184b4903d8d35d2ca2d480700be273fd7fbfeda00d07e84ab748cc1ffdfbfbe6c3d1e2199fe60976a8bfd4dbbabafb5df09ce7bae9aedb70ee390227d86c3fdcd43fd48844b5513060c65fdd0f36f8bfdfe3f8d1829abd200b220001],
[0x4016336991d4841810406b7000054b0b3251a7aa047d0762001709058084fec49bf885b4210008942f1d51965de1848993cb8bb8cfd4ffffdfbdfc7e37622dbe09d97e03cd61f9d7a034748e438bbbf8277dd3a7c017951b4ef78a82ddc4008a083686ba4184ae16398da8d8fcb5c1592137ba7ffd089660fe67f45ece96eece6ab71270d08c60a2abceac4a029ed630f3f641e300ce28bbd3e7c58f7cefe2b279d8e88f62b565bc3292b010191c682fafa0349fe11c09732485804c1d286401b381822833b4efbfee6bca7171b665e149f0cf28a1ac19d813209551e0d40e5f2f7ff92648eb12344c1ddcdef10ec17d4c87e775e0cf5bdf37b00f63513f08403df79614040060406612dbff6667f86000f609f60a478effda3fb17c41392154026852975efcaf81b120002b8e2d803710001800fe183a717d594b56823d8085450f076045117472196cd6dc77dcdd5ac859bc103d3e373703e049ea31b40142840061724263eca05ed33272015e0afde301fe02c5da780201b7bf7949404255772885f4d7e41717ac2e0078ffd75bb1800bca8c3efbfeef5208b9073110288ceec4c41627f030778c4040e04fced5bf7453b9204231eae4bfda43a7b29b97cc94e7713f43171d0c2cc9977f941480fe2048241508043afaffd7f5ffd5fa04ef7e75210fd6f2fcf88a6c461f7dcf72fdb42c5c11effcd2383d38bbf06d215dfa89ddff3aa264fc431fff4e8ae0e49a8d594f9cbde252e3f9768af6ebd62dff44bf1d0448c7f777ee429f793bdb92fbeb001b255b65d9f22900540cb1258311818a7f01646caff760577fff0464be0d36ff46ff773805535776b11a83e1bb55b1ee79e0347dcb67fe3d382aea8c40414660feab02103dbe09214c20b86386960212ee34088838a734967c5f36086dea4c099d684fffff53118545722993233c25279ea216d814868ba47caf980b9bff8b37cb1f09cd4d508002a076bfd857b3c420021544bd0027f66108300da27a9f3671646c81526b4957d21aa7a70037ff73a6bfeddfb977adfbfd8b8fd9ffdbb8a6faf31752b9e8f6918896f2037440401f,0x810305013c40000111efff00089d1759968038a0625061c6a76ffc9ba0086571f11c09408894c002f402004fae1428b931106a20801a7f8f7b575662745d3fe40980a70cc983f842203f58e7450275a6295c39691b22b32afcd0654bfe9f018251e3b193e43180b31cca2212164411c2b35b83dbc263ba034fe515b7e90214a42152851d12131b325ccbebe80801800379bc4effdb509324003059d7db0a0048c416b4a85f461b013b8180419868967b7e35c98450c1037310d8462fdb9160201802007827ce3be8917cd1160e849fb8b330218825b09829328c1ca1d685e676e4000481df6cde9814c16020002066d13fa41b6e209fa05fff00501a6d2b040102b9642f984692e263a29dde0c6229049b401e693279f63c88ff11cc0194808465973639fdf2e00a110206a0617b80feff4f80022909bce7c515246fd88178b9d7fff784100904ee2149100e09c0d2580d034907e1d9c4a0005016abf0c2ffde80046d0225efc830044c81020e1d4bb3b343ade6ff3fba6ff8f9c4f4d4042757524a6211956376ee4aa084513f8f2558920ac3518a3e0ef45a0bb0f629023008988668b25f3b15fe605161cc809015d63423a0d024ffad5bf8005a018ea90200353c40003d231426af585fdb676a7c202e0b02217dc0e88e7767cc02d29040a4f7136900a63f54b0bc0020c6cdc014d602dd058479f4c13cc28e1032d2143fca8959a5228709d9357c48e7943ee0aa51ac2184402c3e7b52698008bd675e2cf0e811010f367d9a2eeab77b8db1012603e9b13730fbc7a1d01740c136d17d1bb7e367e8e5ea06f7e9548152fe09f2bfefb53fea0054d41524875320641ff77b53ef1e83c9fcad93e14580ce9b2573e6e2f0546f1554cc003701d20b838e1cbd034c4e9584a3137a4d208e109a9f563fad9885049c40815c02799c5d17f2dbe7dc3f1e7dc985fc809b0ca1563d06c81184be643596dafe08000066040d7d8c15cb00221c5310024e021001242902a9d1271746d8972e94857d33ee782ee18c523882c2a0ca071041b04052518e057188498e69011d168d8958812a20044040006,0x5848403d6044f40ab316affbf750a096016805008ed5ae76950300c21580500b7f8b72002023639341288022480042808c4400509021b985e17720526ca0010201c0000129638500294801a0824404354820bc6a00010014030a80e59c0000001288289a2c6ea10004be6d0649f34051a8c2105224008026b05140000101010d81800100aa1022ac90301005073c187727d8e93027b15ada0410002004aff19086270236c04c8b201404f6b08304490114011611dd0424511505724013804016c7e900040201001266a00401902328000380a105250726fe8079c100290814500c00016951d3012002022c90506460640841615fc484e400380081c380d0e2f3167960332bbffc242bf840099808684012461f00402200820ffbe8b50a412422402408b0ab0816c00004042f7640320000cf2012e0019311249c8200982814018604008c22015a994801e2c0002f2850000b69246c4440a5962000180441002837ca68004e7500000a4c5813019d0a200d84420800031192033f651692a42210200841828014bd6d50c803880010fa8c2005802824221400030827f9d6af0531908622a580a0909080510920d9010006a4a05201901a009201d0a200d01005d6810053c4219530d2dc252000424008900001010a815c9b00c2981802869b218969a005202093943fc0b5619101700240ff0860436236d240d3b243300390afd25120641080033a810400008940b1146c13c0818b1280838fd6000042824401130c00005b0510e0a25608884040080b0021b01529830982c00200044004c80270928004a0c07089682c800ef408588064089e01aa2a5502e633167024dc999f9015ed766318c404eb08800c0484080b000843000504cc5f40c00000040000a0dcdf10e8c191027744282010018021344a6753c378030218704f008307c1903c14188800780140037c3101d080a800028c83007ad5f0d4d0000c609632740465f41fa100082c00231900000809439d95a6b6da27ca404a6ea388218f802310380104645d04406a01060b4204080d04d04073361268b84304116101d800b040081,0xca63401c0050a01f944f9400008891769f281424810004191225cde19a155013480368c3eaa9c94a80c07514c271424210357f6230296463a12001008035f241c6a08171404a068970432f35bc10040c886120381ff6aef43d0824f0262dfef752c038569c10510d57841d27914002ba204804b09807f39400d84aa70168e10a3540310bf952bc1122d83abf83842a008502716cfd80e6026c0a2c74201500268411836099510403ee2be0a556aa9157089e0c86e083b418c03ae082e485bbfa8000274f8ddb001811940502c249583b81cd610a100aae24100060ca5d6f40a0c48050488a40cfcbb35ff431101139789a78088214b6a004c810108007c0b040c0080060cb44003c2400206040264974480000039160e200174040648119c9bcc085b960854f201026d821840012bc18eff00d7e1014c08e4d86b7e7a06274baa610b856360cca1462106100a8f8243a7f97000fa11b9950069dbe280fb826bd7083110fbd18007f801b28988fe02458dde433dc3aad88f6de880806049000404819584b413abc2800a00847120684443df6a53160189e820989018062950bf680a489b5ca09d06036002f6dc2612e170118fa8946fe11120a2055008162083003cb80c03ce464724234c0403b5aff43fff7042f17e9f14af1000a001286d7e50984ec8d880804b024932800608005005aca29705000029fc003d20473c0e0004c05190666dfc611400bc3f527300aa90aa3d3470c03e5c40051ad521350a8aa4408aa37090a80008bc2f7000b087e48bc80122007c062522591a8c0485a14c0f7d6fe95220062c025b3ef10860026c906301280895a8cd10cc608ec0602220432a12e0aca22923102745c2bb307be088f0346fdad021b0b501130b819e3e5d0a000c150130f50800008b2cbe3983cb35020828000caa44a5a0ad34002c6801a98730098400bf8340f038067f034ae9087d6505020f2a2dd7d39e104588889209405e2e34411c1880d660bc6248400810092010000801115c33ce70bedc88ca449681a28904848cf1549819240071019b8c4988964270a04908300ecb0b9bde0],
[0x778fcc826c7ffff7fee16a7fff742f8c6086ac717bb7dba1859d0b13c57e5128f3eeffebf456ba23b0a2dff940ee39347863725d08021ca3db42028566ea2031b6be808d725c38e12c80201a0874404598632feeae5ec4881c02f9891dd60fe6a021c39ac12100e4933ef810909b3e10f4cc41259af1900b41441906b179d735b008d81daa52ab6e76ab01007ef7e3c722120bf3020034ed35111a06a307bd6b0a369410841adefe2246e74ba2484487498dd7e6da7246d08a625b15016a0484cc7eda0060b010480480308e9c02828436f651cd4c037b6d6cdf0a656246b1c1108012dbea40220000b5fd301e60017a0d041c091ff60600014ff01c890047ef3367ffe90c3ff681fdc5042019364d6bb60df6c36458710032279eef7bdf97e7a1965c0b2eb0516e7807de56f6c4c7d0000b0281137c1c35c760872cd6220ac1a0900083cef291a5048258230842229a4829435205ce54c85a927e1549f7d8029b7cb80201a1037c21bb2585d31624a0c0c932210008365920c3d7c1fb2fff8b82ce224863095f869779f7f8b2212a0a76c6d942e15cbf92ac5f45759c6efcbf9097d974da0c1ee155baa163775006f74cbea49edf21a4096815e978c507604b6cae1bd0821c47b1b9c2e880558958817d51cf4da0062d6fd589830010c66df4829e326fa22402a4dd279bf982a0d90e03d92abe302063dc07ef960ce038cc015b261183338fe62db07bf3ccb0016fd3a433fb05136e187a8d65bd542b0c6830504adba289130e1913c2f944242f6e7c417bc9d2905245c0de8adace92aa7add8bff8054bd5262c82dffefd05fc4dc04068812084ee764bac59dcfbacf8d99fa417e57e5519c6a63e0ab8056cda4c0911082920caa8ebbfc8fa2eff7c59aa40d495152af7dd94c5b058b13ca5c0abc4126722d364018080624641e86005241881d865d6127e0bff5d400c50804542e74c404b3af5f0d4f7ff0780904686005274bfe185907ee19919291c4b5ed39d05aae39b2768d16b7af2ed33c7b8dd08c881104002056c018e751f8d0a400c5ef44b5ea6164a304314b76f81d5cbb9bbd60,0xba61473f8052a497940e9500400d94b8af393c2483d859fb9308c684dad77b9340c23ad7e131fb76829f44f2df66366e5af3365efffc403189030b008095de61e6a5c56f1101068a70770a3188ec1ca48d6934195fe4bfcfdd3a20aa4229fe6772d02946ddb5b3fdde0351f6dd4a87a2004a46e89927d5f48adaabacb1ffce043dea2b2a2bdeff19ee9012f583482cb000763a6cfd4af6c13face876015a62d677b983c77570950dee49e09746daf02f409fff076003edd9ceaa60c02005cffaec013d6fbf9a190b33f407629353250046c7e52a41a1be00042c345bb09370d8c1bfe816ca40dfddff77c9e8551db951cd013a800bb6a6590040129cdfddb800cc9802340470003c7480f6221a255960004a0813d920719c07184008027bebace0b5bdfcc303c01017f82185083abc20fff005ff5e1ce00a478ffea57657fe3b22008027323e4e217ce86ffcdf60b0787f0f390f812a4050057ffe8047482ebd7bc3100db9b8085fde1b32eecf3e2800dce5b700300402545e34413620913900085d7bce861ab8390bf480523ea669e034cd83d844480f821fd108c04385083af66589b4ca0df6e17df86f6940bffef43409e2a516901132086a122231120fa6bcaeb0eb7ce14afe463ceb826b89583dfd7f843f1fe835824d818a0b525465f4318afbcf7cb0c2d407bf7c131383563bf6cb75fd38e092fe78939ee4d2d8f402d048042ed69fca34c033413761009a85c3bde7dfad5b040cd853ff7401487da8e15dbe7a0c00804009148008048aed8fbd802418600184623c89a8c2008a54d8d5ddb7b5504f93c82ab5cf1406208241b6760177341aaf81beaa00fda60c2204d1400e89e221bcc10bc47643df60f508cf7a810fa833350805539040192630d002221404d106c0d004fc80f6f3929485582f80403befce5bf9473ea980c018031c0c4542405b77b73c3faa34a3c17ee134096454a0f2a25d7ff99792281f38a19c05eee2cf51c30f4c6e39cb06c402a5008301000092340d2334640d61ef7ec46f9197f3090ec965b15a8ec31f49e03b62148fcb6c870a001a0d486fb0fbfd79,0x800041810400400104e9400008e9179ab286000021021380225cfe19a000413005100800889408044402080c27042020452041a100107282d1471001805d2604000007000100680210b2140344004000000001011b22a28ad0a04502629f0102c0039105d09180911040831234c001020002020b826318020d80103b000060440102c8085003111258852b4808008881c02016cfd0000811108007421120004844163400144040c022800040c83834700834880450010000008000ae281920200002097a0590000011605001048081a82030208400518000008c0cb3d685024404004004800cdc981441c00208200ec37f88096e208e820ca80000086e0b05000080000c540003c06122000000e00104820012a91a2110000006004841948085c11316085030000301020400012b808eff01000a09b808a10021204f600168b0000f810001100216211230080010020128804200009980ba005400006082ebd68000000607a40030000080000b60104182712dc2a2182a4fe880106040000000004a6010312242800a008553228a84489302431004280c2058081024280030888800083001190406600060c880100f585500245224e101100000500006200200724900000c09042423482803246270002e080a257c80408c981888000680408050036808900300001a40011008454084029004c06000013c000e000300744f80814120264109411403002310b100aa10282104402c3040c2010100002fa208a00201010014a98028a82770000420240bc841224020450380100010248924098760b7e841202624905040500800022ca4210f28005080010084000049004220550a088088200b82c10400581be1b7e080f05c6f115002002511120b018e1c3f020889150420033b42e08a801a190a2b25000028180088560224c85c0100580128465c5ccc04fc68010820063d06000084000405020a2a000004000084088014090002080010000a00000024300002900414401000082004513346482700885000800020000400233020000428031a00090c48141401008240101000000000200,0x827d7ba63a04302745916a7000024a034417d38ff5a7fa847c52302824e1adecd73e9f63c160b7e6edbf0400219888f18d2cf0c4eefc9b8c56dcfcfcbfda0c19af7df70291a3f94ed3e8c8abc38fbbf6eb9cf38fce4140c412c5da2c99d20e6ddeee86ed225a0d026e7ab30e2ab78ee68b673ec761994c54e005bef04f7e08c147fb47fe247fce6a41164041015af4787a89be830035db388ef5eb899ea0808079ec60844287e2b3ddd118b24b253a08b77c3100013fed2ef5b72cbd1b7e49f95f8195f01c278ea4dc83fab7a6b50480703cb63623f6857e8200a22480030edfab7fefb837b600267e822224e49bfe84a087ff55fc784bba07c01fff68224190fff7fe3630806943823a5f9fa6c9b38001f79fed2a1f4cf7cde7b11b4400a2e0baecca1f7ab00f9186ea11b7ce8d04871004f57fe7877f75b2c4249109dd61347bef078e792c7a4a8ded90d31f250945a566ccfdde646627a41ab7d6b044014295837efddfc7f5dcdeccd26aae01fba726128903541475400143f6e9ebd4c6b13f31ddb69cc88347ed0880aacd19161bb4dd4b8c4602207dfa31b08f100520606f686b0ab5f241181047e9912d36ea08d24341d2b491ebe625f210bf2a1ddfd8b80865d73f32bb3028c904020d2c58b4dd1f10984037ca35067e27bfef3d6918667ac93057b3391ba8502a0e8d1caa949822a1218f5fdc80376c2ddf0effbafe63d8627c808b33e01844850e88de8100b0504fa24d981032a4074bb441a65521db74eeebfcfd77fe747d08e3f4d80523407fedde6837184fa4e5a7213745864308a0817b0ca89c17e0c8103b7bff19174924ed45d017ce865013826b73d955b38d58c03615f9458f7f8ff3d401180171f0fc290ef87fc000a6e81000660c3a2286ca282facd6ef6ffaf54df44e6305498190f98fff7553b9dc922038fde9266c3980ba25b80430418be5779c210350abb83d0b0dcd1d527d7f1f96f9a7477afd2607d72f4a51e03f4efe6938cbfebfb7f1e678297408744a300200a413d63157e797f02709b97714cad65a25bff84aff402a0e989553f6b10714f8ef80f9fff8],
[0x791f44057806b4f2f30008fbf704001104023da0f58050568423228211884446c920843c00284139d908d842011808181aab9f90002e34e04bcf47b0020218f8f60ba000ea4c1118214d6d44b43e31ffa96e8482e41009812c7020480040e64250e0521e3430c0222c01608202c724d1bf9b91266690a0235204950ff68369ec2151848707389808545ad0a5025338791d9c41002b50d1675020d8b5da43d290042780b52842c0c11901f491b044c80be6d40781dce0666b16797201c10248013fe00086305e6b4c88bc813e8a652610b060a10f2594093fb0b890122029f862ec0412257bf202000080a378002060605824974e239598636b01563b000062f00000023348b9f82423f09dde5c0278001b0612506c7ff63f8802f9011a490b286de0a00104c2eed9000402c30410717000cfa00248c0340181005725f8a03447d6f474a871061db81048408289eef87805806807a9023765a90776bb03019401c3cd7f00346f4fc006cc511b247f25b23194822c5da4b4b01000908006a00746524a6203a6d48c070020000617e3011f6d41106d8b3406d4c21b23aac7ed03b09082f2aedfa091fd0053113084003ea0e481c844d004acc978548810d889001447d54c0010b7431010354fd813cd8435d11b018a010160032f676f4ad2f410bcce112120043352b556708006c5c70c023f5aa2ce73f2d84000121070d0187fd6093ea5108eb13ca0fb40d8410ff104a1860432050a0eb8163a9199bbd2982756e809a227aec71a6652980b7db1a1410020000019dac3a4d04f48477258dc17e0181801a30a00cbef08410fb221b01324989ec182ea214e9010075288e76cc496e07b7500c46295d943008a80510c0e62004980cf84260f5290c000822002a0f5db53a8040206324d60246c0406ddd09a7e054b984a2118720b444b07f7b27e47e14e756984436bc50c01080084a814a0be20ca012401fdd70de69449700c47a61fc010430802460b100008110034d485b4cceddf26fdaf0d8889bd003c001339128282ce431043c24652118e012b5800d017074126cc6d08002a74ccf9dbd66,0x420744039200200f8550000000020a075006e00003907dc66841320c20400500cc3a7f63c200b6aac4921486240104200c26397c09007b4804347000198a0021a6248000d0ca0054038886040054000ecc8020280e401099d032a80e44000eec2c28818163cfea1002c31ec0669f060d0a40201020210a006a004900b178274e58180c897cf38b084d42680a0052e008992dcf0000fb110a55020c000149421000606022f804800c014248221a310210104d5101819244049132c42c061020806c0092982300001126ea0042c1047021030e0a10525d225a90089411609610c404401454d71d101200080ae92586068465849c15ea784a6402d0105ca82f0810214402623e840902023a8440c0880380012001390002d30800f0206b040082f0b8940888026ca10110000004c12004200004f801ae8f01313a088c425fa08301bc70004a0031841d9481000428995405001804a262504113a172762888c008021900378245c7505c008cc090a24ff55e01d3440080800b5200304b10200000605204a6084a28005041048028a02f25a8b4c64100600210400c39800a311400ec09082b0a90020108580521110f9012e0865018ec34300000021802208801005c2c6d15f84004b23c040010c0013cd84a5d1190984811d56024a8038028ad61191c0e121081093513a12c4c04701751283c21a42856030ca001122427011f8efc65110f4000cb33a0003801448c2a0108c91c4318a3c8e1c0b041191651aac02154609a273850160a242008800f4a9480000400140de4ba4c04b0810200c4c05a0081805a1005081fe286203b020104024000e002844214c122040828924e00016349a00228022a1d309009e8051c40300084800cf8426f010500000840002e2084885c04510963646e8018c84002870580153a0780f221a1209444b07e4902401c1ec55580443e83139018880ad480f80bf21004004002dd705e604a3700c079000410008340023101000005241029004154002824023558f00883a89fe103a001680df8900682bc46d50110c0f6f0000a11104208b02020978218cc8099bfe1,0x8261488e082d200f04016af000832044169050048127260010b00052000101285b03c84bdcac81c2e0c2270d0089414824207960202920d272210004fe702011963a8190600838395d480f6fb410004c8800238e8e4840f43000557139d60f75dfc1524c0018010046b8b107020002ab444404950081621d00055ea10168212a0540d59b74528c661070680b2d042248ef0072830080c222cc533c000004802088040410900b42f3cc650080f2011340091c01000203b409c022a08ac7ac39fd000055d00e6200501088000ac209c8bf913428c30c0e842410d060800d2b00a1940046c902090000320a20302af17880b2788a0a14300024c95ff88008204110d023b5e8c9046041094000404018811bfe0400c900c0c200150f9000ed0084b19984c80328dc30124ecd8f960704445800030d7e81e7588488e565cb00406030a610385674ccda140213100028b944022596b07da415cd81a698b62c0837c0009083190dd900037ca10808188ec025fc050241dc9aadb8e2800bbc415d9442cbc89358130028830685097f07000882063de42d2143142000280746852015272000325941800040001200b985b0602a02e1a659c864cfa5026220f4404064680003590ac4be30a730b8c010400d5affc2df974bc84024089030000200020649010a10cc2003240c600810abe8e020010420022922400040818c28401403e6a0004221088409cb00203040b1cc0a20643c0c004b020c84e1b0040109121196802244a2ab2288010001804006002f6d1420021f1366079623d26793f108c8302c6128a0c811af10000120480014da84788d002100804957dcc64077a26a538311b02291602419aa401302bc592821df0a00800164fcaf8e800350005f0f805161202048c15c0a17540129002bc94a080e7300008000000000285e0ac14602c6c019d9f118b847b03800888145477c24807483c6830b4d1d42fffd19e02d10e08a250407c233403fd8080fe78f3098acb093a4b2300209001012e44b83009dd0002c412e58288208720c0641713040261a5d082318888533132fe172007c80bdbf60,0xf5feb76de7bfdff0ebb06a7ffff56fca66c79ffffe6d8266fdfe3b5f65aff8c4b7eda5283dfe0555396dfa7b2586fddde1cc8081efffdc957acb8effe65a0d9e195b7f9f2ff7f96adef4f9abf7ebfbf377fedfe7e01f9465e2f5aff7fdc0019372efd7ff22f7a7f6ed4de7dfdcb9f8f6ffb7dfc74778ec5fdf24b3f77e17d8b1bfe78b768aad45a69e3f85417fbbd5b726fdb493027febfd0aa5f38bffebffdbfb9a9c9d228878f1fdb7fff8e17c7dc8f771f2ffbefdbbef7fd57fb7d9fe5d7cb3ffcf685de6fee5fe61fafd3fbbbedeeefaf5f7fff3f6cbefdf7fb4cffdbf7bbb3fb92fb5b632367eb3d7cfdb7dbf3adb7f656b03c717dafd2fe7a3f10d0eeffff7df9ff1bbff82d9eddbbfbff37effffdffed46e1d1dffefff9ffffae63547077ac6975eb0dffeeeefdfebfeed43ef100fe7fe5a607ff501fde899ddfdebf45bef7f9df9ce3feb9b7edeff17669bddede77b9fdfe7bebc5d6889d3f087d9428effe6ff9e25b680fff7ffef7d99daa3e6d88dff5f77f7b9a1fb96f9dffbff3fafff7beffd45c7d7fe5f7fbfcd77bfbd4b2b7eefbdedff3dd66e75fd9d6bffc577fff65d37f64fbfcbff487697a6fd497ba7c43689efefeff5ffbffbecf9bfdfd3806f3bff3f098dbdcb2ebfdce327bca28eff45a837ffef8e7ff57fffd192e6f275df5f76f703cff958f7fb1f7baaf68d17878fb97fff69bffe5bebeee03b0739eef5fdb32465cfbfcffe0ab2cff576754fbcbbfe341a7b5feee6e9ae155f57bb1e75c9f7b77ffdf6bf7ff7d0b5ebff417bfffbfa79cdb7fb6f76bfff75ef1faa6a496b9ffffc3e9f7bfaefe5ffedbd0dac1fdfb7b5ea3bf7fb5fd369fdddfa8cfe51f775fd4fe2ef0ff25668e30bf7f0fb5ff247fddffefaeefff7e7dfdd0fff77affbfffe9c1ad17775371e65617ea7d7ff3e3f975a9cfefabfdeedbce7fda3eb67cb7ff0814bdf75bf5f77fb7f077c3dbfabdf5d5d028fe79ed2cfe77d9e6ffbdf3ffcbfffdefc7fef0ce7ffd6ff3eabeeffff7dcba20cc3187f0237badff695b5d77fffcdc2f1ae8acd3fc80dbff7fa6fbebfcbf5df74fcf7b37f62409f],
[0x810305013f98410115e9400408ef07fb9e867aa06d87dbd6ae3f6faba54d4570c5152883c8d7e304d50629de27143abbdd706be0001e369adb475624885d3ce70860af13c8a07b02f1fd5d47c54271a62f5c01011acae38afcf07dda229f112240f7903ff4b180f30c20e31b366440d4f39b830bc26bb8934f84155fe00e72e621dacc15521339df7e4febeae4018881ddbcd6cfdb53d937102159d5db220068471ef59c5dda04c33bcb827b9af8b47b6e34c1e478c5036311d8422fe911606cd80609fa1dde2fc891fcd1970ecd87f8bcb4bd99e59199293d8c1cb3d285e267ec004515dffcfeb815dca031ee207d43ffa51beea8ff824febfe55db7c0b010000801cafd84092e2f7a2dfde0fc6affffb0012e93a7bf63cac06110ac394f0d7f593368914f3e03d815ae280013f84feff7f80134fb83ca5f30126e7f8a170a9d7fff5803f0806ee697c508a0dded3dc8d904a07b1b88d2a007496abf4beffd690046d026fef6832157e81021f7d51bfb377adeeff3cba6df08490e3440007ee5aea6611ad6386860a3ff55337ebc558930a43519ef4eef45b6f40a62900f5a891eb6ff6ffb917fe605067cd81105fc87fcba4d324e5ed4df80a4c44beab0302fe7de0081c3d042d235d4fda276a74322e0fff757d9f60263f7fcc03d69b6fe4deb369d8947358b25e781f16cfc51404aed805e471f0e1fc001f7034d1f47fc20b18ad20374d19267b77c712bfe7eb19ef18045018fe78de298b4cf94fbaacf2e6a1111726cc1a3ed2986b0db7778083c8412250fac3b9d43765ddbedfff99af55d7e8e93b20effd035df2ba41b63fa4f10ec90a54810410cc41084947666057f81ae1ace42b91c14500dabbe9ffe6e2f07c4f157c0700b751d4f0fb9734bf0b4a4f950422133f4ff88e00ba1f7d3bad1a05089c4aa15e322dcd7f67f2de6748675e7de9fef4ebc17c290e3dc6caf5c0ff2c45620e2a08280a66140bfa8c058b00021d4366e3d61210186c300022d0055544d8b7beb6c5dd77de781fe080d2b88282a0ca2310e793f1d8198e037f08028059151707cc9bee362aa9074000286,0x3d8c8ff9efbbdbf0ebfe948fff78bfb08bf98c71784a805eefcdfdbf7fae78bba42c25283757449d103dcb7ba71e3f1e60940403dfd61c0300420b835027ffc650034cef6f8706730e37b00000a85ca355ea1c5171befe01c138f987423ff1028d29e8933ee6f2fd89754ee0ddd9f815fe92c34007d68dcbdfb9a4060017d831b8a6f2248bad50d59a2b97f4febfcf77406d851cff7b214c82f4d210e25c5fff779f9ffd6d4b1a40210cef7ca0faa4985842baff1ef00b841fd85f3d20534207a07fe827d0897841277c37ec0d54b6447cc9ddf5dff462dbedd71f3e92d0e158513faa85b51dffdfcdf1d7db7b6cc73a4805a6a901c7b658302fea4077edffef2fdc6b9f32bb9fef99edf2229bb3deebb74bfe10fd78009c32f04e8c3be67d4f452325f4e723d16f6837fe19b9fa7bf0ffffe280dfe0a53b81389908a9959dca18e0c0898cc30589f86a4dff9742d2ff4821cbc243a210815be50895c63bf6bf627cae80641d13237fb7f7e77129d806d8fcc421a14a051d5ef022b6922fbdae82ca01dcad1764f95ad777a88c4905e2421952da9fbdcf10b3e64778dfeadc4177dfb6dc02078faea9ffd6fa35c7d5031ab58733c9001438d05feb7a6c9567ffd090af3fc0c90ccfd73e383ff2a1003c20287f77bfdbe13f9420594b781308e6b10101fdfcdd0ba7f088d5e293738e72cd148ec31843bf6a73d61afbe0001b073f6e94e9bb34659fe7837ab3b51bf452678fb4d9b0b51e075bfee669ae415fddb19e45dd371a86593eb679d420a5ebdf7fe0ec99f82fcd84da2a529c9264ab26d64237eaa15df836df31caeb1d61d260049d135ffaa8323cbf88f5952868aa4e906e19cbe21594a0e963a65752b035af5ffa330342f155fc8af7eff7ddbe98dddf3f0ea3b5e0888b41778a36b59c6b84f6573db63b356ed580b03a3eec1a43c04208182267abc14b47b6fab88f897f053c39e4f2b2a2ad2282e61eff4f2f779adbf83c98bcae1fd6f299e47a5f51426c8e0997deabf58aa00de5587f622fbac83ed3c7d36fc6b942f1aefaad1fc80762f7dde6276a88294a706c57937f46409f,0x4a17737383ad200f055eff704008fb3499e9838a0525065f6ad7fd9f3a90abd7dfaacd7fd705c40eab9f160fbf818783a338bde2c7d4bcc452a88d7e6747dfdfdf7bfee2adf9ff668e23f69e4b9bbffeef9cf3bfdffb3b9353fd8b07dbe9ffec003feeb9bec6f61b2bcdbae84df1c35c6f7f9a5f450f0fe9debffc5a4fee29ea0aa7a279f1ffd8b7186ebefeac9afcb0e3bdc78ffdff0d3ae6efddfb7cf9e2947d890ffeffe965f011de1815b796e838b76e2999a21e0d66b5af84643d39e6873381f227922ceff7eff5cf7be1f6e5e5493584f1aff800da93f0151ad0d64e9b7fbff96717b6ddfdcd4816eecb6cc62940076de90071b1df353fff636edfb8403dff95fe3ac4697e4968fbdfe6d3b38bb7d608d59b25eeffc8b7d1746800ecf9c3ed6bf7ddffbf83e935ae6f8e3f7c67fff7e8004c64bb7b287a1c7aa9bf958efd7f876a43c1f45ef96eb3d4ff9c3d65925088907e3477ec017537eabe8fe7fff40077f2231dbedf7fccd272a269fefb3b348c0265d279467fb7be7f5940427ff7a201b4dd7e2f7fed8f7728cdd153f134cf4b9c7fa5f02d5baf7d0d739424b667da7fe8edeba11fb8456799178fd30952bf1ba90421fef5f7daa3c3f999b7ec9049efffc3d64b7efefd477fb738d8ff5d397b7a1fdc0a78aa767f7fed9541037bf50192deffcd0b8ecbcfee7d7b23f5e6c4f467e9ffdca6753909f73d209b06ededfdf8e5fb2df37fcc3f7fc5eee4185fee5ff8e015e7f5169b4bbbd74597eddf178f7effb7efed6fbff9bbdfbd97e3bc9b254b6df9ebe546f6d479a52da9435fa2b7facdbdfdb6f74a303b62bf4f74b9561f67104f47d67a151a2f67f377b4be396e3cbfcbd7f32dd82e291384b56e6ff82b0feaffce01205d6fbffab4bcd216466c0c8839c480d174d5fce9f575cdd9bd784e3f35f6d38591603fef687e663b9a22101fabf83ea07e3fb8879fd1377bebdb5bedaff2dff21e77f3d77ff3bdb0063594b82e3ed66109b4cea27a963634306d8b7be95912e56fc326effff27bafffefffbb77a58ec4c70f5b7f8e18a6daf69613d9ecff9be8f7f25fc4d9fd7f,0x420b44023010b03f44810000000100010000242173588100040002000424550040960843e040801284a254900000081800a2795800000319045570800000000186208001004000100014000000400004886020280e4484881002008004000ee6240001024101080402001000b00c0a01804020002031800020000904b168c6056010080c205289008700000002002000904002000000200015080a62830100020050e0030004000e2042a0000e084000000d410685220441802208110042a0808000120022800000008a30868402000022c65b044003002400088225600610840040100a620902000091e820100201140d800814f6be480002c01000990000800200482004400010c21200200020496400219721201a510002082060002081b48494080000000000100210040180048000001000308c0404110344005620020020804082081000110000640b0840c0185a2974000102410200107e1000800800180011020142405c001b200083062040c0014001800006400040018082008400000ca64042a800000100008020282000b4c60100600a1e508c098002000408ac0804891682000020500221610a0006e024408096842000000000001c8200000004ac10c00005123000001080010c58007d11840d000224c70080028010acd3ed0404120f000030c0012408000004d80020212028262002880a44320c500184f840100300468f5020003bc1042000100c2001c301008010426005bd50012808206008daa20840101210400040040a6c08c060c88000441048848082821280425880c18010100000082037ea14074004024400e0102402148004a008a8820400034000800040102a4d50838096055040011006800cb8023a0883a00000050a260000a0102764c86b2e060110c2440086010000010180008100200416801041000b1c06c546a05436c01480800008502e28840414000000025d70f80000080000610204000904000120001040056100090041440000000211403000008101c0090001000020108008f4394880868010a00020090040200000000081004cb099bd60]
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
    (rawBigPlanes.map fun lv => extractMask13 lv 0) = [7,56,137,268,448,522,1156,1537,2081,2120,2192] := by
  decide +kernel

theorem lane0_activeFamily_eq_extracted_row :
    slotLineActiveFamily rawBigPlanes 0 =
      (((rawBigPlanes.map fun lv => extractMask13 lv 0).filter fun m => m ≠ 0).toFinset.image (decode 13)) := by
  rw [slotLineActiveFamily_eq_nonzeroLaneMasks_image_decode]
  rw [laneMasksOfPlanes_eq_extract]

theorem lane0_activeFamily_eq_row0_pure :
    slotLineActiveFamily rawBigPlanes 0 =
      ([7,56,137,268,448,522,1156,1537,2081,2120,2192].toFinset.image (decode 13)) := by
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
