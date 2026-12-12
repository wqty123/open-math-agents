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

/-! hard319 data -/

namespace CycRawPlaneW
open BitplaneCyclicColoringCompute

def width : Nat := 319
def full : Nat := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def rawBigPlanes : List (List Nat) := [
[0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x2000,0x0,0x0,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x2b4800ea04da96ecda32f3b3fffde7ffebf275a0410195ed0070e9822b2b5bba473bfadf641637bd,0x54b601047b24690325c90c0c00001800140082099ed66a12db061025c444a0410884050000098002,0x1fe11800100100004004000020000000d08562008000020090010000000001040000000000000,0x2fe110405001001c000400002000020050a4f01c2541cf86810300048828118b0400020118202,0x1000080000000000000000000000014680010a61c2a2203070001c00420780044050000080180,0x54b401047b206903240d0c0c00001800080080001800000000000004040010000000000000002000,0x2b4a1efa9fdf96fcdafff3f3ffffe7ffefffffbf5b2ddfdfd7fffffe7fbfffffef5ffffffffeffff,0x7ffde1ef60faffefff32ffbffffdffffd39275e0e4f3a1c12c90efcbbbf34d06f7abbaffdfe75c7d,0x2000200480064810900404a00000209be04840,0x0,0x0,0x0,0x0],
[0x5eff73bffbf7ffffffebffffcbbfbff7138992761ac1604abd8d0000154285c5bac800bacba0ee50,0x8c4004000000000000003400000024040c00610081804030280a009042000401f04000100000,0x40000000000000000000800000c1402000660000000000000000000000000,0x21000000000800000010000000404008c4166188010000110e90c1e03aa10c0245cb9ac78406102d,0xa4880aa00c296ecd006f3b34bbda7e7038018204020894a40200e0a010043c00200401800100200,0xc00041000000a200000b4000010300000002001048400000000000000000000000000000000,0x54b77315ff25691325c90c4c0402180028698e579ede7624b1cf3015c45cb0391834250020098182,0x54b7ff55fb25691325cd0c4c300218001c6d825fbefe7a3af36f1035c44cb2f9187445002019a382,0x21400040001804085a322121b1514179c9f275a1c51e93a10852f997eb2f793a47bfbfdf640f35bf,0x2b0800aa00ca92e48010d2924eece68ec2126180002100410480c3c83a330c06e1020a25dfe65c7d,0x40000800004a00000201be04840,0x10400000,0x0],
[0x71b17f556b2969137ffd0c4da04258380014640e00200b954222067c42977e1a211cb7e270472db3,0x2a800000000000000008002000e8619190521e300004cdc101b8280000c022080586a0504c,0xe8000140000000000000000000000040200000800000000000080000000000000000000000000,0x2b40008000ca96ec8012f3b257fdc7cf0b8ae67010c1e040b10f288685428105bb24273859c0c440,0x54b773547b3169132a2d0c4ca0021810e4300107840011a500f0500012090202440b088300221805,0x80018404000055c0000108000020000010004004000040000000000060000000000000000000,0x80c2a00100000000000000800200010450888ad1a0c1a0e108121282004c404c140048d100208,0x4000c000404000000000000000000003404080923200e3e0a801020001400c000c0400000100200,0xef3d080b0c6beeda5c7f7b657bd8fc713899a763bc1e44af92d2802054083c11ac1d05800108200,0x5a4c23ff4bf3d7feda2afbfbffbfb7f70ba80661c4dfd3e0b5523e5fc5ccf1391e3db5daa209a182,0x21000000000800000010000000404008c0526180002000010080c7d87ab31c3a41120a05640f35bf,0x824a00000200bac4870,0x10400000],
[0x402080000000000254200b21400000324420801041e1272bc1fd000b8aa94698ce10007e008f4ff,0x2b410094008894cc8014b30043f9c7cc0bb06440a1c14409012020de07410992331007f801c60100,0x300000004602200000400000040000000802000000000000c00100000000000000780002000000,0x108c776bfb736b335aab4cffbc063833002d1ebe4a0089c033000f704881482a00008008042f09ff,0x2f420880008c94cc8550b30043f9c7cc3380c0001100661880092004140294840800001068000400,0x40010000000000002004000000000000000200000000000000d28008000000000400080000000000,0x401080140400000000000000000000001c10a06030c7a00544400e8243400300d306186090e10000,0x208000040000000000000000000000c40001900018100440000000000802040000000028000000,0x10acff6bff3169135aad0c4da80238302005100eca00099442a4402000204200400a008100001000,0x549f777ffb3569137fe90c4da8023830d045991fff282daa0a6d9021801460d020fd612011100200,0x2b40008000ca96ec8012f3b257fdc7cfcbfa67e104f7d263bd32f887a77ca1415feff7df82108200,0x200000008007597897341fa01fffffee33ff8f,0x8200000860655cc6870],
[0x440400000004cc8009034d808000c008009c3b9361fc00c00769f7c077e917de20000000000000,0x1088736ab3736b335aa24cb23c063833100f02440c0000c7301806003f8000680040000000000000,0x10000014c8000000000800040080000e0a021800080000801200000000000002010000000000000,0x46370c144c0400002549004dc0000000045030d156a02931082010093f543457dfc0000000000000,0x1088f36bb3736b335aa24cb23c06383300010e00080014841208e382402008000000000000000000,0x4000000000044c80000300008000c0e08001000000000080110000000380000000000000000000,0x2000000008000000004800040080000006e000440000168291200148000142000a0000000000000,0x2800008000089000001430000371c70c031040000100000004001000000000000000000000000000,0x4533881400040080254400000080000034008200004100100220a000000000000000000000000000,0x6c338894040c9000255030000371c70c1f00c000a01e021644c04400008802880000000000000000,0x3bcc77ebfbfbffffdabbffffffffffff0bbf5c3efb5fefc876cd0820000843802010000000000000,0xc04023eb249ed2238ffffdee87e9d7c87ff0000000000000,0x20000001060259781628378100000000000000],
[0x8090000333001030000000000c1c6fa28864dfeb13d0000000000000000000000000000000,0x4c378c154c0c10002549004d80000400001010279a2000a028000000000000000000000000000000,0x20c0002000108040008000800371c300030044100000000000000000000000000000000000000000,0x800008000081000000430000000040400d00476ae1e0283e0000000000000000000000000000000,0x44370c144c0400002559004d80000008080a308810c1e86018000000000000000000000000000000,0x2000000000008033000000000371c3000301c0000000000000000000000000000000000000000000,0x8021000000400000008000000000e0800d400020000000000000000000000000000000000000,0x1308734a23f36c8cdaa6cf327c8e38f3200000000000000000000000000000000000000000000000,0xc00000000003000000000000000000e40001000000004000000000000000000000000000000000,0x1308734ab7e36c8cda22cf327c8e38f3102008010100140c00000000000000000000000000000000,0x57ffff7ffbf76fffffefcffffc8e38f314a59a004100151c00000000000000000000000000000000,0x2800008000089000001030000371c70ccb1e6f95dbc13ddc70000000000000000000000000000000,0x40006a243ec22388000000000000000000000000000000],
[0x8000040800000004cf0000000000c49f80000000000000000000000000000000000000000000,0x2208204301f08080820000020300c000104030000000000000000000000000000000000000000000,0x19005388b2077c0c58b230307c8e3cff000000000000000000000000000000000000000000000000,0x208204201f000808200cf0203000000583fb0000000000000000000000000000000000000000000,0x800000000000000000000840000000000000000000000000000000000000000000000,0x19005389b2077c0c58b230307c8e3cff000000000000000000000000000000000000000000000000,0x7103000b2040000000000000000000000000000000000000000000,0x64f70c3448008373254900cd8300c000000000000000000000000000000000000000000000000000,0x40000000000000000710300030040000000000000000000000000000000000000000000,0x44f78c3448000373254d00cd80000000a04000000000000000000000000000000000000000000000,0x44f78c344c000373254d00cd80000000608000000000000000000000000000000000000000000000,0x3b0873cbb3fffc8cdab2ff327fffffffffa1d0000000000000000000000000000000000000000000,0x5e20000000000000000000000000000000000000000000],
[0x8000000000000000000000700300000000000000000000000000000000000000000000000000,0x1000008020000040812101000010000000000000000000000000000000000000000000000000000,0x46ff2c7649f803f3a749cfcf80000000000000000000000000000000000000000000000000000000,0x900000000004000000300000000000000000000000000000000000000000000000000000,0x18000001040000000000000000400000000000000000000000000000000000000000000000000000,0x46ffac7649f803f3a749cfcf80000000000000000000000000000000000000000000000000000000,0x200053802007fc0850a420207f8efcff000000000000000000000000000000000000000000000000,0x19000008960000040812101000000000000000000000000000000000000000000000000000000000,0x200053812007fc0850a020207f8efcff000000000000000000000000000000000000000000000000,0x410000000000000000000000000000000000000000000000000000,0x300300000000000000000000000000000000000000000000000000,0x7fffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000,0x0],
[0x7fc001020000000000000000000000000000000000000000000000000000000000000,0x5380200000084004202000000000000000000000000000000000000000000000000000000000,0x0,0x8000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000080000000000000000000000000000000000000000000000000000000000000,0x0,0x5fffac7fdbf803f7af5bdfdf80000000000000000000000000000000000000000000000000000000,0x0,0x5fff2c7edbf803f7af5bdfdf80000000000000000000000000000000000000000000000000000000,0x2000538124000c084084202000000000000000000000000000000000000000000000000000000000,0x407f0001020000000000000000000000000000000000000000000000000000000000000,0x7fffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000,0x0]
]

def colorPlanes : List (List Nat) := [
[0xad9784ab1708c005bd1456485018c391120a1f395bc582805604212e83e6e98609ad7c62ae491c8,0x77a1f1fc7e46336eabe5d99bcaf337f696860f7fc042bccb98e2e43c030f23e301b8c315e44201b9,0xb84800381ca101040f482245418c7091a4f4f44b0193b29f2878990c3197287902c852190326b86,0x14200000080000001010000000000080100182a0006902e1d0021040010005441400410c02004],
[0x561a2b7556e00feeebe705d28dc13cf20d8221aa45e47e0eb208e46a90edd9dd88c103b601197fc6,0x2ba234421988e0918bd28a2cc42e043d86512d04584006840060144805844005c089da2401096c06,0x17cc836464e483eeb140cad258e374c688994201488554080e8a2195840a5fa0003ba010a0580208,0x1c00820121000080400000004030002640c401201830111150a18320424022606304d1e46840c],
[0x3e4152435ef163e4fe7673baa6e754bff230c627ea00a8ac075c4190845a64b8065dae0c30002588,0x3d480a22ef39c10977acb1459b2e7074b228d692aebd21da658c3c4bac38adc4dd9ec474749d4ff7,0xaaa24f301c8266fc5884009088ca4c003c030095863d946a0803c707dd2095d91d559f6e515d871,0x555481044c20499032348c24c421983dc04087023210048892460005000c62810408a00000682404],
[0x1aa82f00902927d0771aa9f48b123de909d156aea7db7cc14dd2928ac0c2f9865c2ebd6de6c03b5,0x348c37ad513ed776781f49f268f7738fea00e1197cfdd67047a860be3d8a1a1c935448e8f594d83b,0x741007054f392d8237500d208123d81dac46cb2504b85333210abf560a4df066a8b878212b0bf84e,0x3a0a85800c4800080a4924476480400410002101902048c58b00201550044980044068600900640],
[0x336d512472ece58ba05649297c28f46dccc4c55b14a149cb81f7bb2052213bc2e3073059782ee5fd,0x580157a5fc3153ef16f5d1febe8570db3fabfa3515e0d17dd1aa745423af15ba644ea9f25de39443,0x8ec1a3a3e022000010920650c14e3215f0176b2c30110491ca01758038f048350b0a944fa3b220a,0x4092204980148e7408902f9240e1088ea0320905146483b00455808c24005a1c916d548386c44070],
[0x3cec1254eaff111bb0951a2dd624177d3cb43c9933056143fbc323ec6fd16c5b87970085dfbee703,0x29722686cb1cbc082c3ffe25c704487905faf106c1886228e5dab7188801d79a9b9b4c180b832d40,0xa40c48ec1085ae43c264f0c50cc488000186a2f052aa6bac1085bbb103024c5236d0a9154100e80,0x118c1b202ae121c6c3c981f2acfab7b7220187a05ca68c510ae7804127c5093670d2372ca286a13b],
[0xf86641a959bb0d470180365a15187a94b0f90fbfd9ad2e5ed48d9e7a7a9a1fcb730000000000000,0x7e18ff0badbc0d5674802d657c0abc811e058f0127c28cc5d04c92010783865fa670000000000000,0x4135dcdb3b4092edd8281393261103e2200da0c0017d21ce45fb6197583850e05750000000000000,0x18c823e4c02b67328c82b8de4b46b4024f62113b3ca5f01130962c20f356fb1ce8a0000000000000],
[0x7e6be05a13ce39aefbfde6375edeebdf337b5236cb22110c28000000000000000000000000000000,0x77c68d753c972b0e01f230529142328ae273985eea40621d0000000000000000000000000000000,0x820580982607f00e10b0c840001018b43888f3435a9c0868000000000000000000000000000000,0x4a09534761f17c0fc1ec071a18ce38e203c5020c9018414600000000000000000000000000000000],
[0x58fd78b5902b7ef41b401c9f8b847cf2310b80000000000000000000000000000000000000000000,0x129c234033a10010b5044600274470933b010000000000000000000000000000000000000000000,0x24a010086e0081822ca50100a7214000ed8440000000000000000000000000000000000000000000,0x35030a3fdd19af767757e4b9288c38fbda7bb0000000000000000000000000000000000000000000],
[0x7f111dc66bcd8f76e7d8c69bdb5ab800000000000000000000000000000000000000000000000000,0x1b215111a643ec129893214079ddbc86000000000000000000000000000000000000000000000000,0x1102821010055c810023015401004824000000000000000000000000000000000000000000000000,0x64322aedca8083eb37fcc68bd2360340000000000000000000000000000000000000000000000000],
[0x40149a34e60561124422b64000000000000000000000000000000000000000000000000000000000,0x73d78c7edcc4a3f7cdc74eba00000000000000000000000000000000000000000000000000000000,0x41100901040a801800008d0000000000000000000000000000000000000000000000000000000000,0x2c4c8410913450002c05130100000000000000000000000000000000000000000000000000000000]
]

def permDigitPlanes : List (List Nat) := [
[0x3dedf3be673bb3fe723872ffded9b3fb7ce3bf2bc8dae165d5eaea2cee177f0325bbbf51eeae85b1,0x160a601040440101238a864a42dc03dea40420005391108548a0c51881874a4c4235a2480084c42,0x6b50a8c219c84c80dd657d4023220c04b1482285e01c16aa7c820186417aa4f848746386a0f0138c,0xa742080c07b265069a02bed4d503bb4e170c440a428805881d82198705500326c99c091a4a2400],
[0x43b4085102c0cc9081fcae64552d0c0dc3010c2e0d20258230004a310d40e4406c09da860a001440,0x368c21f452f4e3eeabc8729bfac734f276a9bdafe8dce242438073a6bdb22b78251ed3506fc585bd,0x143e209840732e5182ec09a00d183826c560351777a9e9dd41f920d1a9b128332b2340dbb93224c,0x2803509aab0a501144021840223803049016207e920229318af5c838c305040312c04d09103a2380],
[0x821401b8b0f32644691a9bea4f483bfa60a003a1578a035c880d3b8da95440330c322010b730240,0x2061f08820061090189d51242619030970422301c01a1589c462981c9a9f428304b33501a10b0588,0x3a544581ac7908085fc222454114709400b4caa080724879a00d7e396a5645fa0898c250b934a02,0xb00224395c80000c9614140200404002a000195753c123a52080016493a12d8545232042060044c],
[0x2943f68aa50e72f5502311da22de43823e566250b25f9b39d67f8c59c21930a7d6a66d2d802a6d86,0xb03524bbdcf1011c76e0840803f0734ca1600d417220db79a7d8a0ac325345b3286360d0a7a2240,0x5638297452f06f7ea3d0c4bf8dca3cfb05a891af40c4f14a210079a631eacbf80d1760d2754d9431,0x5cfe8d374b3d8d8b7c1747657d04f84923fdde6b4fb96ce46d1767ed6456e904eb3980feee24f87b],
[0x63d7cac90cc69c019dea364053178f005b572f448f20180bbc9f900017cd92e34aec938f911333c8,0x6851dc8bb90b5c805600bc0083304b34914a63909521103daee285c2426da69fdca049a790b25fc2,0x543a1d35e2312f6f281385ff2dc6f8cb27b4d07a37f9ea546175767838d0c904bb053afe4f55fa7f,0x801420a150e7274420d699a80f903b6cc0a0081604087a180888987ca27343b4092600120220004],
[0x1deff12ee93bd10b7c3fc3255c13334940ff9e555a844cf59f77b38c7f87690333fdc259ffb7a239,0x49322e12870d0c8148bb852425034809491c407a32072a34309d57e9d0c0d404be4506aa0bb97e0e,0x8540098002b26408000a9a50f40386860b0c101d608011808081880601042354ca800510020448,0x1708357472f1018aa36068018824747482a0d0af608362461360767631a2097ca11016706fcdc837],
[0x7658ade5d8f06ffeb5c43c9b2bea7cc6b5e8f394b5fdc7d26f023fdbb1f08b5cb92661f2df8dd9f7,0x689608930b08ee6544875f9a73e0888695152d6fef64aea02a1550355dc282004a18c98e31e131c4,0x174a9174eaf0236fbf6a00dba8c1b4f244f4937e32c6fa5a1df76031a1080fc013601658d40ca03d,0x6010188120010c00088db50003030800510020008520148c22e000000848a4a008040182004011c8],
[0x142a27245435637f221a40ff8ccff0fb6eb4d1c162dbdb4c439d2c47283e5b9c83154c7864dcea37,0x7d5a8ba6dd382f6f7e23f5db8bc638f21ff4b2d5f2c0ca703d1f300ff1e699381b740bdef5f5b3bd,0x68d7de8a2d0e9c1156033700d31c4b303b576e408a190921ec7f8e50c651b407aeea89ab8aa27d82,0xa420119200e2e400108abe74e2808f84010dbe1d64a0100080423a0d206238340fe2041a100640],
[0x2c4844108c080009d4882005001440040414e040d2700020e82145995840064846aa62481414c4a,0x55dfdd3d6a32bf7f3c27a7db59d8fbc225ffde6a0ffbedc1ff77edf02e51a9278fa894fbd416fe7b,0x9002202050d408040a8480000230004c8080005400200241288018c410630204454540030780600,0x76febbe4ecf1ef7fbdd296ff5fcebccb1ff5bf509ac4d95e2d7f2800a448dfc05b2fe9dec484b1b9],
[0x623178d832c31c008bd5dd6487360f3d930a20afe0022687a060c3a60b63c45b6c9715833a92178c,0x769c3bf476f18d0aa94476015b00bc4019a1bcafc88474ce2368723735ee9dd82958b1d26f0591b9,0x362a01e4d0f0019ba3d71925ae28347db0b4b1d0b29e4fd243952813a8304b7853030d58440ca1b5,0xc496002404c0801008e2007001400068494f0148190000446a15cc949216048078ca20b1994a02],
[0x2b0206c29dc92275cfe3519aa2c844b21c1c61d1d245993e1a9d1dc6d0aa36fc9210012c21e1698a,0x2e5c44890c3f274935143bef4d847bb044b4f957845931f84828fce0f2b46fff0fbea25ba4a4806,0x84000100058000000d63405005800042010c014d20148c0200000d0c0e20800018b20020480040,0x7759ededc8f61d1abde414410b1aff4031e2f31095bf45d3fd02bc4132d18b67dda61df3c517dffb],
[0x541a1d3472344d8b22068c01a920f87481b4d1ea22877ec8217564722068abbccf405cfe544cfc37,0x16283765e4f1419aa1dc88650c2ff44deaa0d01015bb55de41682e40201c59c4f1476c704e94ca73,0x284096832d0840105400b8400228c00498406300852101200c6a1e50d0841204a02041208b2149c2,0x7f7bc9fe53fa3feff3fb35bf8fd33ffb75feb2eaa2dafa6bf797f1a27af9e9db0fe535dbc5bfb7b5],
[0x5c9c1b37f73c8d8a68056f017920b844a9a99cbb7db876f8616861a7647a9db85958b8d2747c927d,0x1faf417e4bfeb3efe5f20aff5cf6b7cfa6bf9d6a2adeea63d995e1b966116b6343cda459546ea035,0x7cbd7fbe773add1a62909625ff1e7b791ba3fcae88816161a368ec626f65d91fcd8dcbf344a6ddb3,0x100040000000010022488008028c034800840002005178810001fc1108c0084a00002241bc14806]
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
    (rawBigPlanes.map fun lv => extractMask13 lv 0) = [7,56,193,776,1041,2057,0,0,0,0,0] := by
  decide +kernel

theorem lane0_activeFamily_eq_extracted_row :
    slotLineActiveFamily rawBigPlanes 0 =
      (((rawBigPlanes.map fun lv => extractMask13 lv 0).filter fun m => m ≠ 0).toFinset.image (decode 13)) := by
  rw [slotLineActiveFamily_eq_nonzeroLaneMasks_image_decode]
  rw [laneMasksOfPlanes_eq_extract]

theorem lane0_activeFamily_eq_row0_pure :
    slotLineActiveFamily rawBigPlanes 0 =
      ([7,56,193,776,1041,2057].toFinset.image (decode 13)) := by
  rw [lane0_activeFamily_eq_extracted_row]
  rw [lane0_extract_eq]
  rfl


end CycRawPlaneW
