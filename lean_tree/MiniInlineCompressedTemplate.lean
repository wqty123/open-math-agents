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

/-! width8192 data -/
namespace CycRawPlaneW
open BitplaneCyclicColoringCompute

def width : Nat := 8192
def full : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def rawBigPlanes : List (List Nat) := [
[0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x40220001110000150214000000010001400008108000000000000000011080000000000100000000000002000000000008021000000010800040000038002000000000801080000100000900013840101800000000000004040000100014000000804000000000000000000000840000000000000000000001040800000000000008000008000000000000000021000500020008c000000000000080000200a00000000800009060000000003c420000000000400000000000010000000000000090000708098000000000012800400140000800000000000000001a0000000000000000000000000000000000000200000000000000000000000002040c00000008300000000800000806000000010000005600000000000070000000000000000000000000000000000fe020020e000000000000100a001400641000000000000000100000000000000001000000000000000000000000000000000000000000000000000000000000800000000001000200828800200000004000000000000900000004020500000004000468ffff18001000004000200080a2000080029400d809541bffe800300000040020080000000000000000000000000000000000000483080004302048180c8508080620080000000010000002a8082028002001200804008240880011a0020810010340000000002000214100401004040000000004047ffffffffe48210820180002615180001109180022400005000000000040000080000000001200109000002003ffa400040060000000024020211208008800104884800400300104060000200000142080902018000020400000040000000000000000008810d2131d800890ca164b300004002c0001008000002140200300010000002011000c301118056e00102010006000000027fff0200900001020000000000000000000000000000000000002000280000003fff092fc0140001002440f05c00002000900c848001044900000198a9b07c640a9379c14a53f8213c3f042a13480011001821101180108003018a000000008000000404244001121f17f826e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000,0x0,0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfddfffeeeffffeafdebfffffffefffebffff7ef7ffffffffffffffffeef7ffffffffffefffffffffffffdfffffffffff7fdefffffffef7fffbfffffc7ffdfffffffff7fef7ffffefffff6fffec7bfefe7fffffffffffffbfbffffefffebffffff7fbfffffffffffffffffffff7bfffffffffffffffffffffefbf7fffffffffffff7fffff7ffffffffffffffffdefffafffdfff73fffffffffffff7ffffdff5ffffffff7ffff6f9fffffffffc3bdffffffffffbffffffffffffeffffffffffffff6ffff8f7f67ffffffffffed7ffbffebffff7ffffffffffffffffe5fffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffdfbf3fffffff7cffffffff7fffff7f9fffffffeffffffa9ffffffffffff8ffffffffffffffffffffffffffffffffff01fdffdf1ffffffffffffeff5ffebff9befffffffffffffffeffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffefffdff7d77ffdfffffffbffffffffffff6fffffffbfdfafffffffbfffb970000e7ffefffffbfffdfff7f5dffff7ffd6bff27f6abe40017ffcffffffbffdff7fffffffffffffffffffffffffffffffffffffb7cf7fffbcfdfb7e7f37af7f7f9dff7ffffffffeffffffd57f7dfd7ffdffedff7fbff7dbf77ffee5ffdf7effefcbfffffffffdfffdebeffbfeffbfbfffffffffbfb8000000001b7def7dfe7fffd9eae7fffeef6e7ffddbffffaffffffffffbfffff7fffffffffedffef6fffffdffc005bfffbff9ffffffffdbfdfdeedf7ff77ffefb77b7ffbffcffefbf9ffffdfffffebdf7f6fdfe7ffffdfbffffffbffffffffffffffffff77ef2dece27ff76f35e9b4cffffbffd3fffeff7fffffdebfdffcfffeffffffdfeefff3cfeee7fa91ffefdfefff9fffffffd8000fdff6ffffefdffffffffffffffffffffffffffffffffffffdfffd7ffffffc000f6d03febfffeffdbbf0fa3ffffdfff6ff37b7ffefbb6fffffe67564f839bf56c863eb5ac07dec3c0fbd5ecb7ffeeffe7deefee7fef7ffcfe75ffffffff7ffffffbfbdbbffeede0e807d91fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x1ce9761961ec64ff7fcbf591a07fd23bfe23dfad7cfe0022241700a2250083008003a0900802550400521200410001008202070490b8fdc000000000000002000000010000000000000004000500c07cc23000545081000000000c01020000800000000900039000080000040070004000066a6e5b0001000068000003fba80004a8000000c168c12021dfbf7fbc77fdf8fe80db20d00c0089bdbb3fbff17ffffffb400123cb1e5d00e57dbff3eff3fbfffffeaedc1eeec3c6afeafdcb97d2fffa7ffebfffe7cf7c37edf5feef1df6f7ae63edf77ffc7adffebffffffdd9f86f6d7fcfd738837018b5e85fff3dbfcfc7b79fced96dee41e437c77cbebb76d7fecf37c5ffc27bb77feafffbbb8ef68757fb59ddbe2ffc6c6fbefe9ff199f8fb7973e3f7ff5ffffffee75fd8ed93e2fe273ff7fafeef6afa6bfedd766fcd69ffff946eded0f77167f8dd5ff7eff9ff2669a0bbca71476ef55be20adbaae7efffdf28f7be83ffaf3ee976d655eb647bbd4ef3cefdf04c7fffe7677d0aefba7c7c50eb173f88fb45f45d2e98fffbfff0e5efffffffffffdbbfe8ff78eeff83ddfff75f7b6d786affbfdaffffe7e3fffff953bacbffb046e96f5779b24ca102dcb10a844cfffd6fad7ff0747fffffbffff55ffffbffffefd5ff579fff96f7edffff9ef9fde5dbdd5befff6dd581e84f980ff73afdc3fffdfbeaedfffdbfbfdbcbc006ea5dfe87ffbaf956eff75dfe8118600aabeefff7388d26108b7ce1ee4d738bafffff7c1bbefff5f7d9dfbfffffb2f81bdffdf4242e381b777378bf5ee3fddfffff0500e4d7ed3b6ebfffd7437348d3df3f6de9e22576aff7fff487c027b9ffdfc9fef3efbcff5ffffb78b9898fd2e87ffbfffffff37ebeed8a49e7fbf7dbffeef7d7f7f73bffdfdd88bffffc45fe2d0571dece9e6c1ffff7fffffeff7f9f52f76fa9fc7c46fffffeee7cefb67e7ce3f2d3efffffffff928f06df0095de63dfa7378d160e7f0ffef6e67efcfdfdfeff9fefb5ee1ffbf7fd7fcfdffffc9ddb2fec6757ffff923ffbe0815df69d3d1bdb8ec5d6737196efb77b74fbbfebfef33de3ffdffffbfffff7fffdfd9fdff7f7ffd7f77ffdffffeffdffb7ff577bbdfe7842eefe39bd78c5feeb0df208ffeb3e77ef52355f98c66a904c2f9ffefeebce8ff7fff1d6ff1eedb5180fffffffffffffffdffff5ffbbfffffeaffcffeffffff7eeffefee2bd77fba6ffd2abe3fffefcedbffb47feffdbff6fba5db77bffe7ffffffffbefffefffe6ff7be7adfbd7ef1a6bffc00000000ebd5ec95fdaefd679eeeee67cf30fcfe75fffffdff7dffbffbeb5bbf66cde000000017bdfffd3f7677bd83bef7dfbb37ffc3fffffffffbfffffffef7ffdf7fffffeeff3d18f7f1e419fe9d000001affefff7b3feded7f77fffffeffcfbf000a2000034607c088c1ff1b3f,0x630689e28e138b0080140a6e478025c4011c205283017c8dd9c8ff4d4afe3cff73a40f6137edaa7bff8dadfebedffe7f6cfdf8fb6f400010280400a00001854d0268c60000000080000e0a0002190280000020000060c00100004004218011000001010000000200f7fffc50008effbffe100011000010ffff97ffe004041001a0040b00e100820400d8004080038800070100240000021d520044c0000e800000040000cc002180421a82400c000c0400000151236111300950150234202d00058001400018308088120a0110a209001184120880000500014000000226011092803028477401024a17a000c2403038486001269211ae1b880083014489000130c8300001844880150004443109708004a60001800193904101600e200200008c0c0800a0000001080023000c180018c00805010090058400000880100000006b10012a0004980122a008100600d9024e40348028910a8000f4200000100020d60801480050c0168929a8048b0402900c3100009000001898803010458383af14e88067001a00a2d167000000001a0000000000002400130000110018220008a08012058100000000000000000006ac05200002191010a8864da1041d03400010b30000005200000000000040000200000000000000002000000000000000610602022422a41000922a4e141064300840020c0002041112000240400004010915200118004500a91008a2000400800554110008c172d88060831611928410500000814441000a08062000000044044420020a8980008488800740000002200000faff19001204914000288880b62000c0921400d8095008000830341846002036000c000100a0000480007420000000040000000c8100103430000408040001080000080000000010000003ba00403804200120012000080000010080000d08801600000100000000011040000004040000000000006d70f920ff6a218820584002e951802001091981030202010000004a1040040800000020000200009000002000006d80040866020962c2e424613a29808a6910488480040010010402000020000400000000020260000008000800000000000000000000a884420187880000c64287300004000c410014c1000021c8a047100100001020010004301008000e000020100060000000000000000000000000000000010000000000000000000000000000000000000000001031240041801002400904422488400180000000041000100019008000420028108494003f8213c7f142a1348001100182111118810c303018a000002008000000404244001121f17f826e842000200000040080000204488000c0000000004000000010800200000000000000000000040000000000250010008040121280880000010030400800000000b8c0000004000040,0x8010000410001000002000001800080000c00000000082000220000000004000000010000010008000200000002000801100000000070200000000000080000000003000000004000100000000400800000200010f1e0000ffff8000007fee7fff000800000000040000012000010000000001800000000000000000000000100000800800000000400000000040000200000000000e000000000000400000000000020000000000a50000000010000000000000008000001000000000000000000000000000000100000000004000000008000000000000000000000000040000000000800000000000000000000000000030000000100000000040000000000000000030000000000000004000000000000000000200000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000c00000000000000000000000030000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000040000000000000000000000000000000018000000000000003000000000000000000000000400000000000000000000000000000006000000000000000000000000000600000c00000800200000000000008000000000000000000000010000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000,0x231289e48603830080240a6e4f8021c4015c20528301fe8ddbe8ff4d4afe7cff73a41f6117fdaafbffadadfebefffeff7dfdf8fb6f470210280400a00000054d0268d4000000000000000c000209008000000050108100000000400400dfff7fff0000000002000000000050008000c000000080000001efffdfffe00010100020a80b00000002040010028041040a000001009400000001000082c0001080c0000400000c0021804702004075eff3fcffffff5f37f59f72c37cdffbbe91af701fbfffffffd9b1e40dd62c0173b3fb70b3a1f7ebbc04578695501ffffe2eb410fac9a03de77501084a77ec01e6407c3d4b6699beff3ffffbbfc1efbf7fe9000137cb704692144d84d4001fc6ed8f72810fa0042382383390c52740efa1e00101efa08c20ee007ffd6a07a0041db83a22c89a340347b03c24d4506e8f0021121ffb5083a80004ba3422a028189400d9024e40741028910a8100fcb00000108021d6588d400076cc16c9f9ec048b2c8e820c390000900000d8faec42587f9f0fffbfea88e4011b3123f1e6f2e00010df214c0701ffffad0f580010d33980b6987dc1b1761c0bb51c80e3a00042160ffeae85a0000259d210f89ecda1851d03410814b3a01001da0000000010004f53b0001f7edfffa0c5d70087700000000017616e23cdb7babc800f93ee5dfc47fc1feb503b00017a6c3a5ed03ae601dbc9c107d5280d0003c51b2d100eb0028518600554100008c272d8848ac21f5906e008d00fff0106d0027a7f5f24a687fff00504392c0aa9a22084ba905fe406004a2a0397fafffc001266ff7de3facbf3f6f05de79a1400d80950080018003521464a007650c0000500a000d6d0b1fd00828859168603fffdd524fc04308514acc632c73b81d4be1bbb8bd910345fffba04483d703041a005220918922481c8c7081d88c016b86403000180681998543e688644018203009bfbed70f920fffe77c8e27c6607ed5baf0005c93debcfbbcb41be068ddedc4347cd71508620000200009000002000007e000408e84b0f7383f42561ba2e008af9d6dccea03e9e9801060a2202b00ffce999464dd3878009449aa0994026b0f67347d1d81427edc5674187882468f76287f000860c9c490a7cd120c063c8a04716431004302587a044fc1a29208e80ae38700060022411d8000dcbe48d9fc0d7b3dfeb3e003437eeffe0c0ac70222e0a9140000000000000001f7d2554c00010425129344db79d4481ec312421e7980e80083f75e0e06bbb7ed8863f5aff8213c3ff67f3bd8b93f887f3ffdd9eb97c00309ce49a08e72cc19883fef7fff67dfff17f826faeb76820e34217808bce2ff649ac780202063008d441280cbaa84351042880eff3d18f7f1e459fe9d0000025001000804012128080000001003040080000000240c000000490005f,0xc0040002181018000010000010000c000080000000000000000000000000000000000000280000000000000000000000000000000000000000000000008182000000230000000480010e020000500a40020220010060c001ffff800023200080000109000001020490700120000fff3ffe10010100001010002000000404001184048008e100800040c80044824381e207000020000e001c52004c07ffef7f3ffffa0200c0000c00a00882200a100c0300000000000000001c0000000022000000000000000000018200020000400004000e000000800008000000000000010800001000000040028000000000000000000020000000000000040040000002000000000021800000010000001000000000060000000380000000200000020000000c00000000000000000300000001180000010000000180000000001000000000000002000000010000000002000000000000800000000000000000000000000000000800000100000000000000001000000000000000000000b00400008000000000034000029000010000100000020000000000000003080000003808000020000001c000000000008000000000000000800000040800000000000000200000000000000000000000000000000204000000000000002400000001000000000000120000001000000022001800200000000c4000000500000000400006000800000018000004800000020000008000000100000500000860210000f8049100000084c101000400004000000004404200020000080000000000000000000000000000010080800000000000000002000000000000200000000030021800002000000c0000000000000000002000000000000000000000003000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000180800016008000400000000001a0000000000000000000100000000000000000000000000061000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102000000000000000000000000000000000000000000000000018200000000001200000000000000000000001000000000000000000000c000000000040000000000000000000000000000310000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000008000b8000000002f0000,0xf1e000000000000000000000000000000000000678ffc00000000000000001000000000000000000000000000000000000000000000000300b8741df8fe00000000020000800000000000000000000000000000001000000000000000000040220001110000150214000000010001400008108000000000000000011080000000000100000000000002000000000008021000000010800040000038002000000000801080000100000900013840101800000000000004040000100014000000804000000000000000000000840000000000000000000001040800000000000008000008000000000000000021000500020008c000000000000080000200a00000000800009060000000003c420000000000400000000000010000000000000090000708098000000000012800400140000800000000000000001a0000000000000000000000000000000000000200000000000000000000000002040c00000008300000000800000806000000010000005600000000000070000000000000000000000000000000000fe020020e000000000000100a001400641000000000000000100000000000000001000000000000000000000000000000000000000000000000000000000000800000000001000200828800200000004000000000000900000004020500000004000468ffff18001000004000200080a2000080029400d809541bffe800300000040020080000000000000000000000000000000000000483080004302048180c8508080620080000000010000002a8082028002001200804008240880011a0020810010340000000002000214100401004040000000004047ffffffffe48210820180002615180001109180022400005000000000040000080000000001200109000002003ffa400040060000000024020211208008800104884800400300104060000200000142080902018000020400000040000000000000000008810d2131d800890ca164b300004002c0001008000002140200300010000002011000c301118056e00102010006000000027fff0200900001020000000000000000000000000000000000002000280000003fff092fc0140001002440f05c00002000900c848001044900000198a9b07c640a9379c14a53f8213c3f042a13480011001821101180108003018a000000008000000404244001121f17f826e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000,0xffeffffbffffffffffdffffff7ffffffffbfffffffff7dfffddfffffffffbfffffffefffc7efff7fffdfffffffdfff7feefffffffff8fdfffffffffffffefffffffffffffffffffffffffdffffa7fdfffffffffff0fffffe01ffffffde2011ffffffffffffffffff887fffdffff100ffffeffe7fffffef00006ffffffbffefffdffff7ffffff7fffff7ffffc7d478bffffffffdffff7ffeefffff378401e00ffffffffff77fff7ff7bffffff80100c07ffffffbfdd7ffeefffffeafdebfffffffefffebffff7ef7fffffffffffffffffef7ffffffffffefffffffffffffdfbfffffffff77defffffffef7fffbfffffc7ffdfefffffff6fef7ffffefffff6fffecfbfefffeffffffffffffbfbbfffeffffbffffff7fffffffffffffffffffffff7bfffffffffffffffffffffffbf7ffffffffffffffffffffffffffffffffffffdefffefffffff7fbffffffffffff7ffffdffdffffffff7ffff6fdfffffffffdfbdffffffffffbffffffffffffeffffffffffffff6ffffff7f77fbffffffffed7ffbfffbffff7feffffffffffffffe5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbfbfffffff7edfffffff7fffff7fdfffffffeffffffadffffffffffffbffffffffffbffffffffffffffffffffffffffdffdfdf7ffffffffffeff5efebff9befffffffffffffffeffffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffdfffffbfffff7ffff7ffffffffffefffffffdf7ffdfffffffbffefffffffff6fffffffffffaffffffffffffff0500e7ffefbfffbfffdfff7f5dffff7ffdebff27f6aff7fff7ffceffffffffdffffffffffffffffffffffffffffffffffffffffb7efffffbcffffff7fbfffff7fffff7ffffffffeffffffd57ffffd7ffdffedfffffffffffffffff7ffff7fffffdfffffffffffffffefffffffffbfbffffffffffff928f06df01b7def7dfe7fffd9eae7ffffef6e7fffdfffffeffffffffffbffffffffffffffffdffff6fffffdfffffdbfffbff97fffffffdbfdfdeedf7ff77ffefb77b7ffbffeffefbfdffffdfffffffffffffffffffffffffffffffffffffffffffffffff77ffbdfefa7fffff3dfdfccffffbfff3ffffff7fffffdebfdffcfffeffffffdffefffbcfeff7fff1ffffdfefff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefefdbffbfffeffdbff6fbb7fffffffeffffffffffffffffffe6ff7fffbdffd7ef7bebffc07dec3c0fbd5ecb7ffeeffe7deefee7fef7ffcfe75ffffffff7ffffffbfbdbbffeede0e807d91ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f7fffffffdfffef,0x1cf9761d61ec64ff7febf591a87fd23bfe63dfad7cfe8372263700b2b501c3008c5bf09ef812558400725201412001809302070490bfffefd7fbff5fff7f78b2fd9708fffffffb7ffef1f3fffdfef73ffdfddfaeef003ffffe003ffbfddfee0000fef6fffffcfdfb1f8002afff7eff0001ffffeefffffe1fff90001fffebffee7b537cf71efffdfbbfa7fd38beb874000000ff6bfff9fdf3ad7f35bfbfe1ff000001fdffbbffda7f9ce57d9f8feff3f8000000a0c88a608c20832004414c508fe040000000264e1a7029d1fe8c0c048a4c500814437ba8716aafe00001d14ee705364fc2988abef5358813fe19bf83c2b499564100c01004403a10008016fdfec0348fa15c6bb27b2affe03942708d7ee059fbdc7d844c6f3ad89f105e1dfefe105373df11ff800295f85cfae247c4c53765cafcb04fc2532baf9170efdeede004af7855fdfb450edd5fd7e769ff26fdb1bf0b6fd76ef57eff030fffffef7fc229a772b7ff8932e9360613fb74d3716df3c6ffff6ffff82704134da38060700040157618bee4cd4c0e180d1fefef20dcb3f8fe000052f0a4f7ef2cc6474167821e4c89e2344ae37f1c5f7fbde9f00151725f7ffda60be70761325e7ae2f89ef7eb4c5feffe21ffffffffefff80ac4dfbe08520005f3a28db788ffffefff0089e91d0284845436ff06c119003a003c014afc4f3be8593c0a12fc519be24303ef02ad7f2e7fc3ae252eff14dfd7ae71ffaabeefff73a8d2777151ce8a6011b662ff0007a382cfd0100a09b5978000bbbb9c6d1f55655df7b416da01bf9ffb1d5f800000002ff6d5900821c05340c090da218656bff27d6abe40007cfc9c6b9b1df89a733fffaff5fff292f4e02df7d77a6e979fc000228d303cbcf5aa343314830c4780b41e4447426efcba00045f397c28bcfbe5ff2d9f6652d537e2618f5e2673ee8079bfcfffe5f97c626ab818779bbfe7dfcff600000000000000188371d8399f812a450dfea36c214100434ba41f9722123bcb8320eaf79dfffedffef6fffffdffc00007f7bf709b4708c3c0bda9e45d05f75062923315fc16147eef9f1ddfd4ff003024639220c601ef69b255f66bbd94f098cb82e27ebd8122a08ac6077d3070089300fbf79f343b6f4832edf3f9c375fb8e9bceffbcfda685fb303e4c6da117f41c78fff9ffddbee000002141272602f084c2014c0fdcbc811001f3f538fddd1f56ebdfffd7ffffffc00000002aa3e7defbdaad0ca284860bb76130693de0823616ff7c000041810040000610000007dec3800980c42746c07780c0022614683cecf631b65f718d33e677c0108000982000e807d90514897df1cbde87f7431d009b653873dfdf9cff72bbed7f34557bcaefbd77f100c2e7080e1ba60162fffffdaffefff7fbfeded7f77fffffeffcfbff7ffff7ffd87bbfffffb60ffb0,0x15000000010900100000c58400ec00000000000400100000000000000000000002fd7fbff5fff7e78b2fd9708fffffffb7ffef1f1fff8a635033dcddfaaa0003ffe000033fadc00000000fef6f6fffc6dfb6000028bff00000001e99400a4ffeee00000001ff80047ee5b5374f71e3e153a9f0620030000000000007f00df21f1e224420800000000000000bdfe1034c0221800000070000000000000000000000c200000000048000000000000000000024000000000000008401000000003802000000000000002800000000000088ee500000000000000000000000000000000403800000000280000000a000c000000000000000000082800002240500000000000000046050486001000000000000010a00412600500c00000000010050010012281102296000000812005088a000200000000000000941104010e900000241d01045518000000010040340000000000000210108040210000020f2380000000020500000000000000401004a0080000000004000f00100000000000004004008700004400000000048082140040250000181c000000004014004da00080000000125ae0200ef56b0000029000800f8b800000000008a000000000102a00886000690812000000000000000000000000000003a003c00085003000000000000000000024303ef00082006000000000000000017ae71ff000000000000001631400000000086400000002200000000020004000000902a00000015251c760000c8000a11c0000000000000228000000000000340c010c200000021d0280000000034808c0000000000100104200000000074602502d17800000000000004102418618000020001000280800c400202267400000000192c28a01304192c00000000000000060a00010400383b800000111820009818318092c100000000000000000000000140000887000a000d000000000000000000060100001a0000002803000000162244013988800000040001700a000000000001000000c04000000000b0040040008c01c000000000000080000000020080000200880020000100200480000000000003511010000000a0110f201b600000088108c02002029946fb3c04000011001600000002900c1024a87f00000000000000020000a00440000005003001000000811001011d42880459002d541c000000000000a00000000000000000000000000000000000000000000041810040000610000007dec380000000220240028040000010200c0000000000000002004000108000982000e807d900000000c089880274410800004000300000000000000000000000008000001100c2e7080e1ba60162fffffc0000000048000000000000000000000f7f5df7ffc01383f773a00e480,0x0,0x0,0x0,0x0],
[0xe31689e69e139b0080340a6e5f802dc401dc205283009fd5dba8ff5d8afc7cff7fc41f6ac0f50abbffad0dfe06fffefb3d05f8fb6f47022f53c23746357c2800200000dde328b050840080a0c066100021000002080002000003100400400803816280f400206800000020a00000090400c99591a50000000491c59ff00446cc1a5144a0162c11b8181e2c38bf478be207011e048f08e300654635f8401e80c00006a8f804249020841a9ac00e100c070000115ff889317f33781c43f8592fd0ce19c9e76d99f703ed976a4b7e4bcb4953bd97cbe4139e24b5705ddcee3fc7d1f2fe333e8f7c8ee74a77f819e66cf97c4ffc3dfef63f93dbfcb84f7d7fa9a8a338cfbbf03d04cfcf150b07df51197fadd4a43a4fdf43179a5779620ff70416c6fe180ec1f81317217cb4261b6ddde1d0ca1c650918b5a51c05a28fd822d614026bfbd52e1f8aff8726bac81de62cd9da1fdab58f989b0aee17ffe07798db04bcd7fda178341ff91eebe9afa43bfda2b164bd46c7bb0a9f98fe02e718fdebbbe057ebed760cbb8b27fbffe3a0662f9c31f65d7fffff2e691634a793607537cc6aafa6f6d717bd6525c6833c9f3b1ffeafad25204db9c6d1ffdf7dbd5afd574eb56bbfe320b5de159e8bfe5ccbfe7c8ab927877b93bcabfaa871ff6d4efffff061f6f81b3fa2bc900893ec3217a063c70be5a239a24275659e9032c44024303ef115f361701c4766e91008a2016ae71f755c111008c772d84f5cc7489326086c58269a9af6e12ac8f1b60260a4e9cda3f4780a4b53d1c764b8e4bfc0e13caa3490000002db2b20f7f122c348f40f37ec20a6980f4d568181a4212b600bd04e6121368348106b04a11004e6467e403d378247214808081a411e6187380405200011002a0000c401306242000003127913dbcc01b043dae01008254005000060ed0898f00201010000019383106b8103200da0000800000001020000012200fe334008f0c8eef8e018078091018e220000e0b04a19f44c00060000200003e625d506803001206d0320175ce31fe2dfb40650b8250c27fde20060034058106668501fefc3fffe4012880c020646620e1f02390c280207205802014e04f0c40000ea255101364286c293507201b7f05f57a811858a807c29c06c8290ca8001b0013e0002800b400103e8a60d484000040e8000f2801b0047400ec15cc3801518201811703e31d0a05c6db462d95e0051073127ff4b0c400767097f1b3f8c4000c0000001a4100c90001000041810040800e10000007dac380781000eb036412804c81017cba4e65100a8880062042004000108000902000e807990c420003e0cdfc4265510b2044ed70384840000624000000010800208000001100c2c7080e12a60162ffffbe5001408840212138088800001003040a7c59e38a0007c3d773350ec00,0x1ce9761961ec64ff7fcbf591a07fd23bfe23dfad7cfe2022241700a225008300801be094050255440052520149000100820a070490b8fdc080210819c80250b2c5970c2210d7012f7a7000483400200580084380900014700004207a80004000009076033fdc84fb1870000c7f7100c10020006000ffee100068000008080102410030030803040127010180400000000000015040001ce20031820000000000008000071010404208e041000000100000180ea00436ce80c087e2bc0384d02b30e6361892660868106810b4803434b22c4068341b6860d34a8fa22311c038260d014cc130833018358807e619930683b003420108c00424030230828056555cc730040fc27b3010e8f4f820aee680122b51c1b020bc6861a8069df008f1e83901e3f138076ce8de804bd0e092021e2734e09af687425a42fa1870278d09ab3d94042ad1e0710078d944372219d326050025486045609511e8001f886724f34328005e87cba006e11416501a04005d0c9342b93844f56067017508e302140411a8141288b244744800001c4e81c061cc0802000000d0966043406c9a82c010110040092820028a003934430004000150525a1f30062926000002422002a8900280001cc60021e2606400000001832502c0688468411004530800000000000f9e0105e4c05d414ff76c1185e8439808f4025c821c3d828a616a0d093f93c8c006ea049e07e3b89916eb0749fe1018008aa1e8eff7388d27308318236c016302a0d96520081a5531060994171b163218098705b40424181b470b003f068315c26fff050024c44d080e883c97016048119b1965e03221562e53ced40fc027b18c1ec918a3e380f95c6ffb0189811fc2807c381637f3f36038e10a0807c3f003ff06f401e4f403fe0018083810004584a00433de0098041fe077c02e3aff780012f70001d0f00e800bfe001cef043ef043c201cc90020000120800000095de0040a6b00d1600071fe0f06646fc019dfee2020fb5e00313e6d1f80f4a013c09d808f06742004012741be0011c6011000bd88e45d25150000db713483b87ee80930dc000100001bfec47f3fdf98889f0002106a3d7d858dfa1e1eeb1fb073bbdfe10500efe09bd780d0ca305f200000000570610355f00c03c83794f157efe034601f7f57160bfcca41719f2b7bfff7bf17fff0d3fa07e90bfb13e81387fc0041f01428f80c0254ea38003880401ffaee8ced800a071aff800f680a4c073bffe1079ffda5befe04fffe6ff7b038de9d7ee1a2bff40004000083c5ec14000ae065126eee000520880e75157c21df10be8f7a895ba82e8d6000004013bdfffc070003bc102e24dfbb108f83b783bfe0dbffe02766f7ff8256e3e3eef1093077e12d01ea88000041affe25770996dcc5f477f7ffaffcfbf502000031d4100020008000080,0x1400000000000100100000000000002080000000000003000000000300000000000000418c00000000000180040000c000a00008100000080c00a0001942020e1c98f000043805da0118000000000c0000000000000118000000001000200000000000000000000002000000000140000000080000000000000000000200000b100000000000000000000000005000000000952000000000000000400000003400000000001000400000001000000000000800000000000800000000000000000010000000000000000000000000040000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000e00000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000002480000041000000000000000100000000000000001000000000000000000000000000000000000000000000000000000140000800000000001000000020800200000000000000000000000000000000000000000000000b0ad0000100000400020000080000000021000880850080000003000000000000000000000000000000000000000000000000004810000043000000804000000000b000000000025c7effca8000020002001200000000000000000000000000000010af07ff40000000000000018305e3367fdffffe870dffffe48210000180002211100000108180002000000000000000000000000077095fec000000001188dfe1f8000040020000000004000200008008800104084800000000104020000200000000000000000000000000000000000000000000000000800400105800000000001300004000c00000080000000400082000000000020000004000008080c000000000040000000000000000000000000000040000000000000000000004000000000000000000000001000000000001000000000400000000100000000000010000009000000400020010414003c820343f042a010000110000211000800080020180000000008000000000240001001c179820e000000000000000000000000000000000000010000000000000004000000000000000000000000000000000000000000000020000000000400000000000140000000000000000000,0x1ce9761161ec64ff7fcbf590a07fd23bfe23dfad7cfe400000000000000100000000400400080000000040011000000000100000000000008021c801080050b2dd97082210d4022f7af00020c00005305c3000044000080000040d8bdda01180000080ad5c201000000000049000000101077c0efe8fee100068000003e388c04000102400c06d410021f000000000000000800be54100028c280000000000000083410033db42561a05651f8e100c0700000080c84a208c20822004414c508fe040000000264e1a5029d1fe8c0c048a4c500814437ba8716aafe000011142a304320702488aaaf5250813de19bf03c0a499064000000804403a10000006fdfec0248fa90c69a27922bfa0390230897c601872547d80044c0ac802105c1dfefe105373de11ff800295f05cfae247c4c53765cafcb04f82532baf9170efdeede000ae3845bd524542cd5f95c720fd24e4b1b7030b134c647aec020ffaefaf7bc029277215bd8932e8000013515493706040000ffc4dffe02605120da1806070024011661014a4c8040c180d1fcbed20dcb3a0de000052e0a4e7ef2c46464167821e4c89c2344ae37f1c5e7fbde9f00141721e4fd12421a30661325a42e2780c830b485fef4a21ebfc74fbaf37802c48f1208120001a2a2888000ffbfcec00009891d40048050366d060110803a003c014af84f33e859340212fc519be24303ef028d730e5dc226052cdf10cb952e71af2836e6dd630800123150cc4a2001b662ff00072282cfd0100a09b5978000b0aa8c6d0f04251866204688019f06f919578200000027e2c1900000004340c090c020001cbff27d2a7c1c005cb48c69930d789a5301572824be0282d4000df3c73a6a978bc000228d303cbcf5aa343314830c4780041e4447426ca080000457296020b41bc07e0d8b6612d137e0400f402043e0806810c000a13940420aa0087018ba04c9802000000000000000088371d839948122450568826c200000000900169402123b8a0320a877895fee5f1cb6f7bbfdffe5f805e4b6601b4308c3c00821c45800e44062922315e812167caf935d5f14c7003164639222c701cf6bb255f66bb194f098cb82e274a00120a988070169202009c000f2779016026f4822ed038003051b089a46c8a80da4853830284d61b313501078ff8960d4840007042000072400e004c0004c078c0800000002e10005911d42cbc7fcc77f7fffc00e002c0a83e38e525aa964a8048608b40134e914c0067116673400a0719900401257100a500796c3800980c42746c07780c0022614683cccf631a65f718d33c677c0108000902000e8079905048901f1cb4281d641180090651872cadb0c1f22292d4b141540cae91d357000c224000e11260160fc3179a2e2be57bbdcdc87773494a56000000502a2840000703cac8ea0013a0,0x12000000000001000000000180000070000400000000028000000002c00000000000004180018c2020000000044000c034900000150170d80400a80444c80900001bf000062300000400001841002a00005e0000000134f7100c0002000000130000000000180080001220002205300130002870001884100000000006150103000e00007b7b8401e80c00004140700001001400000c00000100004181e0e17348e42c22ccbf98e9182701bbffebfffc181e025c4200062b1f2702221e5e33c00538694101ffffc08b040684900152001000800604c0124004c05030608986c2e25e037806cbe3b6000000703004682100504c0001b82ac8602030b00002202382000842600e181e0000163a084204e007ffc600f800011803a220890300207207800d410660f0001121f904082800000223000002008900000000000400000000001000890000000800100508c0000260c0040d0440000288c0000080000000000c062e402483a1c0c5dab021880000130012080f2e02000c7214c0701ffff881f401000c2b8819498710120643802b50c00e3a10002160ff8028001000000d0405018000000000000000000a00001881000000010000f53a008076adffba081d60001700002000017006023c5939818800f01c645e8439c1fe3007800807860baccd038840193c8c106c0008c0003809904000600020018000000801000000000008a40134804e008800fff09129002707519002284fbb08010190c0000200000300018a0020008000000b000e40100226260c350400340d008270810000800000800100000210040004000c00000000000904001890000004002000038311100ec000004000c04000600010480031100100030100000040005700000800400000000200000000000000000010af07ff400000800002c0018305eb367fdffff800007fffe04014040240001201b0f00004024000280800000000404080211800000020000000000000000000000120100002049061101100000800e000090c200c600001e082002080202b00fb86010400cd005820804122011002000463041c00014044040000104000000300001f08000000000004880000000000000001003714f00000000000a0000800000c0000709f2b7bff8003c80008816800003504b3e041003441c2000007020a0000040000000000000001f4c014480040000012030459305000140100001a2800c80002050000000005680060108408202401e0140180003e00003cfc00e0078020000019800430c03800200842000e00200008601008200004000118000000d70010878000000200c800000000200000100000000000004000080000020000040000010000000200800800000000000000041001d4000000000500000,0x2000000000000000000020e1c0000000000000000000000000000000001b187000000000000000000020000000000000000000080000000000000000000020000c30be478be207010000000004000100000000000000000000000000000000601800000000000000004022000110000015021400000001000140000810800000000000000000108000000000010000000000000200000000000802100000001080004000003800200000000080108000010000090001304010080000000000000404000010000400000080000000000000000000000084000000000000000000000004080000000000000000000000000000000000002100010000000840000000000000800002002000000008000090200000000020420000000000400000000000010000000000000090000008098000000000012800400040000800000000000000001a0000000000000000000000000000000000000000000000000000000000000002040400000008300000000800000802000000010000005200000000000040000000000000000000000000000000000000200206000000000000100a00140064100000000000000010000000000000000100000000000000000000000000000000000000000000000000000000000080000000000100000000000000000000400000000000010000000000050000000000000000001800000000000000000022000000000000500000000008000000000000200000000000000000000000000000000000000000000000000000000000000000000b000000000025c7effe000000080000000000000000000000000000080000000000000000000001000000000000000000000000000007fffe000000000000004040800000000000000000000000000000000000000000000000000000000000001fa40000006000000002000000100000000000000000000000000000000000000000000000000000000000000000c0000000000000a1fb8000000000000000020002000000000000000000000001000000000000000000000000001000002000000000000000000000003000000000000000000000000000000000000000000000000000000000000000f010040040000000000c04c0000000000040000000001000001000000180000801800000000002000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xe31689ee9e139b0080340a6f5f802dc401dc205283009eafffffffef6ffefffff3a7bff538f7ffbfffffffffc7ffffffffc3ffffffffffd0281cc0a0c281874f1a79b3000c034480010e5e583b59bac53e4e3b710f1fd440fffbc044225fae7fff05690003df8304e78ffd6a208eff3efe1003d1004011efff97ffe004143031a5ee8b48ef10820640d8024700b8741fffff40a4108e1a1d52904847bfe17f3fff7c1200cc002d88a59a822071efe3f8ffffe3712081dd30dd5156b232a22d0014242558005830258a120e0111422924b18e1228908444880140002202e61d1c9380f8e89775510ada97a020c240303b5862f12793d1d23b8a45a3c1c499020136d87002f18658801d404c4451cd70822ce78581809fdbb16101fdce208201018cac0800a00040990a0a23041c380b18c00a0503429055a440406884102000086f102b3a4025981d32a00a300f02db074e457cf06cb19b8000f4200000100023d60859ca4270c5179d2fa81e8b045b9e9f73b00090000019982df016458383a01cec92efe35a77fad167000010101802000000000025141b08101189b82a000ce091122dc900108000008040000006bc55e090225b0e1ca886cda3a53dabf10894b30010005200000000000040821706d83c0004415405778e00000100000e670e00fa2462e419219e28b2f41f60288850530c41320c8d12000262414b07000f17289b1a235d8ea93208f3469538e00d74d18229cf7fff9c60b3281dfb649150084184c541002e0a4f6480000054554720230eadaa2885cb914744048002200000faff3d80d3c495c51c2b8a90f632d5d8b63400d82d5008001834b71866822876400f800559a40fc79039f520828800040000201cc504d034308004086400831980100a0188098935c7efffba80483824b84128012048080000816097001d8b801628b40f80090860119e441208dc745f3367fdffffed70f8007f7b318820584603ed518629058919a5530356631c000a4a9041166920a88d6a010a0800908158adfe006fa09488de02c962c2e735e33e7bf19a6910488ca004001011040220002000040809000002036101400880884200202000061010a1fbac84624987c82004c663b73048860c9e490814c102c473c8acc7d60ff00cb020010044b81008080e8000f0500769f2b7bff800005932042960892022f031832c7caa40cac1ea0cc0c72b53000000000401fc0008712400c1c312525069843a24887035842002b20c1062198cbb04a0c06212785084fe52bf8211c7f962b13589011c81a1151718b15c31309ce500002008635400506754e4dd29f17f866fa6310da023802640882c4e06f8a8e0d302261b054821022a1881a6192604a840e1038f541cd58147d0000065c1d016c040333e8e8c10618deb7ddf5800408302b8c0010004af005f,0xe31689e69e139b0080340a6e5f802dc401dc20528301fe8ddbe8ff4d5aff7cff73bc5f613ffdaafbffadadfebefffeff7dfdf8fb6f4702102c0400b80081874d0268f70000000480010e2e0702590fc00203a0511ffe0000ffff8004227ffffffe010f0000030204e7fffd70008ffffffe100191000011effffffe6004141011a6bc8b08e100820440d802c741fffffdf8fe00b4000e021d5280ca47fffffffffffa0200cc002d80e71a826071fffffffbe7fd1f15f512631f7c8849a833af700e9bdaa7ff91a1458fd62e0173f3db55832ff7cbac84160e95501fddfe2ca518fac9b035e5644102ca676c01a6407c044b44b9beff3f7fcb3dc5ce7f7fe00200098b605c33944d84d50013c2fd0b628113a604230263b390c527602fa16201006b0c8c20ee003f656a05a30509b0313ac89a35014db02dac94500e8b10211217da5084aa0204b2e522a02818960059024c40949028910281006cd0000010801c9458854800568916c9f9ec048a2c86920c390000000007d0f348f25c7f9f8ed7b7aa8927411303b3f1e7f2e01010c5234c0701ffffad0b5b0810d33138be987de1b37615cbb51c80e3a08042160ffcaa89a0800251e618f89ec5a1851505610814b2a010018c0000000010003f51b2041f56dfffa0c5d32487700001000ff1416c2d1fb7babc900e83e47f085c98276b502b0c414a6c275ed03ae640d8cfc009d528051800c517ad100eb2008500e00554110008c772d88ceae31f51fe0499d007be84c7d302deff5664a687ffa44546392e0aa88a2084be925ae406004e2a07ffffffc10092e6ff7de3facbf394e25de79a94008829541bffe0303739464e201658cc000500a00056d0b07c20828859168603dfedd72c3c3430a55cbcceb7cd3b87ffbe1abb8bd910301ffdba0c6835543041a00d26099ad2ac81d9e70a1598c117f96ef37ff5a06838d9547e788644018000001ffffffff9ff81fe77c8e27c6606ad1bab2015c93debeffbcb45be068ddedc4347cdf157f6b5fed200109000002003efd98084089e4b8f73c1f42561aa2da08af9d6dccea03e9eb811060e2202b00ffcfdb9c6ddf39ee10964daa09944e6b0f67347d1d814076dd5f7539f882cf8fd76cdf040860cbc490b7cd120c062c8a047165313757f2597a04cfc0b3925ee80be38700060000001ffffddebed8d9fd0f7b3dfeb1f023437eeffe0c0ac70222e0e9de2000280000003ff67aff955018210425507319fb79f4489ecf96c21f7dc9e90080ffffbe7effba7ff1effffff8211c7f767f3bd8b93f887f0fbdd9eb96c31309ce49a08e72cc19883fef3fff67dfff17f826eaeb76820e34217808bce23f649ac38c202063008d441280cbaa84351042880eff3d18b7f1e459fe9f00000250010008040121280880000010030400800008002f8c4000004bf005f,0x1ce9761961ec64ff7fcbf591a07fd23bfe23dfad7cfe002a245700a2650283008023a0913802f5040052b200c1000104c2c2070490b8fdd0280400a00081874d0268b30000000480010e0e000719cafcc2322055471e0001fff88c01239fa67c7e11090900039204ff8fdd4400fef63afe166a6e5b0011fffb063a6007fbb811a4ac8b08e1c1eac560e1d34fbeb8741df8fe80eb20d60c1d9bb97dbfbfe17f3fff794201ebcb3fdd21e57dbfffefe3f8fbe7e0a0c80a60810c8320044126508fe040000000264e1c3229d5fe8d0c04878c42081443fc28596aafe00001d1486f0536cfc218827110b58813fe19bf83c2b499c64101c04004004790008016d7fec834c5b140ebb27b2affe03902708556f05bdd9c2dc4cc6f3ad89f10181afb78104773df11ff8002875859ed8262c40d3767cafce84ac2eb2acd1060dd68ede0042e5c50f7754588dd5fd7e769ff2669e0bb8a71676ef55ae2024baae7ef7fde28a73283ffc932e9360611ebe453314efbc6fdf04c7fff27041918a78060700040153709fb44c4dc0e180d1bfff020ceb3f8fe000053b0a9ff782cc70b4967865e5b0960e84ab3da1c5fe7e1e9f001513acbffb246096f0761b24ca502dcb10a944c5ffd6e257ff0747fefffb0ac555ff89120044f5429579e8f96f7edffe89e99d8204845436ff06c1180001c0020143ac5c7ff859bc0a12fc53bbe480700082a5df28ffc3ae052eff15dfc8500e00aabeefff7388d2690213ce0a6d917932ff0007c192efd878ac0ff9d7b0602fc1bc6f1f4ac0e389b4773601f5ee3f5dfffff4fff00d7ff190c9f3ca70bf08803dfd867ede2a57ffff7ffe497f40eb9bfdf89fe37efbcff5fff6b38b800afd2e83ff9ffffc7e6eebe019e79e3fbf3dbffecffd6f77f3aeedfcd982fe000edfa6d2001fecfbe6d1ffff7ffdffeffff9f52f76faffc7406fffffeee7cefb65e7ce7c681cfffffe0007ffffe0000d9fe2bffbf778e1704700fffffff7efc7dfdffff9fefb1e65ffbfffd788f5ffffe9ddbbfec6772fdf000bfffe88314f08c3c4bfbaf47d0f3f9063dff39f4ffa3f3fff73fe1fd4ff043bfefb7f37df83fdff3e5dfc6f75ffdf9dfaefdff13f81f3bfffe79caeefec9bf7805feef0dfe48ffa33e77ef72757f9bd66b900c2fbffffeeffe85ffffdfd6ff3efdb0700ffffe07ffe37fff5feff5ffb8afb5c4affcffebe3dff7ee8fcfce2bd33fba6ffd2abe3fff8082fabb34fffffffed3cb204872bffe3fbffffe596fe36fffcfbffbe66ffba3fe18ffffbf001187e0febfe5dfda3fd7f8306ff07d831fffffffe7ff9cf3defbfdfef3dff61dfdf17f006e7b5fffd3f7676bd8bbef70bbb3778c7fffffffff3fffffffed7ffdf6fffffeeff3d18b7f1e459fe9d000001affefff7b7feded7f77fffffeffcfbf080a208003be87c088c5ef1b7f,0x15000000010900100000c58400ec00000000000400100000000000000000000002fd7eb3f5f7f7e78b2e59608fff7fdf97ffe71f1fff8a635337dfdcfaee000367e00003e7bdc00000000fef6febffc7dfb0000028b3700000000effc0efe71ee000000001ffbe3cfee595374f31efe7dfa9f26fc30000000000000ff0bff60f1e2ac4e0000000000000001fcfe33ffc2360805241f80000000000000000000000c200000000048000400000000000000124000810000000008401000000003802000000000000002800004000000088ee500000000000080000000000000000000403800000000280000000a000c0000220200000000000c6880082a485000000610900000460d0486001000070080000011a00c12600500c001010000300d001101278110629640c000816005088a0002000140c0400000bcb10c030e920660241f01045518400c000182403400000000220002f170c240612084420f238018000002050000004000000040100ca00800060000150c0f001001f8a00000004084808f000444002380100c80821440407f0048183cc0e00000401460cda00080012000165ae0200ef56b44000bfe008c0f9b85e3fc000048e000000000162a00887080ffb813f00000000000000002200000000003a003c0008d0070008000000005c0108024303ef0008240e00000000004f004017ae71ff00a060000000001631400800000186407000042200680000020094c53040922a000f0015e55d778400fe002b95c644bc7df4f5002380000081f208035fc010d200840029f028008361ec3c808c0001fc0003f107edaae52f8000ffe02d06d5799d0cfe3c7c000ff02c1c659f9b2fbbff86efcf83ffc22e7e7d7c000000003bfc28a073e5db2cf4f96dadfe09ffbffe07177ebfecbf80000ed7fe24399c1ffe7397e3000000000168d2000008046158e01bffc00a020d06210007aac7c799deffff1b067ace817fff7708000117ef6629ee70d00800048601700a0000c2009781f43400e25020c9f001fffe0850c08e01c1c0f804081e03ff309c8103409e0dde2b987ffb8c7920ffce800013107be0037dfffc901680a3118f201b60fa138ff7fbc173f292befeff3c045f7fd79ffe123f4427fff3ffa4f8ff00000078b8126df21c00f7ffcad000070030013e3df7e7f87971bd3fc83d7fb9ffbe1c3ae00801a121e00088888d08000003215de2f87fffe510ac3200004a1dc7e1fff801a690000037dfcb8000c07e227fc007ffc2009c12e01c00e210263ff8c72fc1ff9ff788f3f83fc3e867df0090473cd89fbc03f77fff080a406070051d90691177dffcfa42ef9def9ffe1bf7ffe70abe7bafffe2fffffc856ede81fbfc881603026b4a83f86bcf7ffff3ffc073bfffffb00ffa0,0x15000000010800000000c40000ac00000000000000000000000000000000000002f53d2f746b57c2800380100ddeb2ab25084808180002600000180100a00002b800000118000000000006a00504000680000000280c800000001c88000008e00000000001ff000460c1a014484102c1038180600000000000000001e000a01e10020400000000000000000a9f8002480201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000100000088000000000000000000100000000480000004110100051000000000000020000000000000000000000001000000032200000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000c80000000000000180000027460000000900000038b000000000000000000000000000000600000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800050000000000000000400000000000000000000000000000000000090840000000000000011044d51800040002195040480000000000000000001000002000000120004000800000080010020000000000000000006e90221200000206020041540100c000040000000200c4403802880078026400007c00c60020000000000100c280061e55320103841a800002083fe06065c00100000000440de20091c100180000000000000000850000000000118c000030008000806210000800700008403d70000788800000000000000032262201188000800000001100000000000848000000020000000100010040000000e00800000000000000000000001400c00060000001800000000000000020002400210101000000000008f201900320000d0b8c070200201000000000200c18016000c0004800c00000000000000080000400000000000000000000030010a315060583001884000190991e04000000000000000000088888000000000000022a80000000000000000000003400000000000000002480000000000206e00000000000000000000e0002001c8002900000070801180000060060000100024980098022000000000000000051c90490010c6dc0840211c0d8000010066c3081c0280000017ce800100980040000000000269420148220a7d5967ce0003834371000e400,0x100000000000080000800002000000000000000000000080000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000004000000000000000000000000000000000000000000000000000000000000000000000000800000020000000000000000000001800000000000000000000140000000000000000000000000000000000000000000000000000000000200000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000100000000000000800000000000080008000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000100000000000000001000080000000000000020000000000000000000000000800000000000100004400000000000000000,0x0],
[0x800100184080600000c00020404030000300000000160080040000050030100003840053f08a0400000800038000004000206008030fdd0ac3dc8b9ea83dffcbbe500221cd74fbef4872543288001040cc1f029a2102d868c20a1801c1814006c9d060203de061b63021b084f02c420b7300000028feeee6b403a600c011173e566bf57f912b79bd7e5514f4130741140fc61285c25d1ff12d94a41b8c07d1050781706f85c6c601000051ff1aec1d8b107c000077fd000ec04018007be003821e0381c230000fe5a001dc601be003cc01240001f8f81f8180c2083840038be8001e881740143a9800007861803048000038f200f806e0003ed80a010605e18c000000fc0ff4000fce0e000afe800002fe3818000bcfa01e007d50000f3e03801e7e038074880c00003e18080001e0f80c01c8404001c80801800079808030100002bf9e0740078fa003f001d93000740057c4060018001e8003f086020f00000005fc7c3c006f41c1e001e80005f8c9843803804e4600001ff1ff7401f701ffc0002fde3e07cfa0106007fdcff03fe0efbe610880007fde87f001fcee81d81da01800ecc000fef01fe89f84740400057fef9fbe039be80e0d003f7402bf1e1dc0200ffee03ee3db503e7800003fdf6787b863c01fe07dfce11ffbd35cd80000007c1e400000c0000024d8058002000001f074080001870028002201c0e040800001f0f0000182003200180170080800070e00000c001a03fbaf7fdd807df000000772d04e0040061c0c00000137e2fa14100e02820c0001c0038060010000000002004fec23c800118000e0400161c4000003c01e0604000001fc40ff4001c0000070000010000000100013e020000201000000001000018200000000400040001080002000018254000000004c00033c0018005000040002000000000100000140102b0001000001c00003e8018000c10001000080040c0001000000000fec0000000071f01e07f060003800000000f80000007e800003000440001c000711888900402fef80fa3fee814300000e10002f11801000007efc0200fdc07c0f804360000000058000001bd0808202800028000780001f60000000000000007dfe000c000003f7c07900e780080e0000078000007dc1003304100000007fee000003fbe00c0000201d0a101c040000000003fff81fc00003efb3d0fe8658001fe000067fc08a00ff001fc01fc1060000000c0fb8000000000c1e4000000003a00000000000c0000000000e000000006c00000026004000000000001ff9800000000005c1d0600006003800200fdfc00f80100bffe018066fe0000000000003fc1f80000000008f878001800810000001f84020180c67ffe100003e081c097ffffd024e780000007f8e00000078700340000422f58f049c65cb78452cf0fad1cff,0xc1148146181398000030000018108c0d20c06118c00086514aa07011808440104884946800310283822101c600a06488710048600447022f5340100611142000001a3bdda128b0400938002080020030403000564106000032d81c000003a21e1200f9a8fc2179e48081e483b08032024847780efc7011019003001253f28a841088408800c448600802a2000008000038028683a2422000ac000000032102018f01c82803a38214210520200001222000e0200ff880207f10380c01f84007c5ce01c0e04c01ff018007e0187e4003c103ec0703e0301e00e070c11c081fc70100fe031e883e8c460801f819e07c995807fc3040f00f9001fc100f406381a0e31807fff03d008fff020f03ff50103ffdd0083e4fff43041e17f80203ff0c1fc67e180fc7f89717207ff40c3f61ffe1d00f1fe018783fa03907e787f863f45c8203ffd4041f8a7f87043fc0dfe06c01f8b7fa831f821e40fe173fc0f691df001c07ffa0303c0ff908e3e00fe173ffa063609c07c71b0b96007e00e000806000600003ed000c0183040e18038000000c0031000023000fe8000080036030006206001e07d01041f0100600100488b0a00fa800000000c6010701003c0000540604034c0300101c00020a8c087fb07c0000038420003e0078001086004002326000fff81a08003fa01001fc3207a423c003ffa07007007f65001d40fc8260313af001ff60e01c0366c01cd03c11e0475f701f0600406702184f400408022018201f208200c000008081820b08a0080801c040b0420253c30080e0e1c0f920e034000090000a0000c100760000f01803e86080181fc11e0181a8a103c00bd00873c100e7501c7c06018000fe7e1ec03d2a03c7280008001ec70ec1c3f0380df800f801fa0203fc0139e600042f4c007b1fc3c801fe42ea003f8027d0000007ffe0009ae80008007c0403fea2006e4100003000234025ff33818204d5000001ffff010ff0007ff8c01e078038039c00001feff0001877e8100007009592c3fe21dd8000016f49840000001c00100800000700000c0625060000f810004000000820043849f0e0001fa0000006003401c1d6e07d003f80007e09ff5e0400000001f8000001000007c000182201061f231e08ff800700f803effc8eb0000003f8010000cbc041ff3ffff8f60d48400187c00000ffc0000000004fc0000000138240fe00837f1803f34070097e03fe004f000007ff1e000007fe007f1a08000001ff84003e00001fa020400007fe001f8001f9000f80fd8c781000001ffffe00603c00000fffa1c01800fe807c000dfc02001f0000ff00000e0099000000003fffffc01e001ff0000ff707000fc0017a0003ffc00000067e39800000fffc00003f60000007db1800001fe807078023f030018006038050870e260822001bac10f0006300,0x36634e8821a42055dec17ff5e1e97052cf0d9ee303fe18a6b50789062f68be63a1032b9000c64d1c1cd67e39c3568b538e01b19f7b880000008200000000000344000000420000010240000040000000000e0f80100002700100027ba20000400000000400000000000400000000001800000400000000000004000000000000000000200000000000000000000000040000000001000000000000000000000c000000000000000208000000000000000a000ff000000f8001c3f23e0000f80210060700907e00000078002180003c003c00383c004060030381022013e000001f00046003c03010779e006003802223f80040070050003e00023003841e010427f800000000300000001c000003c00000000030000000600800007c00000001800010000000280f800000001e0000001020000001c000001800380000022064fc000000000180000040002000000e00080000001060370000c000010a000fc3f800000000300001000070000c00000001007800e000097f800000000780078000fc0000101e000010601c00010070000000000000f0000001007c0000000018000018000002000038000200000007f0000006001f0000080600c0001f80000200101c0000600040400000000180000080000040400000000000000000000fff000020007fc001e7fe00803803d800fc000000083f800000600f000481c04003fe000000e3fc0007e00fc02c0008000fe00007bf881de61000000000032000e051650000180438060c040301106000000604ac0d8008070f0106010081038003a06c4030000d000388041f00e07c008319a1e002600e060146180000000080000300802202181e7f1f0000e00000558408c7fc57e1e00070000408007203c3001e04f40c001ec601da3810000780001c0002000d10c0c005d80ffe00f800006f6503fef50f80081c01403f91807fe7cfa1cc980200000e0d38000007fe0000000001ff800000201000001c607c03e0100007e7880007fff88f6a010c000e220ee77200a0780001e0400000238007f8023ff000400801ff00000f87f000100f00000000003fe00070fff80000700000008000c0001f8000000000000ffffe0000007e07fff800002001f00000040003000000ff000000000000000ffc000000ff34000000000000000000000238001fff0000003e003fb00000007000000f00000c8000000001800080000001a0007ff800000007f8007f80200001fffe00000fc00fffe000c7807ff80003e01ffe0003f047001080a0007fe000000001c007fff0000000000f00008001f000000060003e000000700f000000ffffc00000000000e007fff00000003000fe0000fc000003fdf8000000000f0000007e0000000000000003ffe00000083fdc00001e03f87c1d8000000000000000000000000000,0xc0040002181018000010006010000c000080000000000172201400b2810082008c42809ac002450400520201800001008242060490b0fdef53423746157820002400335da228905085488180017efacfa380000a08002000010b927fa2402a01926a0050000080000800162000700b0e488883f1017011000694e61de00c640818010088202900a0201a0c303c00440000021c44029a2e007384313900010a040100a8f1042090a9adfe9abf8000022002002030180050031c490000082308404208402104000101a280220002404045002e81402080020c0410044420e0c94ea30e79e61440540292a208aa2c04e8401804202100800002040400408000020000180070618350070d61600310684003d066808003478aa22038f90403022048020c204108010100000c030100002118000021000800618800000008100000000c01d41a63b983891a80c320ef871219080a8ce4c4a281063341c104b041101c0000a0c840000904240480220000a1950204f042200019018201b00748a18080050c1d0f6042069a622b20803c0204025054284511001803180000a03908802020222031c08400004201800010010830a861f83c834c4eb30b6104380194f270e0242104fc8c1e838514d9803280060e000000008010006660000403137060070038120480c09c200e0422001800210000600cc00000a58080100440000600080600e31b241ca4a82320c3c4280085006081100185042008603b2005f804910000008cd103008480004000002004f853a80305140c59111107280e09802c00044004800101c08084001061000004032008642040002008361ae030c21834042c04080dc08068240001020e2222c180084000008000020800300020481008050800020b000000000025c3a000188921c0c4fe02780a07408a40c0007f3803e19300e00102c023c1ec02a2cf0041000000502024c54000329a000100380000010000200080082140100040606c7c7c0010f00807881807fff88f6a01100e16238ee77200a00181f8111600e840443818060071b0003002010001d0c0003c20c0084882010040208090000863000042000104c0000020000000a1d800f0007e0861cf9f1801f840fcc0f4129021190037079c080f08600000400c03f03c3801630034c00e00000004080012ae078c00e03f0000210000403001070300100253000393809823f346801b9e0bfe02af018018070187881806008112040e003e008070c23000e09d08838038060460800208e41008048005000180000002000000080000002033201001800002000200000000400080008011040007000fc0000fc06233607000f00700dbd04b1e070f3c03c21801f8003a400061001c310600e80000001c080401e0180000003c0808a214088d83bfa5d5923cc1006834341140a400,0x3f2872f1c6cce7ee390ebb9a66bff3f3d332e7fd7dfe1c80c188ae082c3014bd02040d2000e01020f708787a045fd2216c81f8b12d0000000080000020040803401a8000400000010a10063896010030400000544506027002100800000080460000802900021000048de047b08400100043300eee0000001043000011b3828400a84400008470450820a2000088000c38008281a840c1008c694242002000080e01000821cd03460001640000402000486001c1e00f81bc6190348671cc718fa4600148003e7e1e583bddff9d0e0d8addd01a1cc37fac716befe000030700300410800801860210040c3200d0990008e0f987021311c20c086113000486cd6fc0e0ff81843c20f87296847c078180fc01904611fc08310409c300187c3c4f969c71d18e33e680039ff0fcfeee7fc6c7f76fdefdf0df86772bef99f1effced80001e006000001c0061070403000060200070100011043018400608010c062fc0380f03008c91f272002900400c070200002009904c31a03e1c1e01f0014673207830e030059c982084540d19c37d389ca3a0d2000077e0fce7ff3d47c6e3678fdedd9bc63d4af3ff1c7e7ff9e9c001c0038200c01c003000608600c00601000503004479002120041aa1067f800c78713099800c02600980040bdb7c4c0000f81fc040e007076250f03900818463401cff8ff33f879f48732fc77bbe6c393ef0383f0020006140104c411800c0020a13873a28de70e048010780c0f8001966279000722c6cfd0b0ae6bfdd230000000c0240100080042842300240105e00cff89f031f001e341c180020820120982001000241a6a4d012c00004c13843c318d2985020010480c080621c9044c5040a30983803400eecf713cfdbd3b7e1f03af1fdf8007ffcee39ee00000009e01000200000040510d80034190ffe80000406606703fef50f800a0005400097827fe7cfa1cc980200004025380001c03e003e02300e1f01f0028009820184000180200300f0e001e06000000000002010481c2000000000080e0622403e018cb8c021084f800080423c7e18762701f1c1c81370914c00078fcf3f630ff21cf3fbadd9eefa1fffb9cfbe3e0000003f007f800002000000fe0001000002010640203e480000f7300083effc8eb03c01c0000e040fc001d1ff3ffff8f60d48400013c301c007c1c6423c8780c2384090e02180020c000307c00008138421b00000000001e03826187060789f0e00e0f003c01f07810c403f0362114c07c1f82883207c301863b73935aa61fe3fe3fffc0ffefc303ff1ff87cccdef7e67ffbcf1fc7f01bf3b9eff0e011eee1980f801f0003ff0000c0000000f00f001000080008030001c00e41e01bec0bffe9201e00299df00ffffd0e1f3b80e03e07939cfc0f3d140081200200000080000220201c8c360800120,0x80000000000011c60000000000000c200000000000000000000000000000000000000000000000080000000000200000000000000000000000000000000000000000000000000000005800000000000000000010000000000000000000000000000000000069e480000000000000000000000000000000000000000000000000000000000000181004514c41000000000000000000000000000000000000000000000000000000000000000000000000001e06061006418204cb588210823019129e961b8080600000000020108010020000010c000080000008098008300040010011200000080040040100000404010208082c260040118044a40960000003010016000001008000198088000000120000220070000000040020804000012180000044000a4020010000008018000000000000000800000002020002006080000480000020b00000000010000000000080000000000000005000000000000010040000020400005000000008040000000000000001c02060020010180c588200010000012000008042600000c1210003008aa20003000000c01800000000000040000010000001800004003230000800000000800000100000000004000000000000010400000000000004118000056208b1000092000020000000007300200981010808000f00c2010841880221000000005820000000000000004000004000040001801800000200000000000000000000000000000800010000000800022800000000401000000058478000000008000000000004021020000004000460231f400010202000410000018040000202800080001413d8e0001000000000000800000000000000000000000000000000000000000004000408000203c0000204f4000000c601da3810002000202010000000000000020000000100000010000000000000002000204100440000000000000000000005780000400000400c00022102030000080c0020000004000000000002008000000000001000100000000000e0000000000040020000000000800000000040000000000a3800000c000200020830000004701080040000060001000002100041ff5e04001080021080008068060810000000240000000000000000000100000000000010000810011005460000000000000000000023c42001080200000100031c00000100080000002000000000020002800000000f028668410000100001231101010200000000000090c004000000980a06040027861a018c1100018042020020000000000051c012000000020000000000020000fc0000010001fe0022607e000200004000008000000070010038000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10d9441461c040ae2763c380a84210307443892d7cabe35002200010800040000c40100ac71800c00020002038200080113c000000070220108227402468000044024c00400000118c2098805624000323300f8004e1c00130c4440001a3519801620055fc21000014780014000530c1008ccc00100000118028118da2404c4808010020196809000000008082c78bea070118120500000000208482431e81c1808660d002020010420040400e511c0744981eceebe02acc22a2ff69840010001991028000c78e82054cc000eca1968a6e512c860002510000801010011946814c76061ac88aaef52540400101000005271810d8402ebdc4603a7c180a02200005270fa01a00a63b00181fbd60168f7cc0187a7e7d00044e1ed802810c0000806000000000000414c1f010421387c0202131c220b36f8253202044300012006090e650040c826506054940cf600824f8b1ba030f834e40200008001108000fc009e32010102e3008228013e174f3206160840200210008c664824408b2600d6f021364101ca589050e98d4000008c200000001080698e0040284ce4040142052014ccdc236600020a8000014003430432004024d2492814511025c5ac2500ef3684c8800010000080a80007f8d640880078471c21e2be88870c0600002301518e1d20c1b1113428f71db5c43a2859e460f80801069e3520d0429990826b0114488c760c04aa2635084950c096ad710208b0c09063200000690441e0204c0000004000102800353681000045a87a903a0549c315a55d35220001082205c414bf91f485fc22008434812e2a435df898d2284010608aa00080400050021a009010089b7f07df8a64980600001080048558110c7fd07e60030a90018008380101830ec7800100ce0c6e1da381000c922062708043830e009073186500086c9fde2041ae800000008044039400099807fe7cfa1cc9802000004308120fe88c21f861133ce023c30406202101888140199c7ed70316074e8100000008012c06006e20ee772000010000654288114010148ea3dc38c0ee9869d8e0080001e40000020040001f47180c0030f90e4000180104176b8030004c18001ff5e044f23038421241320a10801a20118c0c8a0064300d57bac70733b280000000040620400200860d00a41ff3ffff8f60d48400000090e4031c0084443998d404002200190157e11401f00d0000104891ec3fe00001e08039a380029838184724c1a700c4223009001c3030940120d20c4385b1c6098651e002a480350047c81c400fc100303f241ec0f8a0000f08001045c101c0000c34bc61f12002254687e391c304f8071c0304487899107130600410140300304e5c060641846190001843e6c7268272a00000b22e398322ce8021640c17060248860148000a0c3b830804022002082108200,0x200800010001c00038614000200c0104600282016000040341002c40aa02c007a2c00708104108107895f9442342eefc014e52c8000000000000000000032018c400000000000000401800013ac0000e000000e1c0010004400001a05180010079800000000010700050000100c10000000000000010006801800000000001440000000000040000008082478be2070100100000000000008480401e80c00086000000000180420000400e101c070418177b37708d32c00054f33e8104001fac257800d931e40580040173b1602031a000e0100057800400006202e6b0003180806d6231000800318000e000503f5a66c095817bedb182406b900009000136da704e8200180000001ec6a88430000c00000182380000000000c200800001cfa0000080004098020200001d383a2000020002020010004000600400000008e700030000019a700000003000008000060060001000380000b0200000000023c60008000034cc0101000000030008000000700090000199dbec00082c000bff89c400c0001a30000000a00000009f00000400040501040800009339801000644000200800000000c000000000002e1c048000001b7000000c880000188200040301000000d20000000000004a82100086784104400105000000000000007e674e27e412e060010b9f6ecdf403641d8010110000724c3a08003022010300010703080800035d1900000870020018000c30000229c809b2108040170800e00000084101020200200019000400075000000020000120042840004d0000004400025f0300bc0001020c9da4800002621000004400005000001044f8000020008e00600000020200127f8000a19100008019100002a7f00008c000000158b0e8244a2284f4201122010000045ffe000008182000000004060992c2800018020a08f06503fef50f8008804801c00018000000000203009fff908807fffe91440080200405c44004000000206afc1980000814011007880307fff88f6a0100001000800000021fe600008060010002020310003412000400049000003810800000000000000060812004896109000000c08000010400804202800000278111041800000c401f30760000000400000b000028000107040003effc8eb005840040c011212000000000000000022411fc8831728e000c003982ee702400004602e18800248f001b03f34000020000000320fdf29400c0000200016824e41012348c2cf96e317d4cf2000c36a1104100005b6180000000000200080402000300200403ac0e0030500000000002088420e19c010404892041fe000000010a0440808182030003080ea2382c4800000200001441280c2828605924000038420005a3c000ffffd0000000c040000000310e0000000180220c9000000000004000000000100000,0xeb96b9e79e3b9f10cebc3f7e5f8c6fc489fc32d283549e85dfabff4d0efc7cff73843f6000f51abbffad1dfe06fffefb3d3ffffbef7fffc000000000000000000000440000000000000002000158c0088000000018e1c0010007400401e04983810000000000800018702030007109c5000003f10100001004b9c580000c2000000000000001000020190cb0ff478be20701005400980e004114b7f8401e80c00086000104001009c6fa9bc00e101c070418191d54873f72d37c887fff95eff8065ffffffffbf3f9bdf73a015647fb7037adf7fbfe007fd697781fffff7fbd71fae970358f75001a4a7fff55f6627c3fdfef7bfefe3d13fbbf806fff7fedd097f7ffb0cff35ccfc4fd00034ad71f77832fe5093f86bf7791c727e0ffb1f09021ffeace30ff007fff6c0fe2001fd87f33c89c3d0307b07d04d4107ecf8001127ffb788bfa9041fe7de6b0381c9e00d9020ec17c8008913ec180feba024018cfe3f6fc9fcb233fdfbed9f9ec8c0b7c9f98343b7420dc4248fafff5ea78ff9f8e9037eb9aee8a1bf767f1e7fbfa2280ffe5cc0701ffffee1ff21408f7feb1f79879a1a0763d03bd0c40f7f10422363fffaf976905801dff71f89e4da1001d4bc00000b3f28801fb51007040107fcf7be70947eefffba581f670197c806288301febf667fffffebc900ca7a4b27c43fc1ffb607e08a0fef4fffed03ec44193c8c107f5709f1493efdfef100ea2020018000f5cf1d43bcff3d81ccbc7087326e20ad80fff89def10278751f092adcf9f6815c790e0a01a4101cf8c01ff218200a7bf800b000fdc121eff360c358c00376f10027dc18805d00010c1818260335ce60207600ca6c9922f27f9ce001fd0840204007c7fc38191100fc204044250e07c0034001038021110010009fefff1644001d75060e1a2021020c382fff0200100d098010000841fffc440401326020000030522fffffffff800007ffff2601e108c00009f85fcf2c6204408103e27e084008006e18041400000740ffffc0108100400005fe1fff3101007d4f1ff3c3bd44c0f86f4232f9ea01e700001d0a2200108303b1ffbe4010400e8e07c212041e261b00600107a4410000a7fbf0ec0021c600000036c187f48208010001807cdf0408019888c4000000401f80200801001e820a300000000005080ffffff8003e8410c030000003704ebb848088041e74044074e4e000047190044100003c00ff7d07e4c1644c8c89fcfcffffadd111c0400001aeb01c90003040000180005c01860000408202401f8944180401c00003cfb00ec07c220d210378106b4e0300fe00042000600200008201c5e0033100003c0000000f4ccac8f0a451f98755c108402097828781c03ffe0000000400000000000000002f549d1798007e338f8ea6e2ad10366f00000000014040000000500000,0x37ebeff863e7e1ff39c3c49da3fbd0fbfe0fdffffffe1caff9dfffef73ffbffff3bbcff538e7ff3ff7dfa7cec79bdd7fc2c1f9ff7fc0fdd3ae3dd8bdca83d7fd9bedb3ee1df76fae718f2e476fd9cfcc9e47f071af1e1d8efefba1847e5fae7dfe950f8703ff861fef8fddec4ffeff36ff3007f1018fffefff92fe620c1c3133e6bebb7fe7138607e7d90f7f3cb8741df8fe61e451bf1eff53b7793fbfe17f3bff781707dc107dc9b5fadba071efe3f8f9e7e0a0880840850fff20044163fffbe01ff803ff244c0c23ff7efe8908fff78843fffffffc284ffffffffffc904a4e7ffbffc213fff904fffffffe0fff7ff2a491841fffc040ffffd7900ffffff7feb804c7314ce33fddfdffe0310067fb9f7ff7f58439c4c9f9ef6ffffffff7ff7810573ff8ff7ffffffe7ff7fd8063844c7efeffffcff3ffeeffd87fffbdebbf3f7fffbfffff74418a99febf3fbfffffc74ff7fdf37df99fffedffffebefbff3ffff7dffffffc922c3ddffff1e8fbdffbedf7bbfffdfffe725001918873fffb00043ffffeff34444d9f9ffffeef3f020cbfe075fffffffff7b7f7028830b0fdc7feff37ffdebbfff80ffb7e7c73f1fdffffffb9f3242094e7edffffba5bffff90e97bbfff611fff3f06efa1c03ffffb71ff8111ffff9d5ff778f7f0047ee0fe89499980003fffddff04811007efc1ffffff3ff9fff051b8087fa3fef7fdbdfe1dfffffbf7ffc12a01ffb0ffbff95bffcfff5f9fff4303fffe320396084dfefb1f8ffffbc11f97fffffdff6b3acfafedc939f0ffeb1faaea7bff89ffdc6ff9bb43820b0afffc7fe1077e0df7ffa03fffadff7bfff71ff7fffc9e13f7ff4ce33e03fffc0ef836751ad07fff147ff7fb2fde62f301c383fff00ff7ebfae064d04400791030fc043dd38182fe7eff7fffcd0fffff9d1a7ddf0b06925201f6004201f8e9814013ffe7ff713809dbc6e3e8018fffff367fdffffe972dffeef7fb9fe71fec833ff7fdfff9dffff855383866210200e4f987317e8000fff95feefa329dd7118ffff7bfff79fe88310e7f3dff687f0bcbff9defdf360ffe8005f7ef3f73fe7e3f07f9f7e1fc00cf637efcff61f221d46f80047387df003f9fbfecef841ffd8310136fe97fdcfe70fff4ff05ec7808043e8c0f6d4101fffeffa080396001edc0bbda000c007fffff2b7bff8747ed920fe3ff0800352ffff8ffcfffc1c2081807878e42c0fbc680460041ffc519f7fe5edebfff77776034b0003cdea21d0780001aef53cdffffb5e2781f0007fe5d7fffffcf64b7ffff3f81ff803ff8003dff63fd1fe7ff3defd9c00738d03e006008770c0fc01c579960ff6fb8c3e7e0c3fc18c100f7f5ff9fbffae26f9eee88200305bd1062106001f4084038f5438d50001fd530477a91217e4c0377e9fcfd95f57c079435e2045c31fb9d403000cef40df,0x46b8f38636661c831c3c40d837380a31e0b1c000000002f385c16ef539f01cc33b940153807ef3e61cfc70147891c3c0002060080300010ac3dc8b9ca83d7fedff708221ed74faf7af7707fb88035337c79ffa5e2181dfecd202ffbdc1c04206c95f62affdc17fb6302090bff0ac428b737780efeffeeee690408600fe399f3e752bb57ced2efc2c7e0f00300303011c0fce12bf46510ff8c0a0804bcc0743670795706fbdb6e161805241ff1aec1d8b307c000000000082003000000080007e0000003e00000124000813e0000000bc011c000007f8027f803ff807c0000800004078000083be17980007e07ff83c00000000000400000402b800ff01009f80800080000000022021fe00000000c6080087fc8400001fff0900f0040091ffe00001fff00bff0201180087fe00400807fc1007ffc0c007fffff810047ffffdf008060011f76000001ffffc0407fffeff10c023b7fffeffbee0004faeffffc3c018240043fc00003fe03fffff0c24042ffffcffc209ffe000002050000005000000000101fe00801ff0000150ffd0011fff8bff07800008487ff00044407ff8017ff80023fffffff00487fffffefc000401467f36000807fe03fffe7e0200d8b9fffffff6e008dfc74fffffc700048e1f8001e03fffe00899fffffb8edff800000000000000223f000000003041200008c00603f80000007ffc0109ffc21fea000804080fc00001ffff0047fd7e47ac00a060fc0003e07a014008000071044ffff9e4220fe9f83ffe036f7b7fc0126201ff0feee032ae7fffbe005e6afbfb7c7ffdff000383e007fef2fffdffc0104dfffbbff7f009ff7ffafc0883c0003ffc3ffff10916fddedf8fffdf80091beabfeff3fe3fbdfffff00873bbfc7fd77bf87fd9bf9ff83ff39fff5c2c0b3fffeff000239e1aacdfefc7be57fe1fdf7c01f9f9a3fffcaf056f3bbf21dff6e3effff305e1147e820c47f7ae20a01ffffee73ffffcc00a020109deffff7ff8ffbf7bfc28ffff8777ffffff77015ac3fcdd9ddffff8d6d52004867ee80a007fc2ff7b7ff43400dfffffffefffeffa0850fff1ff7ffff8fdffffffff309c810ebff3ffd9ffffffe7ffffffffca1b3ffdfffdbffdefefec901680a33f70dfe6ffcdff9f2f473f8fdffdfffe3714bffdff3e7fe9fff3fffb7fffff80709f206383f7fbffbfffffffffffcad000070fcffef5ceaf9fa7cffe77ffc9e6f66e1ffe1c3fe80801a121400777776d0800003fffffdd57ffffe510ac323ffffffffcbffff801a683fffffdb7ca3fffffffdf91ffffffc2009c12e0180f1fffdffe37ffd6ffffbf8f7fee7fffdf9ff9ff1fefffdb67ff67fddfffff080a4060407ae36fb6ffef3923f7bfdee3f27ffe1eff993cf7e3fd7fffe2e8317ffeff67ffbffc8816030596bdfeb7ddc582a69c31cbf87cbc8ef2f1bff,0x150001000f0800001001c40000ac00000000000000000000000000000000000002f53c23746357c2800200000dde328b0508400808400260400110000020008120840001000400400200062005000006800000000800008000000c88000000000000000001ff000460c1a114480162c1038180600000000000080001e080a00e10020420004040000222000a8f8002480200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000002000040000000000000000000046000000000000083800000000000000000000000000010000008000000000000000000000000000000000000400000000010000c0002000002000000030038000000000000200000000000004000000000000180000601c01000010000008a000000000040007000103000003c8e000004170100fd17e000000000002000000000020200007000000387c00007221c160000000000000000000000000000200000000000000003000000381c00400000000001000000000080040000000000000300007803c00800000000000ca000000000300018e0000fbc60c000009e0001fe8b7fe000000000000000000000020001e1800380f3870000000000000000000000000000000000000000000000000000004000100000820000000000000000000010007028e0654000000000000004400000000001000002e01000000218000000393847000000000030c10e47f5180007e007f753f04807804ce000000000001f080021fc0001fc38400083001fe8223702000000000f83001f00f691ff12000002fa0201ff547fe0c003c400003f0207e447f802883ffc026400fffe00c6000000000000013f42803ffdd5323fffc41a8001fffffe706065c00000200023fffebe0091c10010000600000800007fc50000000000118c003ff000800080fdf000fe007003ffffefff800788800000006000283fffe622001004018000000011000000000c08481f00000f0300000100013fe00003ff600bfc000800000007f0000000fc07e001e0003ffff80000000000000020002400211effc000000003ff7a0191ffa001f7fff60702002010012102ffffffffffa000c00048008000010020000007c00004000000007ffc00000000ff0017e33fffff83001884041ffff91e000003c0000000000000088888000000000000022a81fffe00000003e0000000341fff800000200000249c038000000206e00007fc000000000000fe00021fff8002900003fff801180001ff806000010002498009802207fff00000000007ffbd0490fffffeff840211c0d80001effff7f881c02800002fdce840100980041f800000007f7421ffc220e7c59639a00c38353f1002fc00,0x100000000000080000800002000000000000000000000080000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000004000000000000000000000000000000000000000000000000000000000000000000000000800000020000000000000000000001800000000000000000000140000000000000000000000000000000000000000000000000000000000200000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000100000000000000800000000000080008000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000100000000000000001000080000000000000020000000000000000000000000800000000000100004400000000000000000],
[0x6800386060600001c0000d807380001e0000fffffe014000110080000081000000bfff0007ef3e41c06001c7881c004ffdf9ff7fcf020e40023600184035ff5ffbff990228806f7bf85a34821b0ef2120e0e80054e9079639c427ae3a6e3f41300d931fc0101e414edc4d7b8ad22df4a07780360721311102e0920000ec8c91eb9038ea6017fe42edba290aacb1faebe3b1447c60330dbfe328587462d92ef2f8e80b107fbf1827b27eb600e513e2f4ef8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004002000000000000000000000000000000000000001000000000000000880003c8000000000000000000000000000000002303fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000002000000000000000000000000000000040000480100010000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000240060000000000000000000000000000400000000001020200c0000000000000000000000000000220000000000000000c00a000400000000000000070001e00007e003800028018e00000000000000000000000000000000001c00000000000000000000f0078003c00000000007030c008000000000000000000000000000000000000000000000000000000400008000000000000000000000000400000000000000001c18190000000000000000000000000000000002000008000000000000000780070000000000000000000040003ff800ff3000fe18004000000000000000000000000000100240000000001803f30000001e03e3cc021ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffdffff03fffffefffe01ffff9f81ffffffffffffffffffffffffffffffffffffff7fffffffff7bfdfe7f3fc001efffffff7e3fff00002fdf1c7fffffffffffffffffffffebfffffdd0ff20000101087ffffcff43fbe1,0x2000b227f8c7ff3c1ff9e00000000000000000010017efffff3000000000000000008203877c3ff90000000000000000498c9f7e2b88200200400004c574f908401010149c0c10c0dc090292a910002042380011c400c01ecaf02c601f686010902132807524d00958887fc9f0c20002690e641e00124308002807150180002c1205c20141440104044680811bc0e2401cc303888502c00105017426000042984d8149f802240c0b107400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200400000000000000000000000000000000000000000100020000000000108000d800000000000000000000000000000000000004000200009fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffcfdffffffffffffffffffffffffffffffffffbfcfffffffffffffff57fff807ffffffffffffffffffffffffffffffffdcf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000042000000000005800099002000200000000000000000000000000000000000000000410600000000000000000000002000210000000000000558000c1c804800000000004080002000000020419000000c601e7c3c0f0000000000000000510c000001801cc000000000065003f07f003f00001400091800ff80ffe103ff801fc0005020e10000000000000000080000000000000006060000010000007880001ff00f000fc000006220ff8bcf0bf7ffffffffffffffffffffffffffffffbffffffffffffffffffffdffbfffe0f9ffffffffffffffffbfffff9fffefffffffffffe0060e2fffffffffffffffffffffffffffffdfef9ffdfe1f7fffff8fffffc0000f00fffffffffffffff3fffbe00c0000f00401f0067fc3fffffffffffffffffffffffffffeffdbfffff7cffe7f8043ffff6e1fc0013f0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200001800000100000c0000601000000000000000000000000000000000000000800000000000000180c001e20000000001c00001f84020c18000000000000000000000000000002400c041fcc41600000000040406,0x8020079f9f9fee3c3fd490000000002000610000000000002cff7fc3fe000000000000000010c1b63f97de00000000200206008030fdc1bb6500000100000080000066b1803000000000000000000000306056c0002c0000001c04000000000000000000001000000000000000000000000000000000000000000200600000000000000000000000000000000000000000000000400000000000000000000000000800000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff9f7fffffffffffffffffffffffffffffffffffffffefffcffffffffffef7fff03fffffffffffffffffffffffffffffffffffff8fffdffff6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100400000000000000000000400000000000004220040314000000000000000000000000000044000000000800089ffffffffffffffffffffdfdffed80ffffffffffffaa7fff3803f81ffffffffffbf7fffdfc3ffffdfb00ffffff39fe00000103fffffffffffffffaef3ffffbe7f001ffffffff9f9afc0000000c03fffebfff6e7f8000100000c00002007ffac03021ffffffffffffffff7fffffffefffffff9f83ffffeffffff877fff800010003003ffff9ddf0000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000800000000000000000000c000000f000010000000000000800000000000000000000000000000000000000300000000000001000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000300000006200000000000000000000000000000000000000000000000000020000000e04000000000000000e000000000000000000000000000000040000020900000600000000000000000000,0x6800f86060600001c0009d807380001e0000001ffe014007d20080347f0100001b40003807ff3e41c0101e47881c001001f9ff7fcf020e449fb618e2c7cbfc1be100994fabcd8e7081200604800504dc4110010018138cc8003d845c1c14226c14040002dc681a620029844f0ac420b278880c9c83ccee490100241c011336e212fd514616801bd124010b0020201180e463281824c12400330844bc807432606896bef8040c401008000071ae81d091034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000100000403ffffffffffffffffffffffffffffffffffff8fffdffff60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000a0000590ffffffffffffffffffffffffffffffffdcf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffe000000000000000000000000000000000000000000000000000000000000008400000000010004080180108ffffffffffffffffffffffffffffbbfffffffff7fbe7000000000000000000000000001022000000000000040000024001000000000000000000008000000420000000000000000000000000000000000010000004000e0000000000600101c03830fc340001400001807078700e1340783e0c000516de01ffffffffffffffff7fffffffefffffff9f83ffffeffffff877fff80002300c1c7ffff9ddf0180c37410000000000000000000000000000000000000000000000000000000000011040000000000000000000000000000000000000000000000000000000000000000000000000020100000012080000070000007883314300000000000000c00040f3c0002301f0e301e003bfffffffffffffffffffffffffffeffdbfffff7cffe7fc089ffff6e1f80163f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000004020000c03628100000008000001208a020e07fffffffffffffffffffffebfffffdd0ff2079833cbf800103002ffbfa,0x97df0000000011c63fe5400000000c21ff9e03c00002bff800017fc3800003ffe003ffc0180000083f87c0000023ff87000000000000303b6001e71c08040080040006b0140060000080c169248000000080282a812c0204238000000000018040029401208001090212080020000400007670000023002200ee18220824400000022000680f8020110830301452004018140007813edb2184a01800500800100060000003e00800f61b1280004008000080000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200607fffffffffffffffffffffffffffffffffffffffefffcffffffffffef7fff03c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400301ffffffffffffffffffffffffffffffffffbfcfffffffffffffff57fff8070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000005804fffffffffffffffffbd7bfffffffffa3ffb407e0fce0000000000000000000000000000000000000000000000000000000000000000000000000400000000000001080004490060000000000040800020340000200db000000c601efcfeff7fffffffffffffffaef3ffffbe7f001ffffffff9f9afc0000000043fffebfff6e7f800000100400804010fffac000000000000000000000000000000000000000000000000000000000060110000000000000220021400000000000000000000000000000000000000000000000000000000020000000200000000000000000040000060001c00000000001ffebfbfffffffffffffffffffffffffffffdfef9ffdfe1f7fffff8fffffc00000000ffffffffffffff3fffbe000000000201000c0ffc0000000000000000000000000000000000000000000800100000080600c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000020000fc0000010000dc00006039ffffffffffffffffffffffffffffffffffffff7fffffffff7bfdfe7f3fc001efffffff7e3fff00000fdf1c0000000000000000000000000000000000078000c00000003cff000000,0xff00000000001fee3800000000007ff3c00000fc20001c0000000e000000003c00000c0003e00000360000000007c000080000000000000000000000000000000000000000000000000004000000000000000006c00000000000000000000000000000010000160000000000000000000000000060000000000000000020000000000000200010600ec2a2800000000000000000004000000e0000000000000000000000000800040000600000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000008000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffdff9f000000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffbffcfc0000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000f800000000000000000000000000000001ffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffa7f80000000000000000000000000000000000000008fce0000000000000000000000000000000000000000001e70000000000000000000000000000000000000000000000000000001ffffffffffbf7fffdfc3ffffdfb00ffffff39fe000000000000000000000000000000000000000000000000000040000000000000000000001000000000000004047ffac000020000000000000000000000000000000000000000000000000000000000000000000000000000000340000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffbfffff9fffe3ffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100010000000000027fc00000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffdfffffffffffdffff03fffffefffe01ffff9f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000,0xf003f00001f801178003410000c000bc0005e0000000c00f800f00013810000001840003c600001860007c00000000000000000000000018761081f19177800800400f9326c900e70822522a0424008c08160501000038488002181005808000010846a020a681a6200082040508920207101800381ccee4dd000005d80138660017c8680868019100454034520240100808320e818c10010081a21308040104021080c98340a418400048d718c811000000000000000000000007fffffffffffffffffff0000000000000000000000000000fffffffffffffffffffc0000000000000000000000007ffffffffffff0000000000000000000000000000ffffff00000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffe0000000000000000000000000000000007ffffffffffdff9f000000000000000000000000000000000000000010002ffffffffffef7fff0200000000000000000000000000000000000004fffdffff000000000000000000000000000000000000000fffffffffffffffffffff8000000000000000000000000000000003ffffffffffffbffcfc000000000000000000000000000000000040301fffffffffffff57fff80400000000000000000000000000ffffffdc000000000000000000000000000000007e00000000000000000000000000000003ff800000000000000000000000000001ff000000000000000600000000000fffffffffe00000000003fffffffa7f8000000000000000004283fffffffffa3ffb407e002e0000000000000000000000000000043fffffffff7fa00000000000000000000000202001270ffffffffffffaa7fff3803f800000000000000000001000000004bffffff39fe00400210000000000000000100400004080240000000006064020f0bf077f3fffebfff6e7f80002020010100006000000120c40000000000000000000000001000000000200000100000078800063e077015ec3ffff9ddf0000040000000000000000000000000000000000400ffffffffffffffffffdffbfffe0f8000000000000000000000000001fffffffffffe000000000000000000000000000000000002000400200008000007000003b10ff34fffffffffffffff3fffbe0000004004020000000000000000000000000000000000000000000000830010042cbffff6e1f80000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffff0000000000000000000000000000000000000000000000040000000000161ffff9f80000000000000000000000000000000000000000000000000840000800010401000000081c000e4702fdf1c0000000000000000000000100000022007380a0c2881803e0100200010,0xf007c0c01f80000e0000c0807f80003000038000000010bf01cc027fc01e0ec41fe0000fc0800000300f800e0071c03f800000008030a5fe58023660044001fc1be1000000000000000480c00024000000300000100000000000000000000000004b000000000000000000000000000000000000000000000040000c004000091ca8000000200000000000004100000000000000000000000000020000000000000020000000001000000000000000000000000000000fffffffff8000000000001fffffff000000000000000000ffffffffff000000000000001ffffc0000000000000003ffffffff8000000000003000000000000000fffffffffffff000003800000000000000000000000007ffffffffffffffffffffffffff00000000000000000000007fe0000000000000000000000003ffffffff800000000000001f0000000000000000000000000000ffffffffffffefffc000000000000000002400000000000000000001ffffffffffffffff800000000200000000000000000003ffffffffffffffffff000000000000000001fff8000000000000000000000001ffffffffc0000000000000000fc0000000000000000000000ffffffffffffbfcfe000000000000000000005000000000000003fffffffffff000000003800000000000000000000000007ffff80000000000000000000000000001ffffc000000000000000000000000003ffffe000000000000000018000000000ff0000000ffe00000003ffc000000007f800000000001ffffffbd7800000000000000a07e00c0000000000000003ffffffffffffffb80000000000021f000000000000007ffffffdfdffed800000000000000000008603f800000000000000000002bffffdfb00000000020000044420000000000000000000000000100c81ffffffff9f9afc0000000000000000001000208000000203008881000106420000000000000000000000000000000000604bffffeffffff877fff80000000000000000000040000092000000000000000003fffffffffffffbff000000000000000000000000000f800000000000000000000001fffe0000000000008000200000000000000000000000000000000000002011f7fffff8fffffc000000000000000000000000000024006000000224109001200000000000000000000000000000027fffff7cffe7f8000000000000000004800000000000000000000000000000000000000000000000003fffffffffffffffffffffc000000000000000000000000000000000000000000000000000000083fffffefffe000000000000000000000000000000000000000000000000000000000080000100002881efffffff7e3fff00000000000000000000000000000000000000000cf8019000000000000000000000,0x3713cfc7838781e080030a62038000c4000c21ffc001e147181c1480080031c82004000007ffefffc9d008207f9a3c402001f9ff7fcf02000000000000000000000000000000000000000000040000100000000010000000000000000000100200000008000000000000200000000000000000030000000000410000038448000000000000c0600000080108410000000000800020000000c0010240000000000001400000c00200000180000000000000001ffffffff00003ffff800001ffffffe00003ff00000001ffffffffff00000001ff0000000007ffffe0007c0000007ffffffffc0000007f80000007ffffc00000001fffffff000000000ffff000000000000000003ffffffffffffff8000000000000000001ffffffff000000000000001fffffff802000000000000000007ffffffc00000007800000000001ff80800000000000000001ffffffffff0000000000000fffc0000000000007fff0000000000000000003fffe00000000000007ff800000001000000000003ffffffffc00000000000001ffff000000000001fffffe0078000000000000000007fffffe00000003c0000000000003ffc02000000000000000007ffff000000000000000fe000000000000007fff800000000000001ffc0000000001f0000001c0000000000003ffffffffffffff80001800000000000000000007fffffffe0000c000000000000000001ffffffffc0000000000000000003ffe000001ffff070000fff01e0000fffc004000003fa0010000001fffe000000017800000000043ffb400001000000000007ffffc0000000000003fb8000000000838000000000003ffff8000000201ffed80000000000000407fff38000000000000000007fffdfc00000000000000000400009090000000000000000004003ffffbe7f00000000000200400000845108800004000800000003052200409000000000000000000000000000000000000001000ffff9f80000010000000080000000748b02080000202000205080000000000000007fffc00000000000003ff0000000000000000002003fffe0020000000000000000407fff8000000000000000000a5040000000000000000000000000000000001ffdfe000000001000000000048100000000000000040000000008085080400200000000000000000000000000000000007fd8000008100000044400009180008000000000000000000000000000003ffffffffffffffffffffffffc000000000000000000000400000001000000000000000000000000000000200001ffffffdffff00000000000002000000000000000000000000000000000000000000000080ffffffff7bfdfe7f3fc00000000000000000000000000000000000000000000000001401fffdd0000a0000000000c00000000000,0xc8fc303ffc787e11c7fc3b6ffc7fff0c3ff061001fffe238266300002c00c0000005b010071810c008207831b86423807ffe0600803ffff02094c180a0200003641aff00c80202118f7e5e1816193ac3230e0f9005e7c07133dc427aa3a3f3de13207900fc0301e494fde453b08532db4d800000007c1111902f11d180120000014c000819000004000003cc82cf8bee3f030890000200000041c4c2433f83cd8f960140000001a26b0000600e513e276efc3ffffffffffffc03fffffffe0003ffe007fc00fffffffe00003fffff0003fffe0000007ffff80003e00003ffffff800007fffc003fff8180007ff80003cfffffffe0007fff000003fff0001001ffcfffffffffffc000001ffffffff8000000007ffffffffe0000000f0000001fffffffe000003f80000000007fffffffff8000007c000000780000000007fc0020800000001ffffffffe000000007f00000000003fe0001000000000fef00003c8000000003ffffffc0002000000000003f8003000201fe5ffffffffffc0001ffffc0000001ffffffe0000000003fffffe00001e000000000007fffffffff80000060000003c00000000007ff800102000000007ffffffff800030000000000ffbfc000000000001fff500000380000001ffffe00000000001fe000000fc047ffffffffffc000003ffffffff8007e000000000003ffffffff80000001e0001000000000000ffffffe00000007c0000600000000fffffc0061ffffe1fff39007f00f00003ff001c0380003fc008030007ffe000e00007fbc000000007ffa000003800000f00003fff80000c0000000001ffc0040000001ff7c02020003ffffc0003800000fdfc0000070000000001ffaa0000001c002000000007fbf0000000400000000400000000002938100800000000003ffffaef00000000001e0000000000000001b48f80080001000000800118c785cc9802000000001801100000000000000000800000ffefff0000000400000000000080000000888f6a01000004000198f20024000007fffffff8000c00000000000ff8000000000000000003ffdff80000702000000000000000fbf80002000000000000000003160400000000000000000000000003fffdfef80000060800000000000094750cb00000000000000000000100c007b0700d48400000400000000000000000000000ffffe800000000000000040340000000041e00016000000000007ffffffffffffc0000000000000000000003ffc000000000000000003fff80000003e00000000000000000000000000000fdffffe00000000000040000000000020000200e00000000000000000000000000000007ffffff7f000000000000000000001e100000000040002007d02042800000000000000000007febfe00000300d40070024000000000900404,0xfb9470c79c999e37ce3c3bf27c8c7f5ce1f4e3fffffffe80c7a3e9002c60fe33c006bfe007f810c19e3078ffb876e3c3fffffffffff0fdc18000080000000003441aff6601d020010b785a185359faefe23e0fc04d66c07133dfc27fa3e3ebdd9380798dfc2191e49cfdd477b0f53bdf480607f36370101196bef78200fea80001e40028290100052019fc74becbcdee3f0300d721da0e00dfbc75bb432f8bcd8f860001070013dfefffffff8e513e274ef83ffffffffffffffcfffffffffffc1ffffffc1fffffffffffffc1fffffffc3ffe3fffff80fff807fc007f83fffffffffff87fffffc07f867fff81f800fc3fffffffffffbffffffffc7ff00feffe07f7ffffffffffffffffe01fffffffffffffff807ffffffe001ffff0ffffffe003ffffe003ffc00fdfffffff803fffffff803fff8003ffff800001fffff8020060ffffffffe003fffffe00007fff8000003fffffc01000300007ffff0008000fc3ffffffffc03ffffc03fc00007ffffffc00007007dfe009ffffffffffffffefffffffffffe03ffffe00fffffffc01fffe003fe00f87fffffff801fffffff800fff8007fffc0000003ffff800400303ffffffff8003fffff801fc00000fffff000030000001ffffe000080007f8ffffffe07ffe1fc0003fffe000003ff00307ffffffffffffffffc0ffffffffffbefffffffffffc07ffffff8007fffe003fe03ffffffffff03ffffe0001fff8000ff807ffffff03fffc1f81ffffffffff8ffbf030061fdff03e07c001fc0001807fff9ffe03f001ff800204003fff8000c0003f81f631fffffc1ff800ff00001fffffe0000040003ffe0000448ffffc3fffc0ffc001fff000200007f0000fffffe0001800007fc03e0003ffff80008000003c0000000f60000000001da3d3f4c00003fffffc0000000c00000000ffe00000000000003fef50fa90c0000000000007fe7cfa1eeb817df3b80003df5fe00000000003fffff7fffff0000000000007c000000000000000007fff88fea53c00000000ee772922dfffff8007ffff803f000001ffffff00400000000003ffffffc0000040001f060000007ffffffff000000060001000000000001ff5e4c0000000000001ffffffffffffc0000000600001e00000000000003effc8eb400000000000000000001ff3ffff8f60df9c7c003c000000000007fffffffffff0000000040000000000003f36000000003fe3c0f7fffffffffff800001fffffffc0000000001fffffffffffc00000000001fffffffffc00000001ffc0000000000000007ffffffffffffff000000000000000000fc0000000001fe0000007e000000000000000007fffffffffffff8000000000000000000000000003ffe00000000000000ffffd0000380000000001fffffffff80000000000f00000400034043000000d00000,0x46b8f38636661c831c3c40d837380a31e0b1c000001febfffefff0ffffffeffe3ffffff7807ef3e61cf870047891c3c0002060000005831bcfdc9f9ffa7fffcbbe50066fdd77ffef487a0ebb88431312c41f127a2304f869c602d801c1904086cf7a62203dc6e1be31209084f02d420b7f7780c9c8feeeee90018ea9f11d3fffd46ffd7d9f7effadfe600470830b05141fcebf7de25f1ff20404900b9c27510d0797f4ffffffc201000000071aec1d8b107dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdffffbfffffffffffffffffffff9fffffffffffff7c7fffffffffffffffffffffffffffeffffff7ffffffffffffffffffffffffffffffffffffbfffffffffeffff3fffffffffdfffffffcffc7ffffffffffffdfffffffffffffbffffffffffffe7ffff9fe3feffffffffffffdffffffffffbfff8fffffcfffffc3f1fffffff8ffff03f81ffffffffffffffffffffffdfdffff8ffffffc783ffff8ffe3e9ffffffffffffffffffffffffffffdffffffffffffffffeffffffc7e3ffbffffffffffeffffffffff7ffbfffffffffffffcffff87fc3ff7ffffffffffffdfffffffffcfffff1ffff007ff3fffffe1fffe007f801ffffffffffffffffffffffdfffe1e7ffc7f0e78ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffefffff7dffffffffffffffffffffefff8fff1f9fbffffffffffffffbfffffffffffefffffd1feffffffde7ffffffc7c7f8ffffffffffcf3fe1f81feffffc1ff800fc0ffff87fb31ffffffffffff0f7fffe03fffe03c7fffffcffe01fddd8fffffffffff07cffe0ff03fe00ffffffff01fffe00ff801ffffc3fffffc0fff81ff807ffffc003ffffff0001ffffffffffffffffffc03fffc0003fffc0003ffffffe0000000fffffffffffdfffdc000001ffffffffeffff9fffff7ffff803fffffffffffffffffc00fffffffff001fff01fffffc000000007fffffffffffff9fffd7c0001fffffeffbfefffffffffffffffffff3ffffe0fffff0fcffffffffffc01ffffc003ffc03fff7fffffff80fffffff07f81ffe1fffc00007ffffffffffffffffffffffffe0003ffffffffc0007fffe007ffe000001ffffffffeffedefd00000000001fffffffffff7ffffeffdffffff83fffffffffffff8003ffffffff00fff81fc00000fffffffbfbe0000ffffffffc3ffffffffffffffffffffffffffffffffffffe0001fffffffc1fffffffffe0007fffffdfffffffe3fc7ffffffffffffff803ffffffffffff03ffffe0007ffffffffc0007fffffffe007ffffffffffffffffffffff8000ffffffffff80003ffff00000000fffffffffffffe00000007ffffffffffd003ffbfffffffffe07fffffff801ffe003fff18eaefd23ff3ffcec3fffd07ff,0x140001000f0000001001c000000800000000000000000000000000000000000000e4302360600580000000000990228800000000104002204001180000800083008400010004004002000080050000000000000028000080000000880000000000000000015600004000211000006081000000000000000000080001408000000000002000404000022200080b000000000000000000000000000001fffffffffffffff007fffffffffe01ff803e0fffffffffffffe0000ffffc001c0ffffff8007f8021f8043ffffffffffff8003ffffe0787ffffe07ff8387ffffffffffc000ffffff800ff01ffff80fffffffffffffffffffe0000007ffffffffffc0000001fff0000cfffffffffe00001fff0038701fffffffffe00000007fc00043fc0000007fff80000601c0107ffffffffffe000001ffffc00070fffff000003c0e000fffff0000fd0fe00a13ffffffffffc00003fe03fffff000000387c02fff201c1efffffffffffffff00003ffffffffe00001ff00ffffffff0001fff81df047ffffffffff00000007ff8005ff8000003fffff00007803c0081fffffffffffe000007fe03fffffe0000ffc02c1fffffe0001ff8affe0622ffffffff8001e03fffe0001e18fff80f3af5ffffffffffffffffff00000007ffc17ffffffffffff80000007ffc00011fc00be07fffffffffc00001ffff00073ffe07fcfffffffc0003e05ffffffe000c7ffc0feef91fe00fe1b803fe038384700fffe001ff0dffe07e4183fffe007ff5ff0494797ccf0fffffe007fff0bfffffc0001fc3843ffff001fe827b7dffffc0003ff837fff00fe01ff120cfffffe0001ff557fe0c123c7dfffff0007e407f802003ffc0204a0fffe00c00014020883ffffffc0003fffc510bfffc4180131fffffff0406103b042204223fffffe0091004e17884e0966ec31c27fc4218869fffffffffffff000800000fff000fe006013ffffffff8007000001c06c6055aa3fffe6200f140ded9affffffff800007fc0fffffff00000f0700ffffffffffe00003ffe007fc01485ffffffff0000000fc07e001e0003ffff8000001008193ffffffffffffffffc000000003fffa0107ffa00dfffffe06000003525b218affffffffffe000800041c8bf074f89aa96b91fc21ffffffffffffffc00000000ff0017e23fffff820018078c1ffff91e0711bbcbdffffffffffffffffe00000003fffffffffffffe00000003e03fffffffffff80000020003ffffc038ffffffffffffffffc000000000000fe00001fff8002000003fff801000181ff804041fffffffffffffffffffff00000000007fffc0080ffffffff84020180c00111fffffff8818000d9852ffca37fffffffffff800000007ff401ffc222e795302fd02c3c313e000af809],
[0xff97ffc79f9f9ffffe3ffff27f8c7fffe1ffffffe001febfffefff7ffffffefffffffffffff810c1be3fffffb877e3fffffc000000100031bffdc9ffffbffe03c41eff66fdd77fe10b78080817003181ec000100002040001043dc079c011f0bfe0020800cfc800088103c0013f01f80fc08800c9c0c0c008f91f6dfffffbff6f946ff7979ffef87e13f317c1c00ec6001e7ebfff1fe0e24fff1407801027f4080757f4fffffffdfefffffe3800001f40007600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xd807380001e00000003fe0000000000000000010000000000000000000000000047881c0000000003ffe007c000023600004000001be10000022800007080709600000c4212070c0004082b8cc9000380423c00e001668d3dc0011926062c41f7c805c05c03f77ff363820002400c00200000000800100004060000001000000020e1008f8a0014000001e100000201027c84008e620800b00000000010000000005e84014f28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x386060600001c0000000000000000000001c0000000010008000000000000000000000003e41c0000000000000000000f80001f806400000000000007c200000990000001e840000000000000001c0000900001000000020000000000000000000000000000000000004020000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000080000000000000000000002000000000002000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xff97ffc79f9f9ffffe3ffff27f8c7fffe1ffffffe001febfffefff7ffffffefffffffffffff810c1be3fffffb877e3fffffc0600002038f1bffdc9ffffbffe03e41eff66fdd77fe18b7e525938fffa7f221eefa0a766c47336fc227823e3e0dc01917b42b30107e595ffc00b2005303705f77ff363747231b03219c00000400105450002990010000ec00044a2db91ee7f1800000c0010db00485d8b436f81199fb77f4fffffffdfefffffe41e517e0b4cf8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6800000000000001c00000000000001e000000000601400000008000000000000000000007ef0001c0000000001c000000380803c20008000006000000018c006000190028800630002922c20000800421100200181204080044018c0001000e220400040c681a62000df411900180380080001c0184cc41800600000008080800008002000038100654030c202c1180e7ebfff1fe0f24dfb0000000800000600080100000000000000009e18080148001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6000000000000003800000000000041800000000000000000000000000000000000040000000000800000001c0100c0000000000000000000000000000000000000000018000000000000000000900000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000ffef87e13900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6000000000000000700000000000000060000000000000000000000000000000000f0e00000000000000000000dae00000080e40001000000000b021800066fdd77fe10b780205c818073c180080a46b02201b463c801a6184e620700812bd3970004111829200040a4603c00000008010301032002000000000001212ff79640000400a80a800821850005008040006002053200624858c61be221582002000000000000000100e2272e81100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000060000000000000018000000000000000088001400010000000000100000000000007e03000000000078000000003240070005171bffdc9ffffbffe03c41eff0000000000000001200007c0000040000000000000000000000000000000148040020060186000000000000020000000000001c0ec00000000000047f6e001000000000018000000030000000000000000080000000000080000000010000000000000000000000000718000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x600038000000000000000c00000000000000000301febfffefff7ffffffefffffffffffff810c1be3fffffb877e3fffffe00000000c00000000000000000000000000000000000000080000020000040200004480000000001000000000000800000000000800008000000002000000000000400000000000040000003b00000000000000000400000cc30000000000000000000000000000420000000000000000000000000000000001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xff97ffc79f9f9ffffe3ffff27f8c7fffe1ffffffe000004000100080000001000000000000006100000000004000000000020704803f060840022200004001441a21000102088000008004800000000000801052109109808100018000180000004800004002000000000200c80880480200000000820102004c0020001c000002a80084000000200000028041040210000010000001c00000008204301000a4000880800000000010000000000c00008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1ffe00000000000000000000000000000000000000000000000000000001f9ff7fcf02020000100000000010008000880020001ad401040005c00000810000501081000000020804000018030000000000020000000020000040080000000008000001000441800003e0000000a8000000000000000003885104020000000000000000000001827000100000000000000000002000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xfffffffffffffffffffffffffffffffffffffffffffe010000000000000000000000000007fffffffffffffffffffffffffdf9ffffffa7c400022400000001ffdfffff900200001f7fffde716f59cacec27eeef5ffc78cf3a7bfdeffb7eaffd7b7c1db8ffdb7b7ed3deff47ffef7abdf4a0807fffffabb573effef3ffdee3837e4a8007fe000104feff9ffb9f7df5fae7e1f000037ff5effdfbdb6fbd27dcecd1fce0000000003ffffffffffaef57f6f7efee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6800386060600001c0000d807380001e0000001001fffffffffffffffffffffffffffff8078e3e41c0000047881c0000020707801cfdbfffffffffffffffe8334100fffffffffce00621ceb0a635313d99730a807cf76c78c031605857003c48bf647202c84e92c2510b8823087420b5fff800006d4ea9c92219dffe11c7c91f57ff829fffffb0144600460822a151a5f0ffffc800b188204a59042f8a7173e871fffffffffc0000000004510b899281d7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
]

def colorPlanes : List (List Nat) := [
[0x8010891801229188c8e081965ea508e11389e102a9c1b982d541440081e0b803ddf72ed407f7d53c8cf682c381a96266f00217e33299982ae1fd4f66cb90067aa068afa1d60dd4118ade2d6f57d66dd576aa10a043535a7e6b7dc16aaf61a1f8cd029f3de145cb531900092770114ed43415afe768502000d48c928c228c5f500ffe82c42eef4fc0e98e7d600788c0a207e33cacd40d92a153567ec82a38a041441c972690822635122580020441ea06f55c2e98197004b837a6a5c500981a6314c026df90c02500023ef2616d1c100d0812def2ff6a602d01605796243b0ecf95884860c1150532f16ef90266cd0ae8002290042b259c7df60c4aa2e50d9e064624740e38d7c0ab2d024e4cb47c4d4ce86fbe4315039368ca90fac21d4900aeb9ce0c1930105d6311872c226c0148b83d6a23483c699581551d8aa70fe582005219f628a17adcda84514ff1f12b930321dce96c38e70681b1922abbf89b3a78f11690c1b3817428f61023c12b94f1ab1a8cef050809d8e581cbc3cbd1d83401b413648af2670b78ddde8311332805b2085cf98ef80658cef36ea4dadc9cf849d28f1c7b9d369d589856d8abc81f1db1d37f9c8f0bba3c0c1f405182f34063453ae485228a9fe3808040806850002da6b1480c3b120225d1fc000404d4f200233906206c4404941fe12445360c098a82103001b48bb7955f259b33a294016903062801020a90f21f3400064bb7e0000d1dc49a1756268603563863c652042955443332832424a6ab6d5d414b2cbb4f2342c3c24139eafa684d7bddaf71c8d0a6c585523567912d06185b038572bb4eb0610042c621ab1c0fc0eda368b44cbcbb6175e594fe4b28527fc7d84588b8aa9d3e0b034bf4d05e21a564725818beae0b3318a42c438acac3450887101ba1769319bdad71f7cc0a8b8c5a7de6107c181726194951222277cb967321eae8b6a5694c90cc8015c0457b0a1502379ded83b1329cdc316ded54c79519211e52e53fef4e48c68a56a19e4986401f167df16bd6e3a4a1c8c3a7d24e2ae0c15030e536f84181b6ee61d22e8b406121e2d2f6cf96c082d5e6f12673413c157d215ba441c35916d91544870314e1e93895029fee2dd6374da5ab0e43e205dc3186a211525b5d55be0002eb0edf63808a4568037738b4f959511c40a88076b061287cf961ade0c23f224022a006f2244c23a00c9710e4074a18aa93eb928009d8208c6cefde359bcc03100124c86c909a00fae1609838e28ae65f40514f3e42979c2900c0f4f3cb4c1a430774dd2140148c7e58209514dc6d6213901e4b48284d2f4043b20821476d9cc0d4794fbd418c2a3014519280648264700f48f60dc00d011a4104c86a2e4020111c23841648ac06394554111c82120108906090ce4604490a00d4b9424d0855268dcfe88440a035a6852207,0x9293481259831dccc8708a27bcd611347b565d13afd1a91ab993f2c8501e8c0a0da011502553d7c229038309a0b36a768053a5115011504b00b1c0048802149a95a12f5f548f4c0f0325472089d8ceee23b29f47ac4040a0520ce09cc66073e3451009a1806f648c028fd52101614c9cd433840c8b2481009244340e2363f0900c8e80ea3ae022a0c8ecccd7ba8957fad595a06118c40fb1afe80ef940548a1ab2074c01275950130221ad3cfd88187cec75000c022e7fe3a681300854d5f2126bb39e74bb20fd1833a13d408319cb9d1ab2e1410dca93ffb5063e882571c0693b8df699b941799dab76525596c96038238da3102adbd34413fd025f7552cb4c0654cbf41494aad90e8a4612820395e0249c0d9c7efc740f926314f29522001246048e0cc848b1b00e504945ab8e39c582effc070395209734b15a520b96a9fe3389a3d54697e66c5030059d0e034516810025c1739afb20c99b244aaf7b3e72049db4c170c047e9f5fa530344e93bbc308ab642411a782c0b8304cd2b551ee1863ae5d27646b1083e8e6e711e0c4483fbf53940d7e8630118070b6463f37bdee6626a227ae50153faaf46a2d3f460a244949b4100050b5d25311882d6692d30420a992b0aaab92454f28b316e73cdfe3c4f35774101359857a8a01484fbda47413fe16b8f7aed279504f90601e312250d20fd6870437fd8d1f953f80ff6acfc7c57907a977d1f52e9ff5849a33fa2b485cf18071b0926008235c8a309198836862d77d1bee3ffe6c05c792ab04dfd9fdf0e2252398b80af8e1e0cf5b420f493baebffc8d9d464668386764184897e2395a5a2c5ba28f82d2120aaf920c865000036b20282f4b27142dfc0b8b1b821f9767ad35a015acb83dfd06a0741c5f4c70bf38f0ba7511c38b3fb05e70a3a18be2f8a54bbaf9344f074fa08c7d6e8f4014aca2002d885a3e2681b020ee18f4f6397f440235286e0b398e2c656a1efc951395a617292e8d544113000b844c98916aea73de5656ac19d8a4afccc6163ea57e0050ea0d469d2840200841c8015bab34cc3d2fb142155f1d5ac2b69f0006d84161976611a28ae1ed803c35d57bc2e360457de0167128da7bf4dd4d0e6643c83bc45e45905b8c84c042e9745ea62815176374d3effb1010f8c3802190404c493e98dc901839c5d1c6101a900ea648b20f826e1c5669c8224d2c02d6ed8f9493ec8010107557008894375246511001d255557835f8cc92354149304231a22a706590708272f8c81219820971c9512c6370ebd4b517775036b8c3507c4782d5f0a822d6171a533a1d628027a749d94071712b47e6b49bd07fc52fe6dc50c43a1677a59718bee2c3f1709a2eeddf03f91294b529e84fe12d95410404690a5a7ab65081e134db239f29b23eb6ced7b260f36a21fd5500a33844082035ae84cc75a30,0x740500e0035402015846a14201044d0980a68cef508f0fafc02581011000c9076700013ffd7f7740ccf820718421306303b555361d970010ae00b179356db9675607501987c3f49ef520a003d46218618647201ad3818252807e4c454a668a80496d39c27bb90867054067f44eefc2226102262e8f997e0702636d00dc97a7bfd59bd579c59e344a50220b7a78e89cab0a4a40115224e25e134d821e99b95f80cde4a0d82d7ca98045c19b416a24e1a1460ad323c089991e59100c72a3b29506d025bd31607b78a5ce40a186028b2c8201557a0152794a071970404bd285d2b903886a288045025a82809c100a420c06dd5c6eebd400900b000781055e60a5fbd7592062044010944e38008ac9904001012002233000228200000062085cb1de012c7844fa60587c9bd190a00918404a6c1000024031942449058d004ae48001946000850800a2006900a0a030800196baf01600802a0ec206f395400000022cb82930f9800550ae20c48dc1000151c08510098208240c549f24301648130099aca41800140cb7c100750d84f0e3d002c1a20077009e344608970400600016111860314238a40153746020864e80198cd77b02666020c121fd452a9d1681bc4b8040420234238c0967ede1165db26049606800488948da22042eda918b363704c333c7910c9ba0007817e284a3041df8effbff43505028f483382301349710f88c770e7d3000d0040011998e98128fb261637c0860405fb428e304f80c5054b001de0420760132071396a7448114580a02e41c0728105514788042133c8c9001008f404645ac1ab02410d63b44c42100aa199d09006805c802305122099a8406512a40208821c68420a0c23d22408d901e80036dd82080a840030014b24018325ce2634113984ab0500370064464850474d0022248008085106b08045100626459a0a20c5a50470a20a3d9607309055a12132c21490c50dc00b55588910015220a30c21253020150471410000813a706ae100040c83320850311142110291048c46a104d938f0119420040064a18a004c8b2118496314d861cf64089110260090808208804c100b4880901c6b106cbcef08c448925458085a293002804365510225bad6118c8331272d76a8839acf426a03e14d1a0226988a05c635640bc1682439a27003b1f92eccf185ef5cfe08909111908240d615c7a088b10f46882210036500c20c04d180994e42426c62c48070f8430e020ea080b90c914010a4c180002005801e4006a92c5ec24004040a158c03417c2362f87c842c5e0f7d008c1424bc2e9c824127802b4239b588720f061442cfc00862516ad0602b20142cb300225db28094bdc8804c0010194151106124c8820aa1ec2c0ee005412101588460821c13e65000f985300098b34148c108025bd0a2fd04090af632d4fd2103dc148,0x560970c80056432340804a04418208a083003501f60401020780000000001900001000000080081000004800a0c04080048020d004e8820114102000010408401042000007001002001139808082506118080100082780042000918008338281200001d00c230380212220a170810021010c010140955d4010140202010000920007e81132080081985000100220301cd181400a100000204b10102a4c370801b8000200000020c24f0520103ba04c101800c08039482004205010009430889201000849b07805db5a6529efc60003230298100008400004e8c2110602a2c06a005140106107ae445800489080204112001101100050a66018a20d0801000108028001003000822000000b44082040a6a4380000602004c200089040092e400a2e2418201ae8281000849103440ae200040823490422260102001004402000000e33240283101051ad00340808b12010804d0a00444000010084a00704099800110822c01a40014020580000c1220095f428030044041200080084030a08000010ae32da9014825228110630010a0c03048fe18dd018838600000200e202068c01c0614844042800380c1611113004208800010748f5ed0400a8422002040304c1000d44b1402e4001008240341821185271901004c0010609100045409e00080c80a92000000e007d31ac150e1e0170000021085000001428444084260ae0400004e05040203210200a1c008e52042543863b71680201400406d18b60ea4c4a9c1c200811200402082881d2c0001c1fd103480410c090a168120404a42097c5a000d23000933414f080004201e040354000000245040601101d00228000054a004048c70ca0824000003808504004b40c22c300204130080108a20841002c081081866a40624082b582060000190200000125820202a188900626202180a02254004368002002100402480040608344000904004009004020000202000808210e008000898020062a4129001a2100940c8032b38986110080ac2400048233130d00290443008021582bd204805130483000300820e0030a100054042ed8270e08087294000a12810442a82820210310a3023a4d8103250082002c1094800500100001806700c14e0000444040808080d80492c5d101440100010030001205d3440c0822000610020422000101040522013200120928081801242809720462800888526102011d0031209d811830000007b70a622350021a96e000000204842240d5008033190000092600280022221000020a509001800920a0a03812712202100120d48210538038000800a8d050400110002088000520008408608188e3ccc0055820400b30200084c42a84248100000000380c8241a010d11c3c03a0000240000002120252810122402c14102000000020010000d478104212000a00180],
[0x9ae726b6bb19f0ea7453ffed01b876038c8cb0e87fdbaaa9ffb29a39e5fe722bfaf02f8bda6d0143458927683616de090037a22502462843de0ebe7ef6edaa259c85e7e40546cc722a7ce04018b289706e2aa0751caac980a64c72a0da1814d0bb60084b86d3b4a0e82f20232e52cf3f9ac8962320ef562f38b75d37c69838199edfd5d3fc81fc39f07e5d31fab037b7dd7ea07c52fe798eeee1a0649ad5f5cd19fcb7df5caecccae8ca1a4364b70e834e72ee0822b2b08341807f3fc2b2600702cc45f7db675c61927a194190747ccd38d9001d0025420083fb57a01d52b1ca1c8d0c29d9115bc5a9111765df236c53ded65deade71809dc18594081ea9a0ae47bc4074dcb6ab59b6a2b74ab584597734ac567e94c000cd880482ed7a7a408f9187424c0cb0d3ed864312ebff0e4f20447ba2428c8d419bc97dcfae29a6bfd2262924003ab6c8898cf9112dbeb3e782ae038248bdd21f84820262092760ee40fe964132a273fb57fd209cbea979221620d427fb6ba21f6c6aa305e503543f101b7e7d523c2c0a993a5b60715c5f0e933641143240c64a0cd366dc5e413fa28afbfc0f5b1241544818c9620e0c7d43b210e809a92b346930c4f1109a1eefac0a844b04dfde743905d37c4b6d0b43831125472465cd4dcbcc534625150b8968bb34ce36fcc770d6c8930a41ad5b10182a0f2ffce30d13850614cf39b4d6e1edc4c4008e854301031aedc88fa3fb050d4888848dd4f508595c0b74810a26c00dac1de17c9043db88b8502236cbdfc0dd964fde1131eb3940917a850e0ceaadf86c4841be103abeae35ee50a06b227a31ee8af8e97971230b97f7dff7720841ca52685ea003266179f4e310f482a5c209b07aec343adf67273feb318b13e4c312cf9b148ade9d53ce394acc08f98a08d5ed91384a51631248e7f0528fd1bc0a9ef713c9857800fa73ef6b8eaa803e0651e0dcbfc68e1e4cf08da5ae7f172cf3be5bc6186281f136c13d748020f8735e3df2b9b71d448d53619850443c3693149d65cd941e3eec204415a2228232fb5d5a24d5cdc16a8290445ff2747b74f1800d8b0a3c54397d16f372aa63dd97fada44a34e3d4e76540107e4a9a0c8226810449202e40f7b47798dd17a03a184e05a3565ab51edeedec30901a230f3530f0208c5e9d5514038c49e80b6adc0c0ea540220e125cf4a0178dc7c282729dac15931cf9c520ea1251a16424a6e804c65fc94752d19882954339c49920463aa8001eb9e6bebb5a0d80bd053c6f3d200eea6ae0d0548aeabc91242420c1b048016fd1ae129ce71e5706b9d4fe411a5ae7ff0b7862096509ffcbb96b316486eccc9a3a1864e005de2d428b7ca6dc51c411707b283967e2756b1d013206554b481c1aed57eadffbf08a1366794d7217b5d47b0c743c7f05630e303b207799ca4fed17de5c9,0xfce536b4ba4d70eb740ef56581c8df038c85018a6016ac9cd483fb50401ec00419a0c970d85086836ef9a56c6693fbd500755e07cda03a339e42b29df46d68a3fd056f445182a2022321c1441cb991220c28f292a4aea188a4403aa2b91c045428e0004a8e9a36906223c0dfa9808c7787c8623611eb572b292b49a7c6907001b0350918ec019434840b47228219301524402080c220718e10030dccdecb34841260a0d88c248a8e48d192416f8d08400213df47c02f28254b317328b630052ff3a59e0838dc50e58c1ca14272eb6f3489a484e504154c07b103d6ddb747407114325aa0619479860276ca7d3110c82eddbb4febde400079d801920e3fba81ea23209ba25c7622405a9e8508130188c0219c126c66c228c4a82381ac6b11194022560644f1504ad0871a128818183a202814de414469c1252e000850a810ac072f89ac873005238c67cdb00390708d2870d006008c0a034280211e4054142234420331df2eb3dbd7ddf41098a978339620ca26cbfb82187c3da530d10b030d2049c004620d03b8a9182d818da0984e20c906074a8860707f1771484022a08683308909042ec011a41ce000c60a225b3e93eb0b01a083d2229846ae1d28ae80010848da003fcb2534271d622ed53033090800241fd801cb67b3afd8112b3630bc48e67b3d85fd40c016c2f87243041a0460c48120c473ad167cee0d7c0680010274a86000d56ec120cf06703238f5054048d497a820c87f58abd748a202500404106430403a50001f1a04b552f1c40c8887d2391900150639a41e660a8093006de04147f06932c4f3ac12d46a107425a197fb7d390006db87f0e42740624bc4005054486820408ab4406103bea8801d200aa93426e7269bbb6190684cd028a5fecdf543c5219b50342b0705f443644478a13847230b140006d47b2f014c0682500beca604607262db46b1ba0452084994f54fe4000f0c9a07d0a247df08f33445c8706093cbb0f87863a43008530dafd03bb11c35a44b008e084acc46701c884858d88d3339004435001600326848a806136b412096350909ea96603880042fad0b14280916074ef6582440d3f016a60cf6a3502fb72093a9aa938e13417845c006c26304009031841645ca88999cb5250ae962771e8344000a8c805248041e898a152681b8830ee08f7846e73328884951aa01c411685c5a0801a81e485dfb0f5a1008214574684b44a707ee20ef96b10b7180795766002b812502e289119857421a49f20e1b418ec30175d8690534092136ba2109b268d26f906479810b59696a2e0da07002bc6c0b216044021692415828ac0800c8002100895056aa4bbe1ece1e2982dfd40b047adbe06205f40e0acdd215686ccefd6a11151bd010360e08201cac08820647ac03815bde84b0c7c165a15e72c3033253298c24121128c548,0x4c784e0440a66324c1a485003c2a82147b874d0080043c04c005a100000180202103d43022140c092af20654400129c013415e0dc5a02bd889b142010800d4d24120002120488a1d00860c2c910a240435c5105a90c1540843008d0d482122285a05a0a418a04000875034d89086160849110236840c4000838032e0201000e028b85ca416a001a209800badc2aa63d1d41a839c44d10a108c82822a0d120b26a1808800001000149231800003080064a8640569c3318cc52cb4b89228081512890a011c83973101584060029dea90400ea276a000781d2c269088044ac5219352336d93004000680011040044b8817900c0b00100071c838a08248004508a022be5aba08680910f8d056e0c84f8153ac6021403c24192498280b009c5ca4920118660100461815c0001020349d888b001b443480305000ac2250f5c8a2190702aa0939748010cc4204c32a251502828670f05c01002238414f1974a88cf92500100d0c950031c142a070200489011e99042c0740805c83c1d8434561112015063c230d14348050020e0e0ed8c90400102132e91528001700ec11f849d50105505414804cc1101b4e7099ec040c26388106c908008188427c2c62607810011080a815b212b0816982003a012a0818ca6c0c008040148243248c05a80247f0a0309dd8cc0048508c79fc058011005212260c00100b590c6a8a90d04000b76843a418820022310001e20c80059132292f46343118b0a402602f48a8bdcdc0428090ebb05bd23b076304a43c294c069980102f10a5894824c11478428b4d99440ea88a04c0351000084080002049495aa03b40282c40880a41be2f0508898baf7a1500aa45736020c001e170000273e720d6042675431d6598ed41638900080e08e09e946a43102864a0e2085422205c6a078c00304808092021c6a2ad6317c1010242624240002c6021c48349ea18903050380889100424427fce2e670810ec36e3d88803164580101e4a432b00c04300c0c0c02b9310b0e030f1fe0658330ee32352203606c079000009402000307329105302680085610e42d441830228ac43000a207f0181ce1008a122228150490402402110b0062940054055e413001e215f70a0000b042f31240087af81305183adcca0a8220096c46000618508002449213b46e832003a09c0e004f0026241309089b7c5848152200f20294808080651000044c18002118e20482abe800009030420a0312439d2d9a041404001a703249601188888701411587202484842042b08f8173611f55a910150470a9f90d1629f121511127319fc280020a508880050e00912c220346c17f10412c0160d00102a0e4a00021d0fc16001610bc0081988153840088020008006040080024014801a88205560009b5030070a48008082a3800010000004a4542c8001a1862520200,0x1000224290810009050800000002004101213002200012808000800001d988082100b004900e8810200018b200000140881001a16018221a00100080000000084270082041000a08113900f54168c9991880000120c044940219084e04123441290080404659c112b0a0650280082000611c8422114d04445871e21e3804100040004292183000940844a0100000802050b439d0704a32149005081c110b8100005016140603810c0418008c000001081000421801610400b04a4d66ae20d001440c10c004622800c42446c01200d44000204000020505d682910502000402c8c000c9d854d86ae08b08b83892a00020000002018d7020000000000c5501580022413737d40220000c8b1116a0c00820049100401c8823a9425802621a6302a010019331610a21200a4340041e4505540213c2b0202440140000000010000c5156060a0ac151216304fcccf2046010868000427947038f002600283ab25820c9c000403d08000020921a5400400080000f80004602400c031082b402442a888108724064149a5d7070f022108224c14e0280c1806c0041800208010270a00180435000142025312d01124800104420483085134c010dd2230908041a0c23040e601280001684410da01350a4243410c26000002003098181120220000529cc221f3190a0a213000110298428909008004020450443834422260220d01000108578078103105841011900288d51009862062230300001f5f4902444bd25687635ab80e486ac18014212c060a2606f42d01926722c52282812051132529b182209a12888810e40006940291e04050ec280400a3dc9104480d0b067396e139b588751a188054b1e59d0a28c6c818e55e0097c82bc81182011024d14cbc1e0040100209494e0420429433f83999032a4b0593d88c104dee60a000540284e006834003401382050010500088029a9136905068365240028c8803098027810409b003d23340048a02201811014621800406828221c084004f150400009a1cca010d4acdb04c903c08a4f500385ec8a245ed8a04b77beb886aa1c1a300878313c2c03403088144280650242500aaa048682109450cc40e902bca5860309400d0a3ece040c180e12e006a08408541e26b80122002416c7c8a000015c0090a2010c809440180101b184910000fa0021000113280502082162020a184800b01262a008a808dc1380207802003500011435c03480017b0a7ac220084504898c442ea04028002072568f680080081520440102cacc03c001060a28681209118420000451082c08a1c1a0a021000892909000390880600002062117000861ac3a49802c03c4c33df8d2406432109800302b008605088019b441451654e0004169080322402040000510030008000c8042018552042401c02151cbc44011753510127200306],
[0xee67568854a66e66f68ccfc3b25ab29f7bf0d412b0b9004416bf8153980de3a800c59214109084e69c739b1cf97fa1942f0abfccf0be9bd088a40064c980862780e6f40054054860218f675c038221c1224c02d02487546907010d65e3364387fa09e000c003533414e28201264e02d88b006337144554f3415820c6001460682d9a084d046083ae900125e78182e1fd2fc53062841d179370220d0b8491833bf79a0f014800449c3399528172520406a834057d27d3ba7b142dd283fd2e4475ba9237ad471b419b2b0c89c075aad08862bb2c03b89837d67405c91243ffa7592d3641967f225729821e24a369dfdf4d0ac7a101004efb115a05939950986352387404634d0df2d50ea758ee2af730ae96d1f21cb6c1a9547aaeb132d470e9a46de2bc380a31366a8548fc884195391d99001b4d888753161f0231a9d6010069a56a28505024cc1e2c45109e79f880de90072a041b013a81479cea12872f6da149f0dce34f59376921250103e06b71d4a0520275983a1f2c0b13cc2034e4d5ef4666d2d74b5f6db42854de7b9283734e315004ab4e099d80546c52c0de6946040e6447f2743515c0f31018e299a1bb809e49831078cf57ce58bb05022ecfe3000c5921be4b66aa7174389931e8823014f5832c0b554d3cc74d103ba224863248c521d9c391c8d4e70d311ed8a8e42243002c8d6cf473ee98e88459f94f100006a100e09ab412c496ef0e58186ed22849674255b802c8265fd5af19cde0a7b7b43a063949b878375d25e88846db644672b0250a45cec06e0a3d56a10b0b7949edf73f4d1e6196b28c8ca2364c15a402a088d1408058f6e236ddf98491926ae9b55ea42c5ed1a69fac99c01743841c546f24387fc800b48c626455518c546ac400214cf7033812507714977a8aa520637f4411afc54f7279736aa5b70dcbf28198f431ca01598740151b7b640385f480041714890d15c40849e90128037e0248a6033d764d5e12bda4eb56fee1994fbef8832fefacdf77922649913016e3508ca01ca81cd320b2cb024d94bf010616a880e7d37da0004fd97cd40a8c38930c2ab3208e5fe3e58e0ceb06056924246424d77e23fdeb9f669354e5ecfacee500744ee3f2822d74534ea42cb280f05712191ac0fd8400c0299cc528939870c0a81cbb513b813320941480467bf93775a55b564ca5c1040a9403830ec096e246b6cf04c88ec6b985027ceb151223bae093b8d0d6d8228434c86ff99f1a06f20515082248018d925429e39006d4e5260cd12df32bb728a10a680be8965d8b5487717c7313082201cf3ffbfc342a0210c21400890a9301d4342ef84d3ee2a541913a1ab225269460a000c0d4995e82dde0f62408b0f19df7e6ab184f002517505509d0070d7d973ceb4f9fb944d280834b55eb3ac81d7650104b43461104210027a74206,0x3998c13177a883cf04e6a5ab6f57e6d0ccddb59c4edcc6ec067b09d51a00c2d48a37da3460b124a0dcfa38a00f6db3916cbdd4e04f076f9c685c4fe6c31381122a44b3bc827c9371a9d1d56f36016245a638327254c8d4e887b2bbe4ff884ea49a79f63340974784945126dce0de927c91150fd464ed4628eeaa48cec7f038409ff8779ee5b11d6020d2fe4bc4728830e332d498fef37abec8d3986fa9b73014cde3f0fe1227b30fddf7765c8446e301fdfed597f1c36e692f7f4a05349a8fcb7c08718c44b249024b619338059a0f16516284bab8066cf7107996e7d70f3e9db23660f427d41720430f3caa655107dfd691fcebffe22a7c67946b71ce782be05f33efb7128962c6cae613e17c6754cf8da8b38ccac5fd10d2eebe4c381008a7d80deddb3721655e872eb7a46d815cfaf75671cb541252a58e82c6fc0096040c83258592c5500907221e2312d147911c836f5b65f68be121a162aad92c94c26a49a816836092ae52d60456c660d2402a6e86fdc96be80083a55e3f81e58820df76289bbcc03e080822d4ff031d3f5bb3370af8b1b6a7d4b425fc209c1f242cd4781537cd403fbc001459d82bb057b86d8407ed1a2f5b46a3d9062535c609730eb6197e11bf17d7738f077ca6eb6faba5c1202008ca5cee911c070b85ff0f45680cc02cce3dc5411f64e25e9cf474c94162d90ca700a001b030c9401e26113a04c20830185db000d3edee06367fc225011242120ff45d7cd77cbfbc97418e7e77543e80f7f1d5047cff406f2c429fe662f2f5c882df5fe45f33e3fbbdb1939e038d1aef3ef9e50db0fa4dba06162b6b286a2d7fccf0ba6fb1243d13cdbf8899a967041efc751ee37f8ade5c478560f0e51e0af0052ffec49855b797ec434e352ee79ad7e3b9ace02bfd7bdf98829616f7692f2014a9fcce0d19721826539119e9af18ad0d5f5faff33fa17449602aeb711ac7f05dba0f3a8469091b98bcf73747cbc65ff1285bc59e889e4ae1f1f897d9ca7dc3ec53061e2f0c440be6100858aa88c01f610690acfb64f44f890a4a001c75c8ef130ad1a759a41b6dc27e74301bdd678aca98a788ebdc9335bebfc7c09a9fd2fb4704ec8ed2f466eb26a080110d740880be260ef9accbf9f90e948ca46ed3dca287c178dade76646d9b34dbbea297869e0e5ce30ef39a521fed11271396a3737f57697bfc7bfb9b9ff10074c73a98545fbf3e956f1900103272031b236e1170c420dae82cb67d121146e27f170e47a9c6148cd69a8e6159419aa8dde9e2f283c81d0004e6be9915432c3e73305a1ced021616a9631563ade76cd61d008adf4b81d4bda669437be1260be51612eab676b470a1f084e560750d96cd49b32326f624da33c81cf4167d394e7a51a97b1de0ed99d5dbd281ee8417102cc6ce4a25a387ddfa385b03ed8a051ef37db9ee,0x83c2950188425020ac032f3056ed5044b200408eec4602e0096446a865f25200a29229c0d5c5291426040283c000c66ad1c00218a2614c29471bfcdfb7edbc1c9ec92ee1004a048f097af42b81e13a9de0134d2f9b5875e03d3c5248942b9d1764e02fe7d23680146d81e9a39049ad1024dd1e51e986422a3810c0abe5e810901341d6b820c052b1efc89c0a472c70060a81a05c93e46da1a940b8a1060480004d9d73df9eb5d14a2ebca63eec11181df71d1ab2c94845c6a686f24040047a241c4010629044b740407b3d6091650370ad8bc01086c40b23d1020041b882c220e5488e50bb1225326950d910c2ad20cab63cd644038202e412486e400004dfe444be9bf0fac6950ee07831135000831011848db04d3c6d49cc5c5415080e544a047204098cb8d02474100151f2aa12a522bd428168c9cc20a5dd605a08c5d3e77890492ca7d59ca0d572cf040c277e08f5981955c551d5639102aaffeb7bac5bb347224cb27645810a00fab80a849dfb9821dcba6b9207476e03052896008b40205425dac022a812f10022016c7008918b513d1492182a88a1ffe507055b91e415be09114f08b019c4496008e47866356c15e46a9b00a04045318f2a9491834d3226db29bf10f40897dde4e7008c18ac0a34c2e42ac01455e24ea4408b00480c3000244c421193b7080c81aee149108427e930930b0f506745718223d50840f143029d620a133a5b30e8400426e857b9f4080947302783900000c0202331b16ac1a739b11284040480485bb8226bbd1c44e2b3b0115a00e3c02536e0a6e0f4bdf22b302096640a08042430a4403f1fdfd0672b1e290119b2e9c1252a664486522002b20308f10e07b16cea321da31a81f945a499c11bea4f9a22a3030b85c115460945192a414d8c900f28197cdb34c04886e81ba389067f208c84485d088ed24115531044529844c0a4603f215577672f21c2b236b6531212c908d3d23d9d5a9ea92ca802ed46be1063f59f8844860010428581060c0cc50523a5dd0df7fbf6fb85e0206821a1d192a940c8b1b95f7a311f03796521030872c9d14ead93f79c1e7d20de4a577110511ac0516f1b160109db18d0418ace09064784ca9aa519813829d580130cf0cb432d920180d605a65d007b138003629e45a9832d2f12c05ca625cef005038364b9ad87304a024c04365126adf489b444f35b34d9a144b8f3833224a2788aa00f280d95814b44f49d251b8c51cc46b1160690e829fb86a6e3a20462e018c4346036008b3910b4e12713fdd148f0ef922106aac500788204c1280820720142a440a4793083e06298d33e2dec01507911c0d1c80f78069e4148118002663a5f8c3b5f217f00032cbbe70407cb0d18344241f5a0202520418491e81c2d4010a420c7a874a510249215b455c28b68e921b110c4ca9e4e54c0bc30,0x8202250b9482aca4348d00081a08a0b0c8415600113b0050d03b33a6476b0043000c11b2a448c8828d28000106161140041b4144086000030000200080042a04100180200840a9056010b046258440010c515480730021aa84149144015220886040008298808438222182e10041d49ca2060261418b900434c0654380c672640bc0802161f00060909016000818710000050a0201a8040021343cc127827e11204040084002c05014150001ac7ef020a20224430a229a1408800c61441b08ba0082212944af4c505828219845918ce040041041a504404012ac02201110c8552f76d8dc0414050080722dc9030a00020a3001120011c13ac030030944984022bc1540da4392f581e96acb88a0913920c16466c20c0100107228801300b1b411000038611498ad17bed22251818474214e2b8481352378a522e0001907a6c0293a9a4974a814114112590b21450e2770c20e02828520a5a1861052404c45230d22c518340a1525008070c660501000042522240904808e001d8ca8921580220520022010e50030110841d0e404494200009c003257394628c0205388a923b1be94b2008a80148181000a6070c861942d2da1b34045fc7121a80008001480c3040830000002b0a7248620310e0002503c04c35ea0008208832414284607680b4080018320f70484894ca72431d0136ec90128c70071085913024a05c22c7b90a24086018d5a9c104cf0688788020b040004b12800c80042c82446ad09a86420888588002a018485a25053041c41010059b0a484aa0a0168020120c42400622520050c917451bc520591b0411e010f403300014e1d014c00102227ac0093b440819da05cd5a4a00684433818132c1ad30c3ca1372b48002a5e50824b8e0883ec208e392d483ad06c008e055e3c369c01037f0130a00121000996b0bf4227834062442a05a82a8420b8a0113b44c0b009a504c34ee0140a9c3bf74e46c000a802c304241105d309001e29c00381631490f41ad027b11ab61328082960082092640204c5c4d93521c223c5484108941d3870400d0068a00004708e406a040e40505c000d81037f032aa28a8208bd08c415c562ca725047100b2109025247137ca180e03014388200254044627b72049505822a0188816401140985274d6d0600780595a600d60a455932452480a345424fb80a6c968883200230824cb0ad00027006700010000090860c0c3227b1c1341219043413803ae40287902020318716944f5d610160703c983d82a04c72e231a4060002a300d11504e489438940101823c5431c26124211927c08496501abd6464c1e03022ab8786200004701112401a23aa903180c0207806201aa0b418d00c0cc1f816a202da5c840301896a1a843f60308040cf6c5bb76001802002086832c312010000004004a90834000009004187],
[0x2f7e3ed63c0df09bb33ffab18952e26fad8eae8180ec03626b7d4898100199abfe0bce1b021edde90573d65d69f60dff07188549d27fc3f658d8c27043000116b014852964c246412006484caf44e84a8bdf55e9240abb02210825b04e4110580197e98f04ab7da3fc8c03243e2723928d240830c4e954008028575a196046ff2eaed4610dfd840b7600acd8b96f9ada1987daca6c401942ae150ffaae937088089d5007c20112690014ff1d8451040248e903e72edf5d58033abd242e5b74ab2917e88a6c9a61760f83c92f1e232bdfcce8c7fd59488953dbb1decab2e4ea9c51044b2626e9acb50ef6ee2cf9927182b7114c594693c449c3b43017b11774b8a9cbe1804b6051145e3da990181da88951f3f5da0f25dc08117f2e891280badcd28dd5a7d14f2b40997237e6dad3f610aabe5538b5b8bc463f93846f92684330b8a3f890c549ab82393664aa56cc4d0524b37c67433af15f8698103153b4afd20f0a95f9fba80b7d5dedd53b1e00d796deceb585d06bab5675e504d128026b5909c05accabd4c6dd026c9d095fe1edeed50fdf76879b27ef610ef52c1bcb12915519a088ae9a7350c46f7fb4ae5fba24ad226b05196db4821fca8a60373572734997c2c52fa176bce40e46e2a49c0211f08d33c6bbf6ce6c287f7568ad0600fbbdd321a507ac43379ed9cb0aab0924c1a2dc0302a81057b8ae72007ef83f5634587dba0572ff64e4cfe729ba3927b27861f9f9c945c12707ddf3a3517d586107f31ca19c9bceebd5ed312071e6f6f2f6f6d8a6f42dd471b1a7be3a0ac0332f84e8616fc7f6e104c8332ed6106af425c5756629a20ea1dbd32ec506f0b423582d986c5fd2cc949459b578303ba14c260b8387c891c4a9973c8e1cf97e39aa72c05465d8771e6262a7c3e09d5bae5667e2858b2251334d3fe7d765883babe7647108c1dda7fc52ff7ef41680a4b4536ac61b5b6cd0f0350cebbe54ccc1566870f4020862060812d13e93deb644c36d7c51e99335b1097fc33f8dc60a9bf49b040503754bf12b0161ae87147c88bd0ae9aa14b4aeb9946db71d03db85fabe1ed4d53e65aa5d193028fca3a3abfe97dbc2f4b1bab8fae8feec9f5e9daf3b5cdd82a52de02ded9486bc9da4d0343ad855a975026f44bfa9c6bca9a2ffa7bcae428bd762834efd7c65729db96be706a73ab7bb0e4ddd43b11e1dc920c063c7d83311e8f5aaf6d7164a89a76bc9dfb320e0d91030d378f6bf05f79e347f46fec573172e77096bb88cfe86f244cc7af7e16905fd2c4813a41ad4ed5a511ae06e1674d09b9249c40c16525a24087722dbba8ff7cea316fb9d26177a1c42ad7ac63dd3c654d332f88b267baf696efb642a0d8fbef7cc5612b76af135250ba75bfb963aefee07dc00175b42086b2bd46188ac939765ff9f51c01cfc87b51d320809627519a0,0xd606c1e246c58c65dc1183d6b37534d47acffc5ee107dd91b74c6c845b8945e45c1d78a0fdb880f9d0afbeeb169e98f5b67060280d0677f3ee2eb968fefcaf25182c6b7092b4fbe2a9789c7397b846947019fd0674a30c29a3c1b321c92159187df900fc84e226bb7299b2dde693288b09cd9df0ede714130483da73c1e460899a8b777be90056d9b60e8a127ecfd13a076aa45cd2fc7a9fc8569f92ba8114d501fdf6ff5aa5ecd1e654ac9ef0771e9ea9efe2faed92c07cb71611d4c047c9193c219a46600f2244f4d30c3117c18d7583dfc05884a305f8516e494db9c2ee04c08009a04f87226be210aacc554554ca5babe82ed68ab5db2d504e35f14c7b55e2ff34097409f3cd50906efc298c891bb39643d819bdcede317c6f19c09850cc14a16f69f1e9240d80303beada8656977ec903829a33aa3e2cffab2efb23fbfd78dac2a8bcc03b9803c8debf201abc734df2ed696f41d163942871955fa0d9af480d694a87af135ac1f0fe203bfccefeeabd1976be331f44c054fc225ca0a14427527e6ecf42c6e7c143611b0c5985214c1704f5c38fa336a0a064a4da0c933c81c07881fdd9f05858280600eee27e4ca406f710be2d9decdabcf8aaa99e9d072ae520093e474f6a9f36d9dd74960caeda26e6d79652c3ddfa79a78313720006820306fe7935431609e46d19811cce5a504a80b08914104b61a8799bb3967933c0008d002b225e9bd9e0d000d9cab77a78a7e4226333d844e841b70a7903dfd2e71a4b2b42bceda3c66d53f12ecf3150a40af33eb13a0015a7e47eaa88568c06fa0b2f5396497853398ee4e52c35bbfc60b7b69f4615ec56c1d2e40b371460704ec1ffadb7978d79e5ec203c36f7ab32b5249b54cfb850560b32c506dfe07333cea518948dce6844d9e065527473e0318c52634982b914ffeca280230796137de595e906b300d57046f5c70c789fe555cde7d56e0ebada5936f4a9f990d724c250110ea24ceae9b824b961077baf099eb9d19b3e07cb6932b5a93a9a85de766f2be067d02912bdf9d80bdbeb71aac6de6e553871fbf18a5a243f580e0d8dd1093c4325b60cb61cd48a4be64c24a1c66e81073f64e69f8ef3b697fc78cffaf2d2dd4cb39cf9cc739fe7f7cebbee9b2c0fe0f4e4d70269f4a782eeb218ff13a255bcce07534c52457f0767c6fc8f3c9ac9365976e36b9b5b98ff7775dda8de86b172d6cc8f7673a4b2ea48a5d74e68b399c001c452dc8bd79cbc99e95a56ae5f1f4a15fec206dc2aee9a1e6482bbf670c8c5c0c3a05bc870bbf506bf386e5994de39fb53a630565c6f4f190189aa87a3e77d2a6c9dae82932df04d7821b455f0c8377a2686828aece852db78d25dc9fe6b45571d6ab49cbc7a026c9483e0392e3f8540ea95584dc884fa959fdc245e8eb36de65d27f9213a54755a8c3a54289ef9,0x49128783a2d15c890a0504e0a020d4405f21c68cf0764190f06e4abac6a7218016c5220d8c10355798e7e7695413002ba02c1ca5d1ee1f98a7fb4aafced3f53307c002c1429200d200ce5c0083704b0c84ca014044740859407d42e109562cff46610484004000ce36814c8319244714bfa098902c144efaef2b94be81b9023b2ad1102c041f21629f003c400dd4c71232c19858306fb6f3049058290879f07a1e222de69fc8cb2082a100204001220ac7feeb011ae52928ca0c288094523c0600bcd20b884454d10b4f6b86b18100030363ccba222aa8dc00577b951caa0600aba3348c03aa2519a6ed276b264e6b14db79666b9d45007c8319114751362b7da4fbbd44800b2e0c1ab90971c22f422cf51e7e5f29ee2319122443a05200723e8109ad0ce820213010cc01d24549945c01d700c4764011eb03090d024852a8fce1590ec3bfd327550a1adc946014e8a1822e282609d8288f526100c64104812919046043dc1528280caa1e6ba054801850e3ccd0991a4c1860ef3cfcf250e0a7429d71142f90582fd0c8e80400a0630c6a44058291858055e7149e8ee364e8e80a9963c53b4018325b0a0d88e849c0bc0109949a0230a3ab80724cf60a891cc2d6afa12918c8ba10391315625b0465721012a2679b218001caecf990eb9fdc94a3d2a000342f900fc28904164a8180c7daa746ce044270a10410d5c0b0103c9875b076877810e08f91ec3618fc81584a4a26804ba2ff844280d4ca3c3a9243819200c81670e140242eca04d9ea4091d8c043100412182e83fdaad0225813200883e2248af760879843743ba2a18522b94d44d4022cb03c0cb0f4657622785405f09ee06577eb46b58824d786883b4ec24fa13c4eb17088970e422dc543cb33a8b882f1450bb4e94745cbaaf318d588401a4972b1f3410018d2e511a281cc78afc302a9023a0042545a8c04015eb9122f8bf455c81459b0f301f91e8eabf9788d250b056fc010a0781438592040204ad94886239ac357b756b1b25080b043694f85d4c8e9c2a929d48e28264aeb71dc4a21c703277e241010404c21101000a390392000742efc0242c942c1348bc684152aa1df130149284a148038056000021cc39e100309042600699dd3069ec0708de80690201cfa54582230ca185f85709de06096dff396d607a3600c852d8b1a4c02a415a8c0105f40225b4740c214f01c83f20c58358718144b87851b3782cea1727035306cc4983820188d3b684686cb111542d79860600a28518e1944821ab51b5b44ea46182820c74801480810449243120509e2f62154005126a8da4f8bac6c90641746b64e18538c67b005201caa7b1269440d04004200051d1e0460c0402704e84387c119f0c2ef82c0ac50e03bb7eaf22c6f98a4442b252381010004e88381122c5c43243bbcdc7c7142aa7c9,0x826ad70744d26a04211baa80f470f893da15c0a22ce83aa4e0888145928004f08ac30c0f0238a82282218180029e0ae444b43a2502801a0a450144030212900842027853280e08ccd08022237480c104040012eadbe8403652b60a0ecd0884200209d631aa10a1441d5080170944d0c0200112340514aad4014944342400614048104c940c82044188402128c12280801002241074a100900014a0084d3000284418152000104145f1718061091ae542001014061270a4cb30c0395b44aaca789eb83368d148809a814e29047040dba55ac12b26361556762d52a0360c204d04854c809a0e14042a611104810e93005d804c1998672e89b4108a25c98ee889423000045bb3bf441d9244732a84d517951c0018328d4304868c45b822b39fbc4b3628250e2768490cf2d6ddf096832e981220a547a88bfea08ecf3e2352485570368003534414084e0a0c033681c3b0dd53d0016d11420ae74bd4c5693ba4946d48f3a16cc076ad544930165441fb24a832a18202d02e438822580b00a19885520341a974042db02002d372a70ff372dd2942992c3624e7faab4e9a1034e88d612826414320672e7ca3005d03113862d52566027a5f02b18000799e308e170e0292181cccee7b0450f46a8629da4698a81ae85930804dd219e50028006000cf36340edda5b82c0226621319ac154603f1021583931903d821ae1b84019480400611a03887007ca0e10400389532100882da1517c7119001abd700290c0c125b648c37c0089850b1e4991253b00059126070150a03565f245e4005c2e84076cc9105109dbd011dc1223ad93840912fe910220b923de01068013410988898508d2d21c401f1a8080290a075ea07926c118080594010242afa63db5990a2a146cc8c204804094e54341a080347604470136c4e754060ecc02aec30c90064c549086110a697655cd828c192551afd2204188d05401a837b4a21e4c5a15c162440e04c096f0f69124ac7d12aa8485131a1a2606c6b8c06b28a000002b0da615869c013d0aab27ef7f44d2011f52d13521cc21308ca860600037874a8821f6c007d6442c0e429c899403d5b13778060074317342e1100080b68202b47f6cc3e883159063145424a03333507b86201c30502ea11196113d98010027a405820110a0560e60128a60080c4989905883831e46502099b97b0845354ea2cd00840a09742d0183240c418cc8558183f50060051805106ebb8788c71109e142c76460909310052444229468630b8564120c3182fa4d8022a426459430c7b3c310345cb3908798646889f18297984c013fa1090223a095131e1106081680b0c2b81ac8864a99621008ed010b305205bc477082c29802010f78b200b0680cc0016d127d1bd3030941803157c0cb650bb1062a4c080e1eeb02480ec5800094808401012042b102000],
[0x1feb5e64a6c62314170b7ee726b4b23a57ecde09d2a0a44b248a3d13e5c7a18c33a8d4352333ff746a7cc427ee2515ec1740585c34d1ffa4c9a80166180264ce47e804f07d45443087a519b39fd7268fb9418c3d1675480678a75d12064510bf151678e07186439f86ef2b0c578f604a2443b5ce466879c5d58fe3ea79b7bfbf7c62984f100ea20ed061d86ec704a82a6c1cab8f2bc1ab61b8fd5ea3c3d7d891d90500002169d23c30c0379cf1e9c9d856941ab4d42e583563313c4c49cd17e2a476c15a7b22f906b5c07c86bba5b017eb50d6412ef36918da8596c9e49145875a4bc36ba4f77e87f4b8c963d51296d35d31c17d76a09759dde353741a7bf5df24d4d795dfb8dc01d81d8120867fbacc2fd3a5c120ccf7e7a617c6e807c00f9a4876f0624466a282e4af3716831bc181d8977eb917d24d4dc37355f2b22b43fa6316e2b8e89a7ecf97dc5f200353bf13e251c61449a88e1c96e45b75bb25d00ecec82f22711fa99bd84e7da655248e4740f7d677a812c68fedd00e8e2e53c12836e041d19bc84477c79e66ecef6983c87bb7e634bd5093022c118d1e415bda24cc8be2c88dabc6f38519995da66c8642176d60367d1eff9ae05cc8620a6f033ee7ff65f32ccc5fcd6e247dcf31fbe8c15a4c0f9c69fbea4231b4a55e4db0494bcacc1a1e40b329e0fa069220833079b46a9203180354d4f3fa38af45a9be76394f682d84c67f806bb06d147c461fe31e2e3e2b8320a78afb0649ea36dcc09fc195b84b526688c0a1368b8e0fb077a885ad59769d66446104794c3540153743acd7527d189470d331668521c0abc0406cb01e9c8011c7334005e9088fc4bd5b8be0122b0fba6afa67c00f70220b9d6385a301842179105519324d07459862cfba3c372cef8d1725187f451d68d8819decb651a8701fcc917aea07f5c3925f0ad76f077edc08d7229ac5326571c9bb9b63c8db7f719cfbcef8d5cb817e52edce8a275cd25e61040300ceb17f770e821c1fd3877801208c73fad711bd04c3d7276b2e1fb2e23f0e2640254218ec2aa066cf21bc6132ff002174bc1a28036ecb30628c1fd808a0f907d97d9d90eb9feebbc8d670a26d8974fd0953e058059d524d7840401a087d04b2b2b8f637d9cc6fe8bc6944f17afc42c1062ffc5a07c56e874f9192a6bf062b21fe7ab711dd181762eadca5af8a57fa0dff65c991c6ef0134da86fd3cc337540026902be64e6b5cf88300655737a4b28a2e4aadaffc3c9a4f978734804f6f17fdd9b9b8e29e7cf72ea51fde3bbf4c4f98acfac061d7a1ee351ad10c4c1b38890d818362d407b10eb3ac6e1a2f227b5507a3c85a5caf02206b70fca02adb45f6ba22330ce1180682679bfe4b7008b664e2bafc1149d5849bb37f0e2ccbb3177a0f3e2279c137f5bc61d52333bbc81cd1c0ae0e6d5dec55e53f36,0xd3c5d50679b3935706d966bcf77295f94def2a20321047c85568b0c7ffeea6e8b5aee8aa19ec813d2a14bcf6ea7b8b2469e51ad01248ec346a4a3be3603101016c57ec7880f2b1e1a00b81d4f885101d74d1faaa084dadd8b4428a0e9a384557faee4e167698ea38e8e35292770880b612cce1c25b9b572aaea0fc0395695ae988ec7731f875e59f9423b22903b1c899ed5bfe667ce61d0eb92a6ca4d6d1dcce39fbc961aac93be46a2475426ab11e8743f2f612605cfa9aefcc8c1fc9bf94c1a4e5403044e473dd179275d8eb6cfe312716911c27326baa3306f4f0654084ea3bcc882433f60fdf90082959fd59e7963d64cedc40d4765bcfc97439df0d1fecf08cd4f0afe2ae24e2a6b0770e98320e2843a786243455fb8597d8928222793e7fd22d9f06c9f83e6ab4d4e2802df9459fae3cef5472aefa3ff30240920a2f4dcbf3c9fef41f3be3dec47ba02cd3abff28c0de35e5ccd55dd584db71f72799f6f8e99215e04a29d4dc82fc9cd93e9c534e50bcbe94b0bd8ccf4092ee357e4e97d1b511117a10399b63d70c19cef9a4af3ffac5baa599e0847479a03b415bfe00ed736cebdc75e407f50f9c3d0de7c4e11fecb2f12e776d47605b769f082382f2d0c7932d795c73b73984099b5c2a7dde105c271eb5c3c4cdd9c6e7fd720bad702d680037d8a05fb4f23d84e75a8a6584641f91138b0cf0296959a9bbe03ff6fdc10885a3444d9bf0f8c2b7dcf65ff65d99d78f70cb9fa753b474d7b995c91935c4a6b19d309396b5d6d3543ff533afff4204c32d06d0d8376061375bb5b11f91174669d9f65e5945e59f1dfab9d2130146bbb9f75dda69a1b71b1687ceb41bc7c29af2a5d832296fece81d6af78c96e526dd3c8b613b0581db173492733386b336817dafcf4c44cf5adc3d4a1ed704ca61477c530d5b11f5e78430fbfe7170ead902a2511f55384e06bba9175f75869a2a0f7a10ddcdc06a03d7565602f67f4eff1c96cd2406fb70e6d61daed2aa9c19c0e9dcc23ab23241e82ea82ced4c00612025228e860eb37ff2d0217d573b8fcf296e01f2a14b515125cbc037e67dc50fd9f1a39eff19677fd6750a612ccfa8a190e1e3abc12c0c08b3db66db9b17ea060015aaa06aaeee34aa33f99142f78fbaac01a16e5c15d37865a95caee4d17fe69278176e79206a07baacb8d8b82f3a5e2aad6e17efe62f266350efd023b6a4395f66e5363dd0f9b4a9fdd02ddf706f164060899b4e9e43854f74589eb1f20727865ea5e013c6e5d7629e89ffddef845c5859b1b4a6dd3d79615c9b884c76e85ef1238f9415f21a759b58854221a8b92a3c1cfc01ad19febf3b93beff75a06bdaf9167aeea7e2463fd15d15deab8e13c4e07978bf046582059def54c5959a1699c2c853adac2b77ee3966c44eedca7eef89028983ddfb3e7523d2d9f5636a6068,0x6462cc3196dcc2130d02e000009dc098b403ca01df4002077f00ba100180b2200d198803a240a488010546c10130e29033c1d61ab21004810574781028116328c2e63812008020ea8922a14809dd204126070080c92e5bcae092dced4ba2f10f487260b06f5b4f0ed280a18f02480a34e3000002ffbd63a78250cb0360542e58afc0114ed05abaf95e460973c1e8cd880a538923425013f202ef0539a9916c103e01a067c5a4e1f76e1084004030026b007c84404480b11b128978a14000c4813206208bc20ce8316261621000195dce4c0ac06fe4f95cdc469c813e802608c3972c6424428a320420131a6a23e9c16baca49a606cda90e65c90984016214380901681a18056550989e04d06300bf7059b9669ed4f304c204900187420648315809203035190491604c2c4578070c322143a00ad80434917270b40d44d612170389f880aba69076915e7402823c04007c25654274488184084e20094c86160106d4d50311e8804c18350178ec3130248cc169c870c6d121c00069a2c6c83527083253240427c105284311120388ccf2c0909c08a836547fc4865280ba8423dbc215702e30a2445843b062200e10490044162529859908802d882a8d160f590c90143e88a628c4d4d446d2e0ab021b98cc27901185050363fe3b8294214b5ad0901bcd1d216c4287c0c8fc0094f19c1b034e8c4c5c070a88f9f6901d7e0098203287249800910c41060c8a24c0800aaa804b0317510841035864382001e6684852804782a947234a610c2184a12b362734a0e028d7a9da190140d001fa0092022d453f0d64436408d8a9a20fc518ac6246a021309100c281100096119d72a1085c06053826b14b122c027407140812383048c430b70604d7102294230a84983eb558048b91eb1f762536055ac12c16612d280d6d219083001699c201806401206f4d79a28088408899046082211344c717281892a08580a0bdc04e86020635f1c1070ddc10d48211e22c8a84d59068d28f9a21927240ff5d90c1e26e7166189832ac038405502c06eb2c9e1660453023f4c45e8a94b22d020230270745140c001983050190c0909143aa3c00010449b68d8cc6395e21037d48ca21540039c60f6fb24d43640e31456d14698e3ca07234523a4c9500300af0d0e4c2555728160bd37c5f2c98b45a0883d81e37664103ab1112d8e04a19803c41aeb22e5e493b5c180850be3aac0cc80020cff2851d20f0b1ba8440b1419140f51b754180158990625901c05cc02680184f109c43141038640709cb138a4f83d83a114054b3f06506cf1092e0c47626acf6329c4971ca198b6d8040d86f688108885102c9b64a4db220a872a02201242f1c4b2416517a122820f076c33e85e0139ba4781f414806090990e4f280752ac7abd0c16b00029801402a0032cf4031fb847ac0ae3802cf,0xf9b96394a49a30cc4d23d1f4fae86bf6f4018186a14d72bd0015522452b744417b39254bc1c990071681a118ab8c2007d48822a15958118bd08c080457d822456041136d40fa0160036580c05f2ac0220b998726516a1a0103d2b0316080aa400009401c0068450c02565424070025144846841c000401d180004344404ab0003211322b062000500b001d0040ab4004473a04498202b60002010a0c05620228961872b7532085c10514923ce0f62ca083f917bb3a32314a16416324a69290a808553bb6c39b2120607de947ed7c6a0918a60ab2518c8604397e16e61fccad208639313410cb98ceb344d890172468c8c20f920a81334c6038367488b894c28623bf006f638992af2340090b997900aec6200060ab009b25eb4c1e10bd64968384290245bb568f49853392b8ae80d56e261002f10ff5d96e888002a2bbc0bdc0946e150405600499408200c3fd2c38c592aa8aa308077ef8d613b14e90198b88393d0ad8ac1375a0e59a0c8622082791921c0437cf6426fe32be204109258258d88026ed7f8bbc0a0eb499ef705673000e01437110ae2f790be621438a80cca930429ad54601ba8038c6214950a0316e6811dac070e4612150a081506430f0724dc189700125a00888e2a0388465860691d8ac430864a1ac0404400150c4152c689011e099caa87b2d956b194f0ee38c1d307317e5f0155502060f6213d901d4f52f8222f78276966cb230412ec7397566a4f0a88a14540809190785cc17f6ac8c6a306d0530dca8995198a9009449d842bd0a1328390668f4b2ee480631447e08b8c0e40b8581612652cd1530e4930c901d5cc04e39314c611041422185e210a0c15c9140819458d02108fdabd704c01836589440bd9308e9ac822ce1ff02c441eeaa047e80c8094a0b621409f3839b506ec1123601028dd064277a2608e84410d205485a7205427a1e1605ec64921c69e5e6c5327834540a2b80f809e080320610a200c393696905c204102b6245c02474c318c9d4002607c403c01ca014a68dc0dc1112b79a80141cc123160cc8a009302768080594ce3e0e850898e8c061c66cace82b062506a041a31d4eb3800040380054a04bf0001c344422006808d10b8470ea11914149c0c81020b0119d43b18d3fabffe1cc011a13b5ba2a43c160688628922788a4161507c1cadf9cac04e387121a91474380022744a0a0e6c88064550449c108f0607e85181140a24740dd8d3b114d114eb82a80001a3e456022c027ac31a31b911f2431b860008a12c6111882307810307c0160ec1b83050da3cef0e14c543441916781ef73bc4665f25463139c0610120213438cdcb415a1124b1780844e05b712d841b820a98e0045179b0dc9200a070b044490060866ff79d1e32c4b49728811d0041a2814eaf0433ede542020240f44140b24281000fc81],
[0xeb69698e1f28ffda3fa9fb641185b308f93723607f468af59ca43dbb01977774501901cb83727a7248295febd66e73cf1cda61babd6d2263ce7bf4e1d2c273604802385935ff4f7c53853653a5ae5aef7a7708376b917a170d3de4237782d5c137949f9dab751e7f9424d98d4e6d05b03a866a7d1f1e68d4615491e91867c3f6d32a89fdf307bd4afa2413792b15f9278b2727fd45a19d34e68c8493052ccd814fde1fb3a77a750993dd4b9e9f88f11d750f42240a84407be5acbd8a00910a2f7ea8626210c3334697dd8f7aef1d100f23a30eb2fbef91280014211840538f45bbf761f45d202b99e380935ee0738ad82286801020a68cef9a0c4ba1cae18e0d47c94465a22b7276a2f7ef52adfe4155b18c13d28a75ec440108090f048316dd366b65e27db16b94ee625be08a99319d8e577e7533db23231fd350a2fd4afbef0c0722461571e217d975fb4c8e2bb735152725920599ec4661bb75c85d7b262c0eaa8c045cb28f413c098d6545868c20b1009370fbc9ed286b02002230f4fb7e224ae8d3799f09bbd363011900568c1ce74fc25a87515783208153a0bce8235008f1d105c47eabd39866be993b50bb3cd87c91decb9fdf33a201c9e0a0281144748324dd4b94242635e28a3c712072610793ffe533b1fb2a5528a2a306973b984b37dfd2b717e6c7f61b7b915938db996fdbfccf7b637fa82bbc9f9ef3deebf849dfe07882cfc233ff195264101fa0421b8f8f873b81fddfd568aa6796205e6102ee3ba3bf26c5c9806a62454690071ddfe19777100b968c3201bbaaf59d291f922d36a10006a4600f74028120a30eb3824ac2148b150408b5c7801e98d1f448a03d9bc35c4837d76068308436c4237870a400b1233e32ba363a7a43e33b4d3ec414dd580751d1db336933dd71d60821f8448fab5ca14660a0321adbfc8f6f898c13114062a270d566c51e934a80d4b24e3a87005f08b8979aa5caeca40e89cf1122b9b1c5403fcf984200483d3ac200ca1600ebe98b21108c8b17c4085e281a9ab02c57232cb039a03fc7cf91f57e556cb075e202bcc79637661e808e83ba72c1ac75061ac2296d1e7577e0230c2ea825c81f4723ba4e2dffddc489e7e455513c39813cb73a08a065be40007b41c704f01aa8a812891bc7cf791daa7cedae6c4b71778103bca5ed4755c3e8b742014922d31613b7ce5e7800d0bd91d9e3705c1af9a8430bfc011ce8842dc790c0d3d1405d407913ee67ff957e77af0879a0496be2231df30941ee99600b7de289f286f28136a3ddb5a8569fe2fb2be929518aa7203902d34cc4ddfb249a5093d727c1a5246cf15fc33110d375be3226de5e4917db09999e007319f2a2c281eea8f9f97bf9ef2e48810868721807fddef6768b79c2007a43406f68f6c51ffd77f482135a62422090e7e97d4e5f4ed1ab548473,0x727520a1013f6238ac96110ac86d009490ee28328fedc975a86951cfd197d0777fb9889b83b02a1b1b20582e19022f996c34a56f208973e8e9dcc4651392f27a2a88485ae7fbe7f000a56921a637840a0c5c5d6b66378de6fca01740083c0875d815d2acc1a8c72d6d0c6bd3e6aea35705e1ea6e30cdb42b6daf8709064320f1120aaae59391217f7e7f1335a39c0fc43dec50625c97d85065d5eee5fe9bc8b50b98929320784456dc260fdd976b4899397412d6d2c6b9064a3d319fd481637ccbc24649d30bb29ef666581d11ebebb2dea7341100d8725336941f9225bb9e05a177dc9d1c6abba508901f5fb842fc3efd5d4efaf466be5019fa8357e0dfd0069d4d8bf84902ab6043b62bc0ad7c00060100123e21cb896af4001b3c8c6bf142ffdea5abf107ca971949e72d1ef9939fc772007b43f4c821c75b410281d70265597c4d6e95623233e137ebcc2e87e8cb719057303d9d24fb806dd57909643e0f41220b123e264402e33bf07cb7fcea354d5c0334240fce389fa431d37caac3e6e0e455c0651b08e034708d14609d8031cd4ddc7a1f191f826c8183610eef2c2155553cb9e099743ceb46be992e41bd00b06861ee888f965c47814100ea366c8b870204d641c0a62432adfe96908c31313f5bc972154f2d2a63b8e56bed48de03ccf9cbd5069a28c782cca1344a71e4219d207c4c222b435401315fc36f563b3d88dfeffda0cfd5b32218cda21805487730286f8f5bc82074a861469f82f1410f08e1cd0d5be77d2fe5024ac23532beddb017237019aa94c65e8d3bf5744c679d33349bdcbc632bf3a102f80e4c033ea0f9d69092dfecb9da3fbc552ff75ed187e19b5f832a1d62248364fafe03cd570940105020388b578085b5f9a00aba6bcca2707816cc04daad8e51f3c356f60ea55f54378713a0226320078be30afe651d9cb49dc6b8be371f3f4ac389bc26ea3ce934c52e813bb500df16fde98de4f9bac6bf65bd0071ba1facef2b561e2e3ce8ed90780f08c5015174048b708a552322602c583ce3c69033401f4011c0502819853022cc94bc5d84ea8ca6848c645602c8a9e91ecc3e4e9f6fa478e6bf06cfcdebfbba207f9f7cb36fa7fefbf863ff14d03c57bca5778e23a9b1980a0aa512ddfd6498f890a4d9f315524950c8b844bada89b7a423b3238bcf11c008a4d1300de98812a5a3ce1fe57facf7a43d0a40d5d60b0ca3913b0f34a48c0f8003c08abf4ece71f017fc4ea829a60502197570bb41141d044411d10d58271c63385a93c8b448ec31002f28b35bea909ad7f9d7da1b20281192104499f3fa57ab659408f08d8100af28c7745a17f38e1072841f21001b09e00404f35b362df2b6598563fe93a38b258f31106c0715b3fc1e625e8044bf20018b1645f0d4024400001924b0e58c6b1d83dcaa15a3a47fd323aca49b,0x908f91dba004930f65204400927091f02589c0510213610a729b224b65e9a4cc80a2b90440188a262c30518983b8a5a0f0277a524f066a0192c00903141800a4bd59e0e66acc800108dac4851413d1a1a94547c0364ed06e196317ff2524334644c79285c124068194590c59d6bc199bc10af403602431c5d023130206188c68155054a72e480967084be058e9ab189120151811f41f90b08b23090c451d2bc40000a124d50340737a00a9cc083246a688e0354febbddd2c4b866a202b3212023171b999207c5fe7cc31349f0315e79611d94a451600268658001e83f2af42312eb26328a39fc128b466d2a8318d0106df597ee00a84181f65f5b481d54e354001f5af81e6cbc49b7462322e0701b6aacef38c40c1480138cb2b8313661459207e528b8e7761b53304542440859618e0638a9e01c386627de2f20bae44310452118a1810728e98a80892070390330000890c1569cf3720da19d20a482e80ba4bf0564600bcd19017df270c1ae0f973be4296030163c840a7445dfb2ca397b81053c1d3f562440158c3cf221362014a0c06642784a2c09b8ec2eee47f4f3075a8dfa481021a138ac30850395022c2806d4f1006df34ca7cec997e364facdf10b1309200009ed5ad50da00094a8d9e4279286818098b14ef59f751212714c832234835c710b9e441380a570254094a1458922b82b78a2f0179aa64400a252954c0020830007c6ef865dd0f6788e4c0428c2c948430c59c5cf4a0d2c4a05cd7589052af0f3161a342e44590a55ec80014001dee4920300431e002a8c61600309068e165f154967e4059e2119d1e37edcbec04251013295c6a2f02710ec546840289460da0390060d81c10bb0246a0a207f28e4a374fdd9922854f5184048eed11009b9ba5c3d60774cfc001e900ac086842ca3999d303ca49bab98107a342978c006050b2f56080a7f3a3866801864fc8040d26d1956b7c82c03948db3056e43a08cd8130e03cc910ac53100020231b00c100e11a74204b02f893c0283b7ca8cc27d10a410be93bda55d020cd2239efd7f0cf81c455084380080515acc04219a8633509029677f29402c162266000f20d1a908d818da1a88f24898211fc160e28e894c5d2ea571c8801112111f3c4542c8a42892200205e6d07880a614783af2964824506e97c8faa10bcb048c7918dcea4b584da920148fc7ed2d048006756c03cb6c5d1046453e6c89356db9c285f22448620862665b9b339afff02502730580551ec28f73cefdd00671ba29e393e6c678bbf21f482801e0a3818701500822c9c303d0338687f61121038dc877a684004705cee36c0c13b4eeb8cc1a54d39e1fcf820fbfd840737722902b3439cd34410000611b2e98a0315000005c2510cfe9c843cf4a5c7dfda9c6039c9ee949974c4581ef307b670018670213023e319400d,0x6102266047b800b552db3ab808166e00d2660705509c3edac3628fa0361e5bab7a003014dc4740d4f31e8a747457da738018848d32d094642838c1fae6ad5a8893f188bc952374122c79b91cd2a0250241083ab5886108086642008410830c3a326a200a1c5a61bc03752186304250049e0c00189b4b4510b594040081273091a276fd525ca19000e72424011232250c1c90ab6e896000c424aa45b80a82a4732bf17adb6a151e24a4390603675d0e43a0176e98107006800010d2815503ed75c81646740c27cc1921c6caa06c080c60ee14e14004fb0d29eb84015d84400d0cc4051492c05452035fe648560c6613912000211eff1206602c092756300040a8de22400e11f40409951d911d8a07bf9c4f73fc3e5280188434d470c0d92c006281a524200a9808cc138e810f4224296228b101c8ac399d582429725dab403995a4e13115469d400c118decbd2ed4c52320d06ad8b0aa1825e02d5584205bc4540071e014426e04a820d871650f0699c2bf2b34f80c17a3cf88d9cecbc76841c68127262403ca0e81143cc2e29f1c8613d1b8f9745d91840494071080f08b5a0102583c9fb8a45518d4b6c74b599020d307810d200b1103115c74363f5080014ac81124d5d502098be02803255a638100c10103fe8c491067802e9ed8b0100db881c238eb0e680c0ff80861695092e16560c40000d0c02c8690111be1d8168738f6209e871f802eda20e6307b3f3a92c8953b6850ac37a2080315221caa2023fded40c00c88103b023a62c131bfed4343e20070d6c080612af46129092382d3f556ca0e210019112e516e42205214804f4db02dc8842050053d0073d80179d57618707f36273d22a91341d4805a2bb8824bf16416e046c87f60847a7b4540043b0169482131f8a1100e3e12fadb7e540e11c10618c0469a1c4774cc1c2d6092610b082739127e80004c58127c28e926f880190883b4071833a4fe20d3731344f6101e455fc314ea20ad43ed8784252900f518e5919a24432d034757c997a2c48d0737a0741ed46e48228202d8860a08ad102d88a216bc73c160bb003190124189f4621581210cfaddba96590c2d21c0060420783ac457c108343ce30669f986ae4a7a0414086107b41a4a82b58eb3f935bf30c594cc3394301271aea97f42919b49a6780c9c601cff5221aa07665214a00e65852da6a203832d03374f088c98e361021e2fc20099f316eaf01aae9f2d2ac0f1f582d801dcc612009df4668aa644980207684b340c52ba6c8480c1011c3045348d42363a862dc07306a691205942070738a22780b84bc4020168043efd39dda98241151cc8b5146a5edd88808017ef922206502b0c25847c4de862540de86e5d6448102561f0f8b342162cc18066ab438f063889b0470e36b213e346c83da26088ca4d07d80317560a3c48e69ae4],
[0x82fa981d80411021cf290103181c38873b964d56b781dd16897a315e1be8d2fc384de9b0248a4e01838d41f879776d83d4c837298ca6261f57ee2c1b36adeb2512436bbb01d0838292841fbde25dba44ae964f04db0d511b11f2be1d3bd1b6dc2b8c7bbcf9b9606d911453611a3d7a14ca3e623e931ea4501e01f2f3e55a284aeef976b56c10e0639f3226e9f5090c162c464422d10d825064dbe134ad3c5fcbadf8ad6c59fc08a25c246de500e67862f713000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8d151fe4e6561402b3afa4695800fe4fa5224ce8e4312cd4b865e1181c083d3f24c51264fa81e190550d2d11e11a5408f8f72bbbac6c4a88bd5eeff6838047a05b6f14ecac7fdf0466062fe0c2f95b7d1fae63cc8806b9443c41427a2b7466872b9a19be4cb3232851b4c400bc671443ce0863d2db4b1bad7aaf2eaf181e302ca852feb2e55e32b795b26cb1a6b067932f560722ed00101927d567c1ea8faf55403abe6e74262d21212059813097156b770d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xb022204983d800585a9d84c221a30448b2010e92b0066c0201dc8e0195686c15cc1402090bc244039383f6b6961c830080ecce148946300221000110415e36210347d80c30fb415a4d8a3244212018f423bcfcfa926012c2a641e1a3000b5031f42b4c401a36367c9aa2041c3d4030cafc0830000a91096a4b6118b82853cd980048b4d09448480e632a58c3a3a8185a0b4308ca0908ec94a5d049143053280401110000220086004085f33a870328e4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8a934e47c7829367a7748f927f2f9b3c69d8f016a0224c58d77cfe2171ff6a87116035e00520f4351a4c6c6e07c969e33b77e3045049e5c04da48ef6c8520091e4ded88002902b093fa522045988885fa642945220d048888301099c8a4872c0196d89d1822350004742688f0841c23e7cc497e7e785142a9755b0122365d00501442aaf02af6795e1148956274a904b57acdc3cc2d34a0298035a2330c38a0011bb64f803ffdbf2fb0e2d58874400f8d789000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
[0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0]
]

def permDigitPlanes : List (List Nat) := [
[0x8978f759e4aaf3bea5a855b47f9bb2f777faee57bdc0336f4beb17ae7617d2f89f2bd51f05d6f57dabf6d6c64acde3f6d4da9e9dc2a05feeb9b1c160491255b8d77b377eff7fd71fd6a25e7bd38cabedbf1a1281e71356772b7fe9feef81f3db1d12bfbde1e74fc392a93d0968630698f927ebfede7ce8d05780f6fa19efd7d66d36fee4342e27e0c027a5f03e017c36034bbfededc19ce19b3c1fbd2f2aaa30c587c121675931249335ff3df76df1fdff6d0ad01d60536bb46e95ccc9cf78d00e0a236b0ce0785833bf74f97d68d4a902b34fffffcbf7ac8385f6b61c11af8fae3ae856bdca85385dff6ca287bcea802026a1150b9e4f97ee7f7ffab19fde0f1d3e346327a9c0361867af7b377e000cf22231be9bfdc567dbfbfc5ebe284e317a6fb1b3025f64538ac4f49e50fdb29fb3989ffd0c02165a1bc6f2a7b75a547aed9b747fd579547e14f75b6f5f7fda7ce90c313f47f5f0bcee69dfb2abbff4274fb093db4e37b8040a1fe2807feffbbf3a6bd9370c7bfbefab5bce83f6cc9be8636186ddcadf0462eddcf01b1e3807a338fcfd9c3f51c78ca769fbe5dd6355feb6ebd243db59b87f58dfde1768f8ffe1bb6cfc5617eed5ebfa73d570cf5f7ff573f7a12b0be27ad850e09d91f10c6fe6de9ed77e66fb35919b801ad874f61bdf6f37d9e3b27a2dd7e6041990e5f6ee899f1ffd6ffe7ffbdeb9de5ba792166bff7effe17ad8dffeff32ffb87f17daeab9535b1f975eb7a6abdd2caac5d12faacbdd32f1dfa19784f8edc960e8417bef7770d18c5f9acbf7e6edfebdec55f964f837b4fd1dfdc1b1471d9f2bc45d1d0ab17d46c266f6f2722ee0e20bcd95bfdba9d18137de5cbe28035f0c18436faefe4db93be401e0e854c8459d92e03b56580c306d743ac08df1e7ccdc7291399227fbcb577abdbfcdc7fb6f21f6219ef3649764d55cb39a2fc51dfa1331fbc8b0a6ebc4989d7c70b2294c5a722a710d086a361fdf3f71fc5b2defde3d7baf87ee6df9614cfbbd7f5abec2dcbaf7fc7dd3eaf63b99a0e22afffac85adf4fed82b26cf8e780763d61429efbf3c31dc3bf7ed391d6fbd3cfa5ce5c49077ca331661f2dd20551670706bd8eb8e485ea54f49fdaad7b361befad16cbaeddb2b6c344635bb9c0d7b282a33f1bf6f5b0184c2cbbee28553d89103f1cf98c6603d91880af179f4af36df17ea6a306fb5afecb70bde63661257d579fa3e9f6a136fbfdea2ffe9bc9ccc510c9882bf82db69d85e0fea6058c0c138327cf636a3be5c61e19764de57bfe4545f47f05c3bc54fe406ff1f9f7de138e82e704def023237a308708d83a2f477ed41bd46f81fd668f6194157fe33237820f600fcc34295cbffda8dc9cc97b84ebe7268a609afbab4b543dc54481de8317163a8f97a839fdcc27f34af87d521391dd0cbdcbe81e737af96f451836,0x6aee76bf66e866af279e7f60260b6e53c4b31ddc4d4c0625409aa146820900f4d35b042ffaa5082dc08834680c049201146d42052f801873760f3d1ff7ed7ba10940cfa4a2c4900c8adffb58922ae105bd4c322a2442d0e0a343137cd8a926187a65b0cf4a7a413487fc24d8e6c6d264d910ee22b4c402d7136a7f72c48c00e893d95db7e6e0952a30c73f6e05c3b8d80cea13205625728c104011027a186e67a9e0b3ded834ae83d82052410b6902e30862fb93f5418e0c1a5c66a2a37a8740400c21130c7b1cf8782ed9e17ce324c00d218a0ffb226801b0017fd3be2403106680394665410178b309bcb205250bcfde327deeff441ee6640afda00ef204a359b6bfa1ae2bc91251719f3d97fa0028c3223a6ce28389e748a3a08b23995062326a7018023146531f4ee50e68093070791c7fcc67de578e1104b35d07cc50070a6a93d659d5001e3552b331513f09e9fe0f1e88b80903e6e6f21bb12080b001013e87226e51d016ca02003ea001600b1042cebd6fc3f8f7bc7fff91d71a08880ba5c61db8290da028e26286aebc10b102033c9eb850d487aae89cc0bc24e958915238018275982cccd6d8088898197d9f690c9857da5da9dac6f78d25095c7148c15a00b5282ec8e325613a09222100d0c000889c48cafb9ac65a850f001b9f6631d9e138e908e0760078c3fee8393c62cf80af56f0bca4d42644654396003c33a04000dacec6b2220eb867b71297bb0c97858f3bdc790bfd8f4a0cdcf62a8d1e8870ee421f423377be0dd878840f6160c94886a7383e5b0500ab1ce98f9068805e242f24389af4bc11ab2fc5c851a116fa7d6824d32ba4060f52e2ba911aa1418e2c3e1e6298c20f21c303ae068adca3332405c8c2a2ccf15e92843ee22c3008ea6111208de9c65c3b0580e5c497632145bada244292851c201700981590443c76ab4382d0d4cd9c80bdf1170942a2ca8bdc713bca016833d2edf9acf51706dea110c17c19791fe3a802e0064054cf901e2629b5098e05dc9ae16491012e34e8a480c119104b5b78e0ca0323084903a720f6a200c2586df9be5bc0c188439c0abe031f23f678c0167c222c0b52914872b61d2a4016800050c2ea9b772fcb146f56c142e80a31e06b93cfff31957f2c86cb12c3a00a45c09a368b45cca80a0af737a680bc177bec9e727edf8f8c07d2e1297330094cfc7a80af2bd820adfe00bb144d10a02060c085d3385b8a1f280a92b98710409a0aae412414c5222cb015b24c151c03036380fda4408043f701fa703487cb963a8f821a4cf0f0108b553997205f12ce9c5a322b0b72518222d20a4b498029b2226c2d15428e5bc05c1e3aa232a80211d0c000694d9dd4b5540e02978b01ea569a60aa6711a7541ccc1e18bc022d478799d7abd520575a84ccdc4bf5a00035e0485344b8182e36330aa049,0xf313e95379fb1e8cc8f5da29fc4211dc7f375c74afcbaa35b044414513e02470920332cb004823082000109010088a00d3c0200a2206007a11514204c010d5d8e3ae181904bd4d6d77854e638a881cd763ab85559f814a73733ec47dc600a3f085008fb5f96deb6b080ed10137134cd67001800189553d04131d368a3a100fdf65aaaaed122f4ba9db5c6445c12ceb73da1727b0a41915f36791e000c2f55baa7e1c0c20c092435833ea020301dbed64ed7d056502a9005166609db337eb0ca6fdf5998e6b9420259fe65a996f96388210fed5a000b0257825171ebc76cc7e3e80051211038069854118a9334500837023cb921000260c665a0e31d480102b407645400402809016e15a4e100469d4ebc71e2201b643820c81883ac051d411edb7a031f2cca9099f02512543c78729b00193818887f5a819e0106f078e61c3802182121162972a97f1118380c10b14160b9c9be8100a0c428669d57478005a29b019ea24d052c88116c20e022681646b9ab7c245900dd4101120049d2883a1501adc9cdbc40dbab93aa1fcecdee39383c319f8699f292b08601014faf2b8525ee807053af8e505009ab0fea7c6b522a208849aa62b9bb714020a1820a7a1ad7ef290000201360bad643a817c66f19dbff1091904110404f238a8e780544f12235833cf1374889a0f8c009996e229e41d922b000fd84329888100440d0f7e873a44080002770003050000de652bf7aab6ba8f8e4f9b5020b754fa6a66f268dd649ee1078d8e6245604ccb521da56957abdf2b3810180ab40aaf4529ed0b5500111fe44fe1229d1b8441484e10b66b3e11d401424571e3e60d033022ccb03028fb200ee1b4544b56b43e3504b89375130db18a036037c653ca9b749afb882b1bcfe571fe44154282622708a2f6406803a15df9357babc60b188f72382643106a202e6a002bf8a82332bb0fdd6856268b6114b0011f10c6ce55c09d90a00d0202611085bc33b7ec0788882048a98ff1c3c84ccac62bf288df588f7fce630360f3db300213cce401d60a220045015a40a0174ab32740963305e58f022f7812eea707c0a2a941d201a16d3e1cdde696a01737ac18e58c2556c2f7ee7dfa30782baa05d1582052ba824027a09e94401f19484849ff733cfd7833d7c858f81603bd606f51e2f9422054711c61a8191062f58f24509ee06768a3a004da985c44180a477a074642be58fc07b98e892d808c40176437534b6310ebbb907e1366288020c192c5b07040d302b3081d274502e560e3a882b7ddc5146d492cc464f744680ff7d7fb1ca9319fe1e341475bee17f8cc256d04b46d2346046d5228085297088080046c7ed9e04e287bd824406c940aa3080023a07081cf44a29a004c1a90a1aba365297f1315002ff09002108448080cebfbb0400a08020bceaf51209a20a6b70380,0xc681e04851460723748850481c8ab23088403230032118a4cab5a194017dd8b0ca0cd5025135ea38f714545eb776dea04189f17d0f9aa00804080000000006634112767214222820122119c7054642008c405024052100c58c0298221e10028520f60081480149496f16e20082c33080c22623e1728c0d0c04041440003b0200804540a29d0a042022109b2bac604840488584311048200104a015e250a80008180080125480025a011d9a06e36048112800a00200aa590018942444014e014122b9c112467d941000883461268cb54060c320549075001ca80c008094151615df243a65e2b92608e8112c4b8327c01018823010a1851888181040c1081415aa9a2041bb83f67601a8d81a89a902e0038c1887d04800ac10c238035ea29ee1000434204c056424075ba02101078824f90201e73982acbe6025d000820093e62846d2100280aa2004cec147e3ef04101149340122d34109c38060a0c07a4adc001633ddb032d17fc09ed1181007a17942040207298520b64289308401a354e20402003040910f744144c0c02610c6c6cc1a0065300c8f0031c0143010c43842005484180228242a7612621401f00595093690351544040c37cf88890508890810d4b04dc400020521c980201851062480ad0ec88444d0100037880322030ecd884c830ec8b7660e0021fa261111418600d04ff6026b8d2543e178b70208810c0b9f7eefd804fd0b2ef1f6192c000504c4470718000800608830500a92a97222821003000291938122014a1c24084085c20245608e401038010800411662abb6b2010a04a4904840948a044450104a0a0804300a088188062fcc859300bcb020490714c4aa2808a084102033a5c830c320a013fc2c0108015208844045090410056088391423571942907d005a701a04486004a005010b0e22084479e6d0486104081d2844000c40c446022940057088c430cbc40c1356238376b2247f20e69c62e72c14e4a00922463c6b640500f9e36232518140d7520a750002011803004204898cc3011d80d04159f3836a50089001d4a5824143d210040289009800128f0221420180c180e36c1a32041615e2a44d22d8023bb607109039005cf034045380a8a650440890400500402b1e8621183122004d20287a42002ab05f0d4441e100815003ddbe80c03055be022880088521c210194960102830442a28e4f53180404898401454a084b5026063d519f81b1482cb0df2150442981ed01d217152824701a4de92c294c054218b961000c18030d002030280220727b93018b9750082020035688600c3ca61c4480a00712d2439023109ca14a028016613d40b3393f99838900199a048004899a922810744414d8518f7638af9905e183016952040480c00040ea44400f6301ab08a690610280480d7c1214c605400a0541c109000086],
[0xa6b1602046060626d990f2c8249a34300b010521f5113b367b9c870a5e1e290d6d2ecdb25b356af8af145447857a1e2144b3e07c2a02a40704c0f02428042a0a1d08f84a384b8608bdc7a5c1a9e2016ec08947e8c92582c29410932e9a11058c802b0098488a32c1bbeac016f02505008006e37314c41d4c15c16c4001020482a70080f2ec04529b0533d6306e08395d8f638805415139034e2710c6e4ec0499a009e0690806664903bc20309c902421a6026d0104e228203a9678a154a82407179983b6fc4454110281be1127d0394186086a6e92766013402de8c6d31c12104b74ae7050bf9a5b389b3d714358ab8030f0305210096ee7d804c2404d021424a69445532fd6a526a9f9e3f9e7bd8a1859050002203996648a3a2006a4c18ee95c2121cc2d044530055ae43ee23097239233f422fe7c224224d8305c99cb980128e808023fd6217d5df93a2d17f06823a98361a206906c7b0922a8d74842048b12578fd824757c40be49c262813318a0056e8010c4018e782d9cf40dd591080521dcb143c30b5003a86c27a2e4f42b0c3013c64b0e8e00d0c0004dbbe206a78d229380820e5c8004af6580a0a94196397e907391741abba9a41c98025611cb3c1c9000080282875c42003708e73b20812d0e868100010980aa8a50420b941981cca380c490456c81604d8920cb0086c020f01878638845428375bb80be08506322860008dced3a0cf06aa1397055049c25017d79784260bd7094ab44a162a0c0f08720027164a336ca731dff5040fe8edc93400a128a34e2300891c699c906b88da046063189a251a014505f19cd0a19401c0612dd2040d02058114b34902f3485d4c7824c1da422f30c63a984389fc080b3403e1c6a393db1c9e47586122ca1bea098545cec9c67fbb05f665e91660b0851a7b3b560a0094803680400082a21852bbdfc2a054291b7c6284000908a45facbc522030c15d8080f6a7890c23002eb01002ff9d8323433c10a0521286e68aa300332c986f170c0ed1420200010598a49f4014114b4418ff8830101080032342b6e2143109c4c62e1bf8c0006595000270001a20aa16d57322680b84026400165c1361308109fa80ec2ce861d2ae4606a153a08a016131268586a80112e21a6141bcdccf012198186a410b041f4569b98041bc945d80178240282e04aab2f096f2161000a0228824834c28624948a246489060600c694a4b17b8410f262039118c49014290ec13a571ceb31d818099ea31645c01c00da121518086840a92f402a2bb0a02245c23f1748c100516793522469342f53b3603104c52b8f4f50d11f1002286486c3f0709629eaa5c9f26483ef1908e24730c0d5add2192d104005a780560581e9b00e7c3adc498ea9ff4fd7e015a21b60523d5000483c360e083e2414c17248f43060000801523802007,0xf919e1197cdb97cecb2450b1ff73b3dc7779e036b09899c69fef45be360192d82588ca5025da5f76ab755196685f23e2874abc8ac026461e985040e00012c5b0a1f6071c2cbd45012302163c109defc91bf6581920d6514c4e4fcc53279151ef07972938cccd42207464790b06154a939ecd99d4490b54fcfd81c1ff037028392d22aacb3a210a9ed40cc0c6065b68632907afec28ca0d33eb33122bc185f0b2281f49214203503d82d5f61d9b2c18ddf5140fbd1fdff6d3f6ea1439e3e3fcf35aafd9a9bcf32f669f9925f893fae776c6b7cdbee9ee97ae8105800c7bffff3fcc3ac7debc0a84615a918ef4f334e981216cb3150bbbc3f13ffe7d7c809cdb445fc95477f1fd734d5edfc57231960d74010c6dbcbbfe7da678545dc9e3aa1840483cf7c7ca58ecc88214988001a418a212ba80c3a077e2bd4fec69abcf7bf86af8fa4e2a8d697aa47527c83e1e6cfa7c55b3b33743f3d8c72660b1f80fe436674fad37ef1216e7c135eef2021decfbf4ba823104046614d3737bcab9becfbbe0e9d7b7cfcc9cbc9be935b09fb2bcd203f758c040e7e9eb01650023656dfb54a667afc6727beced7418af06936265a6e12805ff11fc64c08700b3dd728a5e33f0437f200b0b56715034409e85f5bc1dbf37bff3e167b314a653e8e04874f640b809083a3ebfe4cd178d0499bdf6a2e80700240138a90f535f39d95fb79e806b070788a102698138c9dde0047e0c086809f3481e384c77a65c0bf7e9ba817ef7cbd144f95dbabf0c5c88e340b6f34fe05f3212cd209e4617c62c25b0e05879241332f4cffad1dbfb8057dd5fd41b778aefdc4582378e74621d0137f6796fddfa1829d35fe9421ca7b7816d3afa2b362961d1cd9032f72dc44f0079057cd1ce480ad71d75f3d9053789a9d3f81f75d289e1496e3d6b9f9ddc7865732ce34a8b8c87037c9eb6f827270ea233dfed7e003fc5773c1ec130f275fd82d52a970508c80126332b7302e3814f012d139e7deaf73144611935ec5aa00edbdbdfec9cc6dd425f83acceb832ffcc9add4fdbcbf5fe5ee0f7d171f7318fb3ef09343ebcfc7593d771fc795e18074ef96bffd6b4bf2797ad4162db27bd0d7da63d1e1c96a2387b99743bad1ef4ca5ca9b41473df4acbc27bff9ad021b710a73d4a100ea8afbd82084bb902bcc04d004107913872f2adb25afe853d729203047b98fe0d987948b50320326f57709bbde480d7f1ad6c3624c748c76add702b503c938ae2f1b747072d0b43684fce337f3cc755027964e92a3ec2cc9581cf7857df418a0868a318c3850d3222d906e0ddc32168045238d8d139656f4119c40100c7951170a41e4168164c0a64ca2f0cf63b163229888eb8c159d49f47e9c499d0ebae5c04295da7e7f21d961b3c8602973b14a0816b7e29fcf213df900ff7ad1715d22029c5671f36,0x8518a111a00f1098912050045a8110ac37024f45ad617a39a8d09a0cd217596bca73130f02ac00c4050010818328460810118138325fb02ac11dcc8683909736146587fe217a019f287b05a8fc4570a71844d23050ff3d440cc3a0ce65572b0c168f60bd4026349874f33a26096c358f4bfb1c08a62395286a052549009f90a103d876203511a2d624a010917d52df0de0394c532102842304999254a8d11bc1138012273558043986e009a064800226b384269030e09f496545b856c0156afbaa1a65050363da5ea5ee527e6d01d482da822107fb93152a5efd211248222fc6bf45287358747afe7d110029c927fcd82041a114211e4b8fae035df894c34e199114200a4c228c360061f0845193b28a7ef3ba52804021abcc041836aa79e712a3b5458a333f4d9d6ee7c33d3dc8ee8d8440a0bd380835ca740c3c02a1ec547032e499d05b5889880eba07fdaea755979b4c4f681d1712bd489480b17b20a791017282144fba8028020903e504f9423d6f00c3320411e3c348c9c3e5b5acc7f8004154e8f929446516cb13690128aedc04f8fa983f7747f1b279df200ec7ab5fac5268a5c4129a8ba306c74b91ba229304869cc8eb9b9f556430c120d4215d480e5304dcca292aaed8a0813d2a43cde7c08015004149055d93111ab65049bedfe2f1d7d3b61a2027f0db4309bdc8d8190f0ffec3f8c36f8c8628a06d607796feca578eff5ea10717201999a66c17a2fb1eafe2071214005c0940244916ada44db8ed7d8390253e440178e28d0ee91194df1463bed12b58c85284c4e2447d2b14faafab070c03856911a9394424a94aec400002b4a40d467aded95fda48a1f60cc02da58efa6a016ed146e287cdb20acbabb708a0f0157bf0e0886bb89e58eacd09ea3c445e321bb0123c2d79a6a8f0c6fb14acb0f880aafbb9ceed38b21484107591ef603802962b840001f8015811bbe8480e30e481b52e35127461530868a21ea3692c11d9384f854aa44021ac4c38e3cc3e4e15e6cdb0a0002310015de23be8f4d29064e8916aede2f527ee000114360c0ba682ce788d50cc9545c367caf0e18c834621effc080aeda28bde686d3004137dc0da06b030bd4c11cf104e2d39b494c55608014486d1da3306467a4209ce0055eedf129dc692b197a71ce96099750548bddf3cb88f3225b91a84884480ac133a33eea6a2a5d67e5dca57bc9ebf8189872fb506613293743804dadcb8db49d5f4b526be6f15ec5a04912c042872044c1d85a03aae00fb3da8e382fa7353bbb5736c3efa03c4a61fe243ae5c4b8a06e3198f5537c1d178ae1bf9cd8ff7868353119e636b17ff17eacf8d19fda0b7ed81719b1400b310bb805edea880601490098a952671649f670cb2bfeee35c139080c0b647f9f8ccd53bcc6c18113070581c321035c42913c3855bc50c306707,0x66024842c1f4061410d48a02a4e601304805122110a2408c030053216c160f03392401400041a30834828a0183a0cc1ce8920172105991d020e083004800004ef60b3043d683de92d5a069c367c29960a70a03c37700063333bc60a08a6298d04908df00b98b1fd78109c32d602b6318a02200080b7ce804004012b0180bd756642680cc01dea560c2622c10f8a534b212c06393d51592c0036c8c90422021284404840025482100350009a06673e5814ce901092119002202244be83eac140cd4259e7eb094a4392a40280782822809201df4e8045c22056bfa3eac3654d0b823c83600a3f5030a846e741a0eca1600038e020000013460c00d220771038158a4080068008004a9451a2b83cc682312b941860334039218078820fc1516b77114002830f106912668b06c3e5055d67dadd8013617e088500033d604521002100d01214730a6e75a6b01844161802a2960d060c02444207acd6f5502805b59b8004560000de848a820d281c16a0004025529084790182318b3200416487354172f8620310346fbc40428ed94dd907d4fc9a503c5c00e20fc8a7f8880f00010011a2111873cb752ff31703944570a40004812024600000028a70b0c8253c0e00c348085f6418380022cd800004430404808480c7704043123cc39c0328486a444ad06040000922c2001f38610434426e69d10fe54010000010300b4c0210911c08cdf1efd00300400001141c9d3c01804052068180d4000a3d4aa5735e8c108302693044e0e00f0a34c059310a110562b00ed18476a816424fdda6d1f3780db8545415060289c00ce04326401d0503012a101c04050aab042fce28802b01205a59620c031850012884eb1003c228cd41654784bd901c0082815c43040201091016601c20802b8a45e65800284c840261e06c1408743662102022dd05ce569639a80a7401147a809107a3b9803faf78e5884d0218ec4074a526da88890da0683d8015cd41fa6002e801c52ec7986058bc62902e0c0c22412e174341435723808cc145840304acf0420070032040417f2a358aaac0c1c7d35682be28a8910092861202276afa30750351490016141425a06a00c801cbd4072814211e380e031968641892401a1cb07f00c6ca2403921083300be2e102228aa1840090db01054112000aa613c43688003610820201a2dfa0d148848cc841500810c400026ef86a100668dc91048cf708b15b405c41090c7d1020431c4624440c1804910148f4888695811ccc3a3300c180218af7d441a148c410b9002e0151c2940221587d7d2a454f8d0c05c2a00260a94c5a1a8052100698ea67cb4f017fac02822b01001a12091813f8c0b6a084803806421437021493ca38160105825c40510400c2b470042002c8357e06246284800cb68255309ca8b2a0c284d1009c2a84a3561d02a150080],
[0x62625e4bc1b0ef7426dc8fa2269f007348bdb2351012700c4f96933fee161658597c1d0420a5284f11011d50221248006bd382750089b810590c8ee2438043e8d749b7c5000620825ef92b47368f542111cd43329395075f7ff324f361329874408ec600f9c24ff77705c80f3624661937dafe2a327a682c794043a3389fb76e6364088720fea11ebfe539b2fcdd3c892fa26bf195171240106a9110022841614c001a073548052135001b016d5be74210092fb13467321a1064eface37ae65d860660bf08d0867a384809e10083ff70ee2c1eaafb327253b2f8692653feb2126fc021c07af5001abe08ba4e90457a8902a611042b18f700e58b68295453440f61a81078c9823fe092c01c5efb6e2626b841e87d0681bbfecdafa08fd1250733047f3e3c3f165526ee26fdb83841de700d583fb4b38c5d649c1135a963d76e620f0fa9c711ef411e366b105d4f3c4be95443f4402dd51a3877ff7ff107207c1d0ec607261ee93b6c092a90e62a786656f56300479c2e3ff752ebc374875e1abf0d81c129b8200b802c3aaf95e2bc153136e1048120f64cf9ea7fcbc09067e9010f256fd50674990b089638ac1d0b5931df7b054e802448403bfb558041c8c07d70ca00088b1da002b89a0a01198260503d4724ec400511afafc158148480c5042aca0c24bbf6ece07ee85c9cefe13c609d20fce42630d60414a6f4f1b78979c47b7fd078a8efc424cf17604684e0104d241005984dd420e35c8f1e54e8f000310b2dfc0c1c4e43070db723440aa41a350029493e25213ec685c1e51a2f28b26ce50f840c2c0e3ae85aa13b4190d274fd1c40c010dcc6a016edc98420d2301ca1af8388102900bdcaddc1f20502841cf4873437c8c0a5bc6c30f5314476d6f9056d82e333c82148e314f78f098581732324d57bc917765962362c571ebd00ed9fd1f7eb7785aa581cd040ba64177f9216af44a32cf4c73b2a676dc411de0649680267974dcc83ad8f4b7aeec1ff4d7cf7ad23f965a66e92e5afbbd175803d1c88d07e4cecd829476ac860c007a51009012974fca200c0583ae9ac8205c38a818003365217e9ff5573e4d20a29495869c1a80f9a5c425542c650b02fde8405d2ae4f3f892db61a08e221f807f771635b018fcbb240220aa2987a830ff598f843b02cfbe03effe84d13140df0184cd96584eca813c086250222002c212a40f5f98785054111adae60c255f611cdb73fabffc68e850a460542ec01240053ae21406d785cc485a3197e4ee66ec8e143da91fb3d4336ab2a9a2abe5be09d8c1773bc3dddf1e4566a125eb617c5f1680733d0e8bf4210b4e9e3faec2d83b14832cd3eb083e5ac0b900040019b6a824bf0772d24a1d9ee26b0ba5c810741ad6e1e4c1c123000c0e86fd02f7fd58b48a7d338da0bda10741a25cf66bec2a150e522102487,0xe8793619a41a7cfaa72cd5021a8d32273f874e25a091209864081a164a1704e0082d1f0002c189a7b0839f402a964a14ac18025d208039ba21b1c3848800151094630042f60bdc1f8024343cc98368e39f47cbc3c06e1948140fe0cc0eb123cc4f8539acc8a7249ce563f1015167069d4afb7a2a9e2ac1f82a4421c9200bf0b025be806004c0a6d6cda30931bdb27faaf4d123815116863117ce5f9208580a2812048500255820118200492066a000a5e40401911467ac61356d5360b6b41440281c435c0793623a2a0660207de22f79f4974ee6a44c457d078361140b44339a628d29ffc44178ec947756e513ec80d100a190040106b888af875fa371838a0a1cf33411ad6b63e482e3e1298b91908a76b27842904001f8e22791d5274d0610a7fa4a04042714600e87421d14c4a2cdb8809efe000a03f8a107f00a9048781020e411545b420448204b10f190140542a5270b403c0520bc4902aab2dc9b00290132c6004c339344093012804090402100480a420851ebbff1f8caf7d41a01478cc107ccc64f0de006288cee90a056220cb4058c2aa0838caa6f98004e04920631131023d810d87f92408622c8283bd3d3fc9dd0d4db96b4b9c0c180c220714102098122008282ec20c282086241ede6c0e8249a04002567b4404290804f53dc69ffd105319e60c782200519b74912f00d14fc40de73a9888506041d407685fa7fff507adedec5a0cf17302cb4379af20b978ba800d4004889a21009186722b910338f0f0c7c8593085551c14fd950c2adc061f7bc87d8606a9e84b17491d0e808b450030886c0c21e13290575412e4c210002350831963ac0e85aee48213300cf82040c33220982c095200228bae331973d74092001515465c809c844980acc4609ac2c0c8e61004a00287a28a8acda5f84a6a58fb410038880e3008071011ca4b1482427204d21a22bebffdf9114cdf51cbe4260c485a4081038008106215c15192030c951a80bd61820087184590f2ba9268ad080c191d0940510f254e65378909e8066dd9c48bac04807230221b0e9e4000c08c254a91de2108512808211018c03df2916d032c22ea10145220d62a404c14a04060022acdd1402165a68d1b213001009284180059032f23330d23b641e51ec7e2008ce0282815488a85a091892699107c8a49c6626593808a8149b009a08324c0400065a481e2260cc979961010b0800036062c7b6399c8903f791830e040800992b3855341486a34d00187000c18b6003e20c7e85861cc476470cf7bf6162fdfd2f19453c8ccc7ede43e006005f430d25d966200a0a210d9625c413d77d96903c83d3013bf085a817be9fe8175d9bf4083b11322af1d470d12528105005e0160a78ca72410bd4bd7340039081965e0eaff5ac0059c8ee98602270100044450141a1108a815ad00d854600,0x11e49fa09a3060716c8aa54740acc4a3889403fb5d56973b774532307c1ec614bf26cd3bdd12544b5a796dfc645b79e33b767e55cfa98a019602b099747d68c11d91405b01320b9202a18a446a2dd126006ce158f0bcc98cbd801e333118141420eec05312102108749268d8a9b4ba2182fa723e16c2832b69260f21c61bb86090052b16d050395606a96379f87d1705f0944c11272bf10c74ba815e764e250c127824f82d6ec8a7d831896065c908401312d46ac1163a06081008cf1c4d1984a09840a69b08828251e0321980180bb0f124130800d96e040696c141c9999cc5937f7489e06ae88d4588224732709216fc974cfbd461a687c9818451da3180aa232ccbfe0302b6fb0f862c1a026bb3d2bc5dcc43460182da24a7a91c084b0f3081d70bd60a4e913760e3a51114719a1fc10e5f3158090961226c0451a910bc15180000020239401610d43352c1533e3c5a28e0fa886409b909042a4074440000004250dd302f136fff249018ac0315ca8ac2c5cbff940f244604302c20c0b0974516a10200100058368c1c79001406a004eafc0155810801d497c4a1923c8078ca3405910040055b0e905881199d191ed3f80140830103523b45262f45e18cb949985a003e348d364bfd633282c1e2502331f5698800db144c862011fbb9c46725080c060117e4c00f241c2c01a4c10b6febfd5707b880712c1edb986e6896c438777078a54ed321cf17ec1800056505f35811b736887f43f4183b874209815c8101cce0e1020840162816dd1f8013a0dd3367ae001c691f63010748955402781a400d0061234519ab68802a221e214f56b8fd982c82cdb3cbcd2910d10ac2b9be0da1d141c80d18cc9222008182206c6c4e37dc2e950382a036db204c5007fbd5701a244d22554e069c0878060c22209629139830700a1e8514d37ca30c89dac2cdd6979d5268e0168822142950542c2127c292ca3982a5840c31385af39449ccb0988c5da8d1744766b4907a2508c075f1003320ae4fba0f4fda550334190944125e0dcce80113801f0526245d12000b552e4400805804a0d8f5750064050bc902d4207901b9aae5d35e2142849879889024410070c05c49b22d4d8201d36c420f4053b2623034922b6e8804a5b4c52f4049eddf1cfd2992951cf010412601cb78d6bec3ffd763ac0c46c7715000200516a80bb5dffc5a8851c072d0e058a91815401610361b725226026e550385d50c5d4009510244ea29a6023204115129df11d099a401dc94030bc863a4099a83850118052180f215e3097a3806551272100e24e102251b3c9b6440349d9e27ccd89a909e4260eed2022b5284788bbead4961d5e995f473c7d2fbdc21cdf227264c520429c12a5871e09b01e896b2c1eec09ce8b8ec662d74120b3fb7d7a0e7010fb16420c7cc7a52e28964c3ba18c44e,0xf810205d3d0b9d8aca6450a59b713b4c3729e144ad40eaa190184847820040c0e25a124b22a92aa480001000080482005488202a2206105ac95c4e668280071862ec9fa0014c20017d5a54331400858530a10e2a270026734073814084a689205400062169464a73020c94061e120cc6b0018c0021153cd0100914083a000f0f43c8540922af8aa8390c5c02058048940f2f1020101c07e36045524485b770c1cd9813069002471827e042010816ef06aa7c21d917f90151754d1523a322846b1ca59911b430583cac2891e093f224c2048a0803e927017b00693688062642707480077407151103931098a8650408c10128a2040123100e2602592400020b445a845407e209c91f84485264f5040574008c240080402925c90810811906400214281460f5308ed1995c52aa60984480144280c7ac27e20fcd3a3bae18e7c200b00a094511522b8866920301102f20c00fdb1b08308b0001f29bc4b528c0ea1d0ea12e300e90a09136c102420283602845a1c2300068309b1879cf9b8c1b2140aaf366fef028bb9908f14186eea8d190f31038d2722ef3fa32680c400098645fe14202646491dc00c026662c86b622e100079e9e3f7409854088d992a4014d443a40000080212940e422893c34100faf14460081104c04f3f069e00400400923000202d03c80000781c8a1e2ae590cba921b00930983010d4080242598816800430000024ba0069220088c27af20000a8884840f525400b408d3052224720fa5147633c1157d0f3660ce4908d05d0d4862020211352a12480044c8a72a0f90054535224000043ec550417f0103e90eb2a80302c4205502050204277a02a23c10118c680b04c0a2b60347d1bcdc310099e9f30030d772fef68141e21c98ae8806a270a543a1049e89294bf2840381198bc9acac50a480d38002db0c42400c70051b3809406008b2028c708968322689318ae011dc3584555bd0130061a404a3030a852622b26b3cab2898483180c0f6070a04e54087019c4da0e029008148c5a2846080c03317da683862c8214b459314a62313e09671015f48222978c200a486000026f6941660450809d4c2bfa04784763c86aa61078023074cd011755229819030696a4cd84a9071d690363b1842424029b81280020797e83a8307ccbc58b0618738013c1418101172113abc8dcfff700df22c4010a004d22e1ec4880c81100500072868d9720985911410e86c70009a33847216672f10441103602b64a152a14110400012225239c4010063f6653832c04c88025a582824f1e584382aa0854ddec3a6199ae04bcc88811dd001d223276001088a89150c3fd08e0a82040010849a08720a2080d229800c423001000022086140194484800644b00628c99575181e01000380408bc630e448085001f0d0000a1a220004ed0120302485a02381],
[0x6c8420f1a64d0c9b1006704200a4662884030ecd4ded6ea98808324c4a1e19efab27112bfa49a120f58aba298fa4d61dfcbcc1703f5601f3a7a3b11dbc6db90f5e0f7f62d6c3dc0ef427d013d560c965b7473cc36769e2f3827e73cc9aeeae807b651fc76bf91cd3845905fcd0e5d76ef03280088ebdfed7922b3d30fc03d7b7d58bd5f2e0cfb46249a60ede39a32cf212c81363d324e2ce03494cd290b13eaee5e4a5d9ed7cab8b4de049e06c00e1204c6bd14fc1b18c244a588072fea4f53a46060751943b7da4ce2e7146fce2f4ab2311e0494d4e1c550beb17f1a60402581c88140cfd9503428f6654b8efcaed46dc506cead45d79668807938b7b21c0b89d16afa3254bc0bbc5700221d580011873222650f0021891ab0801fc95b3f65132204820353798f900c20936515cf66df4cc40fb445a63dec128ea54c46040650d61331748108dc02f30a3dc3ea3682aea6c0a88bd1e315a8b0b4436a3fbe7b1001eca0063b2c802e21801d9c269421d6529cfba63d9c3109d353c99403646278f82363c834f49e504e9618ebdbcffcf08a63b1cd826c0743087170060d79259945250069c2742d3f546c164c092405c401308d67fda15a1e534368f76012c443442dffe74a3aec873e7613f40204141c8680417d949eb72751742b38b063b43c535c3d1be9b200001f30623b3190f3effcbfe5b71406aa5c7002425409700f8cc579efd52310296201999affbf28fba0ba7e82f325859b428e3555914735e9534e0b2ee4251b9b2722cbd08f8a4455662d442d06a9d18b998da4e06b4bdf9866515f2a308b84496a492887b456805b203b83dc8f0391be2f2ffdad22aa21d04962c2827976280a453b30084b489f61af5c2483df9529ae0a4c26694bc32dc3c226121e9309c96bc480b02914e64ed150310e8166020a3e72a4a4d400479755caca5440007588bd2e8ab8d73fbb0c57802d351df5e8828ae58b209f984fdffbed3df45903008449c98006839804c4d3e311cdeccd7409cc5a034243473182af0645800b118d8093b37007a07ea0f72a6d6a8832c8a8e6465793849c19202caec28a80d21820824c11a0d0187d308f90a2095059e9e06b2820143c018722a0cd220d10546096935524ed3ca4871fee43f241e3c43a22243d8c2f4810604b8592ad30727901b1f3a7cc8239ef59ba57616091b60e80f78fed984cb0af2e71836067b998c210d82102284a5285688cc80915217b2b472bf0e03c04815440b08b85b1201989b203a23901b95a61c4565210e493c8550f52f9f41001fe8f3d7dae9044ad1db4cbc80448be08a03b9c523d0224c8efc95933596803e700f13c1232099a4010c0971d8880369a52f9e5580433a2602fbdc364124ea101416134190260828033f158c09d08300e93f7c14c5244075ac127dc04090e9bb3d7ef219afc148,0x160b08429834001059908a2180e00160082412610d63f2b930125200c0170d03fbf2114b2024a2080482820183a0cc1c50902132125981c061ec8d024a80024ef689b0e3f246ba82ddff494b6fd47426bcec88e8d73a5e376bb021a2e9438878180ef609b5403ddb962b6c2d61346f18393284082374a904500457f61a8bdf666274548c0e1ead62a2ee7453f8251710d67e78b3c50991d0648c8c924e660149d7989706354a652195201ba16cc1eb021879284c203801b000a00cc7950e900cb4b99e4ab3a4dc0110603b8782100c8d100534ed045c2004aefa1fac0c005120034d3e03a1f46baf076f640b2eaa1610038b22000a210487d001060631818158a247402c12f48c3b15099a054579bfd0bc5d942d04818a858788203c365ae73391811070f106811760f125337459d67da56a013297a1c84731268604388d94021d8b2103229ca7524a1103f0e18b2cab6ad85088040420bdba9d440bf05bc1d00165610201e80ca936d101c16203240a45a9e973901a1308880205025a216c10833660323762f45c3ec8ed602f106dddc9a53b55500e20748011c4c09e0c6259d841118526a746db6370594e139e40220083024f0301cb79e6009c0255a99c0c348185f4c0a10926ccf801300751d24818800c17004821904839b8360009acffa90434e80872202001db82b00914068a9f1f7ef7810010015209a04829e995c2c85f0efd053003122019cd8953c5000485206607130000ab5f1d07274695798d2eb200800501f2a06ca9ba9b1c140fa8cdff705fc3a92a2893da4d0f55844b854dc130c82808900e44724414f288b012a143406170ca144ffec7280292e3dfb5d07dec1b84c092184e10c03eec8af58e60434bd306c0bba3d48cba440e1293c7e6780b1d65bb8d5a670f82e6ad293f5d162940b57b46a382861c70defd697210528f454142a8b43558784083a9f08cb85ee80d9ed401ca73ff6bb8765f02a2d725ccd44e373806e01862eef182458ae02186c0c203a45ffc246c2835733809addcf8d2701ecc432605a0b2160447dba19e0bfecc14bd71c42488bbf94300ac7222322ca0b101b26504b074614ad05a2480104404f940f381ea10e1dc621186ac48882452a1c305704c4e80058821017394216dfede88a311c0f90fb1145450316124103c637c108333082020b405da2d74a5f3de8415a081846620c6ef830008608dcc1068d7120b122405c51090c3d1011530d762464081904913f49d4ca965c1535debe8308c1903b8bb7da7881697c10a1c08e200568358d2700387d4a61578dc803d2235270890e409bc9fa5256f8cb310b672737e9f387a5ecc1bb1a09fcbadd1e92e20f3c280445d020024401cb209701249a5c5017400acabc6a6b174ac1e45a245600a43c6eb2c241001c383080c284f26cd47a8ca3550f5aa106007,0x987936143c4af1eaef29559b995c3b0737c8e000b218a0c05f2ec4b82de1328801843cc000040a3391850d52381602002f0ba2cf20806c0e295043e48002041020a00000aa889871810715bc00112698dcb0495408861108540084010c91512f8c903028040cc234eaa49608461a0c850fcd73e3510200f8acd0c07f03f82808089800090d60ce9d141bc1a40339d04139c5804cc8da0d31f8262321291cc03aa81bc40102837040020e741e9004181ca0950c242a2e60d3a68a7309d40072105be3d9a064200f020011a6001375c754eec3821c006cd3acd003402861f8c1a04a08ab96bcc0042928118ff493416169010ca2002abae17003f0110d44ccfb465ae94475b0fd73c4729ba0eb23144c65010c59bea9fe54509077d609a2a110cd4c528a4dc8a03260931819c48a8219c0322bbe42a0778229188281aa581ba9faeb94c7aa84227221c168dc2c1e10ca296593ad0553d0de660100aa480fa0044eff8d65269011ffd51de8fe2619fc8a74a0d43a0008660c2cc29208eb5b453b67b5580fc64488b41ad112021200534020f71004668288bb0ec906a31e2d5b8c8677aefe5963886558c0690692aa6dbfc0f77cfbb19474e0a199f10c50885e1303822f2009005cd14114409ec93dbe2dbe258722ec62b3144c1568bd4880c040bc31ca302cc364d7ff9a20e54c000a009400340020ae37d70a50e710d69c0068037120d102e34fe8e8dfe6262830c81042ad9483d0c4a380488b14d0320b867333503a09130a99041880425866f35ba85c20c281379642c084e02510b058a3246ba0ba80f89256aa204ed446d44b13ca4ca8458237db110219050ea26d64e510526e50562021156f51a0bc3d7a20609121040cb40b072d54074b290503638570068b9e8492abcd4001f9e0fd0ff0524cc869aa03e288b9dc607011a283d8831dab820c201c47056c15032c678d08093c85712c9e4301046811a3d54e962100480920122362caf6800066910346789ab2108c211d04085120080345188e9ec6dd020b872d0eab17bc86b0800ad893f0cc5a0157c0537531939324c720be2f11b413175178d07f381f06f02afc5c24d926c55f63da76238b0fe5b6e404a099b258031e63baad5e94cb49282431b1c8521162d920801000c1080f2d4ae148e306db4608d818420080848007f7e1206252a97b9a648d74420403267b803f2528d921d5a26238c14751864de84ac4592d33540465280a4bd840b97c5735faae51eb479d39a2a76458cf5067984211803c24c4204ec0eab088c0649f1d00040c28a808e8012d27600148b8e400180c473272089138a102413d828121c0170170a4505f52925a26648a2304f9362e8309425fb5e190759f66a99edb0408614540340deb6703fc844b301647b42a1480cbe36601f4a242dd851b3025160cd29118c5421c30,0xe4f41ee502067c21b62f255c1908dc07b3c34c8ef227155263b524e4a7e8eb674451e6b4fd327c114e7c747fd761b5eb43a65f8dddf06e7d461f7e1b37efbf7fca38f8850908226d5c58c42388e4429b6055b43c8fd1eaf78832becfb54cf743a67706e6fb34fecf1cdb98f3998491f8600567f7f0b42b0346feb988fd7407a6fb650130d02e52a3ab11976b020e4b15c231a88e0af06ced9ca0612d756a8e55566373de9ab59ff74b1fa4de9884f33eba6ef763ca01ce4fac72d23e2a3085052d5424ac43df00e15817c5066d8e306015c236b01201cffa0c00d6d7c69fa2134037c119010aefd4029009012c128437dc55ddebd4c60a111a7280800a2c3eb3a1a88bc0c9001904a846520e0683d08b461221814d7c6eca317bd7a31950a88effe3c4210ec1620817098043e7b229824205de884c005c84a7c0225ea1d4458df4757c39ee28d021a8cd7892a0d087820727a157c668cd019099ce755804418bf0109eddf1071016c804ef999b96dde180751588ff8dcc7416a43554006255c85aec58d8f9b148a6e324c0fcade33b7c0012062b0a701f026d80741f030027a623bd8538c10b2380270987fc2861ff8eb3edf02e408b3e5e1cc5225db8f683c7b7247ed5f45456bda31ff4e2a2cdbeb6eb31cae8bbb2de22225647ef2bf93300daf1c101788997dfea1f2377ba971500f0e003805e7fa9faaa5e1f8b44fe853db1286f87b44ef96c12e67395433fd7f5627371f8a4fbdfa0208380c8197008866585c73175e8372cdb51c475056fb4808d34f4885577911d32e51ab480160d680d640017df604095a8049aaa3cd70f1002bebf4e070c0dc0331055af0f0ee046302f1a44bed7cc81324dcd4191712ec38b08af44284ee3448ae208cf01e90ff831042f255452c830829772f0143f9084d8926701d38d3d04ce00020505926ae27d2015f8207d50e8cbc4a8681621e0030e83c12c0bf896a4402c130820f116a0d845e4a069c446fceaa559a7899350281c98c21a9a91f1568329108b8ce3f697f32b33bff500b199453ff0eb11b8045891380091690eaa440a1948026c925a6d3cc55150c4d0a98123448a102c2585697fe00129d8ec7c6e0caed06ee98c7479929e16915225f40b12b1d8bc1384f48c6908756d5c4562f65586624de3ba86fdb6da6ec20003227cbcd85fd545d7074423da568259695ddf7f2d94190722075a19fab2c8aa808c642e8bebaac6831e0e3ebb3884ad9bb37b87fced49c0b2de802afc2a1014e5f2a844972000dac1cb7b82b761681f68890c248e8877a906e3e46a12bc896dfbdd700072168228c42d34441883420440015ee88c40af5f22df6478c45b8405d7373c4419c0b587fbd6d36e2e60b8c60b22ea8df3ebd1f03310994f622954bd2fb533fd949313ef93343417ef81aaecf510ea246e8e0f54c8ba7f],
[0x4084808c18402545941802ea5c6817048360e530ffa03af04115b53c9f7ed33ceffebdf277657c23e714905f173edeab8503d52f2703260504d8e868380d2c6359388e125474c6e0b79638c805bf9746a46426dbc6e3128040c481cc255228c9385298d1423d2006fe8a322082d0145cbca141dab0600282b1835470087b0b006dedc6a1d20603766301416f936847e342e001301120180230ee25e69142b6b21841706b5d84655a03b8b836d1e06624ee02004270eb58811850c121dd290059169fc046807361b326673866e1c0b94e0797805125d00064b92b69a1d63616b303a5aaa830a937107810f441e72056001e812010004a88e918d24855093a559a70050145af42af22b8dd6940c90480b7282520116002a9d200403662a9def9e361c7e04c0e7113d0e50435af36ea34208b3003e2c31dcf6175f56051a8cbb8080661a547813a20dd89c077320cb01c10abc1ada102c049cc5f03109240499e8b13df0d9cd2407c003e71d01001135891016e3769001f308498005661821441f561cd9113135f6243ccc4c017f476cdec5e03af918b82480167f1c5b4c20f578c840012ab8d352d3b9a0e148c6940020481103e9c39a3d06650a88107681fcbac50904d6cb228a99c4f80378c4105048d2b8ec00114c01d584b8bfb6a4367a98d3f9fdcd491e7a28643f9e8b597830d80f1f7fc3504828d0ab114b500a9e00f88c573efd13001612ed19dbd96312caf6cde7fc679a002648032118a8b69478bc2c970e403c223a2541b0929a82145d0b40345f21c92c850a1c002c0456040901004064c74786d44506107614048ca04db40100f0296da057d6f955964b592256cffecc4ebf43c300e2d2e43befd602aa1e371b4a0153a29bca18c38f4a3901031269c3011b508910210b588ca200f06e84c09418643022820ca0408451110338bdc155eee5029d01292f16854c161ee6ebbc2e33407656b1b10a2866000202ca3480c013321cab04803430e875158b092b2d2639710a0c86088ee45312352378e8b08d50522c4606e7bfb0361000a100dece82c0147f254c8000197d51892f7421842b861cc76a36c32721456ae41a0600188541fd72f1090349dea26e5c245081c9244200a104c1500e84048a3088cbb0f506d282e421698078e211070414de7d84c151239c758c53ac2820a42c8b297005f2141c01a08184a680e64f46c7c104cb8788e06f6c8b493d2e244390c9dbb8953bdd25da9401c2c965cb1175a998c1f6bde9bf20000547b0f50006920c700535316bbfb521b92167614fc6d95101a20219c804d62004075bf6b3b572008312a77d95760e86cd12c1ae0b21b3208a2089041bca2c880d16b23cf462216930dbf914904e05bb4ee4c2a6114190b1f6c97f970f0709f00fc4294cec183d1a88005d4c003140a1504285ebc400976681,0x1b86c9e2dee0021700932a4965a266b0c0121f994286c48c105ebb40d1fe20b4787121a0da64a1a8e00aa2b81c8c5015c7fd40302d0031a156afbc1ffefdfac95f0bf8d954b34d6e5ef99bd387281870432a32e51b40c693a33c573d528aae90a1618fd633bbcb5308c007d6a0b9c86461120409aed86ad7833a6a10de83dfd6d6cfabf6c12ef90162f87258792e242a162017112729704c4318ee9033300f6dc47c3efebdfe8fc25d0a5942654deb62459af86ae0100f240b1d289714c90b8dc5c002c2dc0c219973c64a19fc6500290971d14004942c02f3fe2951b0aa0c0ca000042c04141002646e6d9a2089826efe524cfafe650e69c80da2d2bf7320a82c068f816389d82974101cb4486a4159f38e042d7683a20223882b44541717fe220125fa3baf814e0800e778bb57e73055d5617e63c20a5114215451a38405878685b9d57085055f9308a4415100309502648c20900c2f5a44f9554380db5030b010c102fce24003f4130c7ce6100443dfbf068ff7cfe700059639402380a890102afa2732670038340a330a1047471308afc1a9cd0788f042f95cbaf02cbc0108142d1e9e745503dc90988fc003404c0c0200fe14dafcc02206223f6388e03ef890db22b59f07c9839d606a49a24050e9291d139900eb49c8871f955f06122354f5cd23407bba281dc8582649f8e757fde0fcf4d1c03ca1d1286040471f02fe0c57007832300481001156402012aff73e8f8a60a90879a3f43c6f06d68a83448b8cc2acd612c2d436281e0068004263302b1ac80bb4ac3b0d5b674a85544096d79b5d2b22b94172a55ab22a8782511357fa7d8805b779aae7fb2484b012c5ebb00ca1b5704b54506c72c404e2cc46c4707043542e922a389e36b4a30671a539aa9352b832450c4e1c345710c84432322069d12e0842011e1fb870641f7d7a707fcb614b98d831c475af1013e1b8c250885371ce4e0a12866beccd8809f99415d94c9cd104247fd098206ad98e3509e8f75ae6e9720812c82f7fce73733832d8a47e012d8018083332208f04104f7ba34091648a08c24cac83146601516d430ecab28727c627699936545f296850c81b0882790244524054f0632ae1086983c44d0cc000b36230b58e494f4d04b5ad1fa5d62a01237876505004fb01031138fcb26097d3030b636cf8aa2ee757795116a13213892ddb5c7800356312d027c660da57419638b677b2097d2817041080f5355d4901068e90866a026728092050d486f12497b31010908223c69e269780b5013cbb7dff35d3c2982c1a7047d9f51efafcab3426d206188bfb6f6f274b0228468efcbc743f7aac2880a05bd0c320b0a2e1a07b61d848ca444520d6afa60a0aa5ab61cb8790267e1418a21201141a1821613e148b19d218d6c97b7c14d8ed0b25e00068f20adaa8e239cfc6b39da049,0x64ec16a50205ed21350f25f802194c4b80e9a08c52247c40cb10acaca7e93b4f40d036a4f8ad8095450eb66b97a0941d0027c3a51dd65dd5cfae3cfb3fef2b070844c78078040060285ac0081575b71969916aa63c16b5e4cc4332c2b17f5c2fe2f2204a4e9294807a290cf49082852b8bdc7fe370af562b6cb39847e5e4400193410112ea8150352d919faa44d0289825228b5e9ae66a8e9865fda1908935d5806372df5aa59cfa4cce26df9800121a1863f197d9e5c0bec9d72d2e6b22f77a83466671403f0ebfec59a5e60087e02fcb402256ff5adad5187877e3861483102c88906299951772ba675108ce8f6caedc146ceef5d8d1182472ca2a2feef4b780288bc211b40800a141d24ef6944c0500806190493c4d64da77c6a2a730a18f5873d00935902f84990c52eeea12450046657e85c4007484d8823ef434ff45ed4372c4ecbd68dde9ae62782d2ebcc28012403685e7d3f704c0922abb833b27d7ffa40200af813c16c818edfdd96cea14655c35886ba038bf566df732957e56389a894838b3e24d87c9334394afefb87c3c0607a2201654fb23f86f5e0dc769810ea0ea6c051bbad0650f017828429d2db76b6429e824284d1c75e3cd1856524b8467fffdf4c97401b3477ce7180e200114c60a7eeab3faafa1175d6f0b80219897063618fe8117d872db62c9be430ba060d402882634c62602e734a390816801f220cf8588ffec6812e6238fcfe80508013065d8e4ffd95c23c3840805747c0665faba7e40e5b3aad38487620a16ac1402149179e1f198fd90bada07f02efdece00f92949e62b0f6fa87a9ff08f0c5ec2bbcbd7ad34899d4120050054ee72546187d9e088e55e9e7a309ffc78858709281b5ec26d869be718fcb211f970dfc35088e216bc850da9590e78d893896985e20062e045009e46470ca0e8310e286e35030af58205556d28994a8e29b887592eacbce202f882d4a0801450fa0f55f90eb2b4380e8076a1b7399012620186416921039c484418005a010118a6c8f000c8be5a1d3130562fdcde0f0d9d8ba05ec312c81bbebcce27e4b374806ef1098f83d415a8700ef66800820209a9929f1c873e71aecda8d3f82108ad064e9d4743886b29fad451dbcc907f9c9cef3ce7614960b940120c240802544624f6baac254a61b2641bc030a709cd5d6dd0d8e56c9eb48565003485ffb252d0111071688c5d9fab3e9a705e4442ddad00aa2ef684a62bbbca6aa37926f836ce8c97ac69ec20ae62b3698fd63e3a054329c5ad3255d38481208429a8a8102428cb39022082924e1540e985858a3409015ca6061d89063498340cdf9102cc514812855fc5e4014922a1621d304285f09824b3758f6db162e9a3c305b07a01e35f54758403c1a1f62a902bb90052fec445313ef83140457ee93f0edb43551f5ceb40f50f8bf7f,0x92124042d8e39b1480b00a833e97103c7318f211a008a81cb826134848161018192411000288204c11800810000040006bd08058000620083910c1604000c498576d3f6082ca9013f6a20e631a0840a2946d800083294a13217184310c0081101c049620214c694f0412300871765ec23003880806513d04914d43283a0b9f6748045c04302f2f82096e60d53e49d740c35900614509146344891052c6e390a277988801e54a230993c0190067e9e9c5a01c08f010e019416600d391c04860726e9a00870b205904940808610100d40232a3800be9023178a6800800388800c01e0520597840688c1c182c13e0646b900243b0040b3a65e0f6096c2950114a0c00162020060290a4d0322d51396d90c6b53c027e22c391b9e988310cd0e95670818428700c161caa82073c9115c992b02118813003d82143e80d88a3462210723c85220303c70896152a805ccf244c28f1208140099f18fb0769d5c05b20f6040e8a010212606001140b020022fa0276b0a30837002e0783a8cbc244c60c2b67054590c340000019265900610018850030f10014a2004b0dd8078380b2eb8006345c565142648d2f0ad61ea600296293489494462825c239e3325500e128013472c200080b14a1241082880533e1def72d270400554905002d8000108449082720c20af08672a8078c201d2645212c449d207c6ca803530c54804028d760ecc24ad7907a2c810116201904421c25104820000220490420b75c5c5a56c80005390261358103474d000468689135e912b58fcb6a96100664c26745a5b805a820022de0a628201c640014d10340e2231eb11c4042848082242ae1dda018b0b01aa1a602203221a034365da6128067a6840524880029d6b255083135dc10903642c4a010ccd6b48b23e34640226142c867a1587dd9aa88e2c1e3a672fd008c01fd1d8adfca03878aaa2652101419043183010000210d7046a1a852e6bad10d00682f06763761856305a30d286a818ece2cf02586d9272fda73d85f6be9541150d8a7401a122cec29904008400006e84008172411652082001092f0c23281828a8187021a0048e30895513c11dca7d41a2ca10c01c29002110066ed242a10022182c77961093cb632492241003403406b8b2163c0e3ee5e0b0a1e622008020c1041230065d8929f08c91000018108c251218408210982462402045a8234a26091581e22054c310db2028202251045246cb4b55506873040212590041012242028600f80008089230891422642c000a100e2a0fbc1ec31a94244021e1914002ff5bed4dc1da073b3a587c1630168244f86f52e2d5210b71980ebd23f4a6dd6080fa18c4e73d5e91400f3d109e05308400609202180ea06e1c0404062041084ac774601b480044104a6221002b98824100cc93b6010121d024a42a9132150f0a6224100],
[0x8571bf54a15e78b8b6685530dae999e737e24e63ad6353fb60c5de8150168923ae23c75b0792fed50e76c6d7c3e967fe53911fbfd2f9efae80f1c0800812947e7679105d58be018f552605a3ad4593ae0111c988337d4b171eb1ac8f6552eb07049b46b5312c7cfb70477a2417282189e6df7bfed7322928ee84a4193963d78e400422a9013ea29c1fa181717c5e6700ee13cf1fa9c20c719c9c9dbb446a6b305e03482027591134a735af9df492f53cb18d02bc395c5c61a703bc1401030accfc39dfc0b3648b4301f7d4beef0910c9dc8eb352a4b4c1f85efdc13828a95c25c177c77102befe8675f6c83929bf14992149a315218788ffa6715ff6b54d1b5af0e3000a8040153fcc1c40884a01b3b87fd3c581ad7e5764577fdc25545abf51ebd791abfd4fe71d717d0a311de0e6820640be3b30648848a2f7050a700016087316d5bde758b7604b5edfc2a0dfb4171ddfd53f4625eadb000deec2f85f49924051b4e951bdd8bc2ad463e75797bde9cf69d102980ddfef40c8c2ebada9c550c04734e04fdbf226cf8e336143006dedcffcff4bff4f3b734511706523144affa996adb4e58aeb832329e7f53ff3bfa3b7eefe46838b175f3cc84962dcb78f8d3734a5f54afd5abe4cba9590aeffeffef311df9f23b6259c727982fa7079b600c0f5c503001aa1f79bd7e3ec0513c6cf9f3bff535f7faddbea7eab4e647f96f9bb776ffffcfefb6d12f7f9b044ffe2f4747b758712a786e08000e5f03588d04af99a095da7edb5c880c2caf93e7ba188dd34b5e956cb096092ffd4e20e434fffdf6b19f3d9531b2a1b2f47902c0f4e5ee10502177248d676ddd682e9658ce70ca821d3e5f09e0f4bd02c2b7c00ba5b0b4046efd0000949b404a02fa82d98b3c17ee61e8c7e325538b32c2f6ed8fa289c79168756f089b71adb8c427d63fafa106491fe80780f40380030611aa1feb8313040a39ce531cf526d9c74a0720880b415bcec2e5b4906e3fbdffd57a8a59a08e7c8c2da12a75df2233103b9ecfef69f2757725ea72cf2e08d5d37cc07a7d6fa331e0a1b7dbfe3210505954f2c773a60f5e1adf1c231811d338c885946654e75df7a3d75b9e8feff1ebc11c413fa6c2b968ab6d25bc5c41ead4e13f20e20129b47236dbcff14b376cd5b15e8f857b729515008bfe77c301f055c69285253f9cdd640246ffcb3a1a7f710dd4fdf0a2ebbc6a9b24e5acf995fb266fe2c1c93f0f5046e74c4bbcd693dbdff8d106df24e6024195ecfe4f7dc30bb3aabff9828de25b3bcf3f47ce01360c64e6343ae54e3af6ff0ac0f452db96894e683f88d8d2df5857213d6627b17b2e91c72b51dedfedcf949739d2e073736b21cdcb6087af4dde80570b1ce3fa41ffbab43fffaeb2a83d600c0a450f99df4295fac26b80300f4a81fa9c81db628bcc6f76bc944505eb6,0x6de5f7f467adefef34cff5ec641a6edbccada1c85f745e25c7eca93135e86f8792022eabda0820ebc40925f9bf3e1e0957af43251fdf88138e0232f9747da82fca0c573e01742bf07485985776e5d114414d705c7bbda79fadf037a331de9c54b0eec653abd09dd3fe91acf5b8c6b33bb6f8f22314fbfefbf8330f91fc182767f8317714f41fd1578d952328c2783005330a7fb2a633f05e1037e144beabb58cc5e02cf808a489fbfdea42e30273e581130bd727c3873b064939acfc373f1faa854c45af44d893e6cde8b0df10e73b92c94827a149db6e54187f4165dbdcacd6974828a4c6f4120a610823ee5b239e2efcd65dfaf440868e5988b5508e60a0b69879afdb2e0b7652a2a0696a726e620788e1d242c00180cf0dafaab0590ce1ad045733be3f984bdff5eab7e08b0b4d5dd5557f41580a232ac8160cf0b3323f9513028181003ac993aed1331071bb13149848f4688cc20fa11e6d7f402480fb9cbec24014b39bbb7ecb239dfdae03204adf75c4fd6ffc1c7c7e3538bf21e2d49038881f250d084ac508f39f9fc3cbbbec344afe3215c7d873d090c0fa909448598a7f2efd040203fc651679e51d9b197c9f6a0936bf6421cc5e4f322d15410c0fbcd85ed47f3d2c436b676b56188233113507316c8d4cdabe3a1745235f80ec44b90806d64585dec81adb62dc4295fd89f2fb020706b0842446a6b4b4f4017b04b0a84e85e06ec2b7ef0eabea48e02509333865dffec859f7f4ca2645e04bd668b05b7e6cc97031503eb19ecccab01b6172054baf4219ec15d5c1634b935b0b7ed71b2b802a2735b9ab28803a117a65fc6ab8fd997dda6bf419130b44d0102eef68238192c0a96decbd1337844756196e0a863ca4f9b50cb86be7f77bfc4fb43929e2d0c2f87473f31cfc0f1a0605430da7d18f9173546b9d13ef9f38a204f8e74020a23d387ac2db15dcfb141f6ed73c3547d35e9f4f0c2e541667697ef314e2c6b45e8d5c9ed4b06fd2cc01ff7224c0de75c1408f373e6077353202020c10ac50464d5dc3f64f3395023f227e1841041f7c2f268a8c78335fded54480ee48e8e90ed889e92119ebecda0aaa9222c0d97ababeee9801b2d651aa377f9953ff2ce7a6cd6bfe133e27da6b69c8178d3c040f8ba6c3a15bdf10f2757df257512a74cbff66eff8b79ef38ed646c7c151405fc59b2861a1eefcfb84534bd817e839e39cdec6be188d05f0dcca019a7def43642e62f9bc3225dcefbb6e611a8c4178e2cea83814d3335ccedd5b28e3452db48b044316140082aa3da3ea733f8022a03fd8f2a68c5a4c1a357c95a5dae059d2aaf48881084ee97c613c630e00f3e81f3385f6a81091d0c008ffcf9c038fd36e1625f27579807b5e31615d196b56806c0a85e0e8b8e4502df411221793cfe9ee494ffc663ac5cf7afbe9bca4233bb8c7ce,0xa0a400ac5a0021603d08a022486a230480413030008410e083d134bc81794885dfcc31027365c289b7048144a4569e22f189c70c0200200400c8e0242808200941188c02002020208fa39d80692202018080428802a100021002ca1008308580000a008844007800121820f206a40581902841c226000d4900802e6008390402a60000409002100a0643096ba098448042020e105111000000c40184200804320001a07b54806143411c9006e730683008020202600028010a80092c808e0190202008a04a04d00000009011068cc6426080cac0000300262e8880410eb01014832510e3e1e80220e89208aa050630102e2200100186701d00920095081400808923421f5bd59a00927d9a4497a0800b02000100001a8122080210de2a10e3204082c103b46106a0000a4303161d6721d7801702392424416530008138c026008000a06008401120225046e5f4048e9c6638092053c181c07f0114d03a41c58010c1cc910e40400000e00c0206813d6f50020470444070820100902100402a74524522530300600040c8d026010041000a1000000068870440707819c43a021050d4434042401270010388804030040481300591440088723ba1400610010800983000881158050908000218080505023b1c480550501000d411814a4300098080030088a12a82008e40436499420c00d34fdc42088425028192b40058101c409dfb078202110800011005000004001644010200900060b5f091684e09622150216c200383942150c212012c114027520090e018525a5882581650b47242006605180006908c000008010449186b000200240a084962002c7d9042493d9fca1a7dc0c50016094004cc2c006929500c40408000a0192aa2d91ac344c22fac000100841a1120428420c130001a000334904c18501076690632028508010040d1c998751c125a01c0016001480001602904e483c4154323482210482160c0a684c2002110104001040000430400e4e18f12d021854085022867781001480181c0098f2000c9a1c0c2410bd8814810001010810a480000008043002020141090015000a00984018277025702a25486e7801080900034220014c402832910411a344e1454004b222006000400234c2638881b1800200028d042810820a1180000c8220e00012030800003003a0024450401b288012101600020008a482224030210404054219250b0882002503f40410c7b5d415030047060080008001c098504049604285a12f1810090202900003848c900902041a230000e80010190406500c5090c12254029202902ca1a12805230208080311bd2103fa8c0080210a801321a000778409000440050070022ac0030920d9898b44e000054484c2ac02001010906000000309060013d4090824185cca0b00011000300b4300020141e423826281,0x939fa1ba3a0b9189c9327af1d87055ccb778f0d8fd4c9ee1934264a234090214a38a006bf80d8250400ea2aa048812151066608a0f0ff58f1ef270f93c7f6c9129a4471a783c019123058628713da78c09b07392e096b584dec09312753d552f64fa607b06960000f0a01cda8090a8a38ffd11c0418bd62b6da3cc7fc7f0480190112b98fcd11ad404c8ca0e0091e0c92187df0c3aeeef3fe8710ce1b8853496a07b61f84a27d8aa4ae4367d9908185cb116dc4acd9c51f7fc96144d094789a318a1db75b808c29ef5b91fd88310008fc1a2095c4d868faba0052949c012ede6b5c09e1a20210421c377502041889906ff3cdefadee390160a709356abbe1be4124ddbec52f4841f1509a452b0142f56084dddaecbfc7c0c3e545d1826970000481d95c3c018a891eaf0598c0080188dc22ec006d3b1e00d5da018f3ec3b841f681e4e6a94bf7eec54186b21002bba7c49b873ede2c2e1046806a00aa85b22464fe921062e5aa4abf6d1e218dd95a8280a8af58863b23000468730e53ad1b9400152a4c246cab55bf99130192218c281fd5ff9c05729638013e868640dacc0dee2a282c063d874004caf461133f4a6ac2005fa01ab2441480005aeef8c5f5f304275fb213ee07d024f25fd96351c0daf14e61373aab2fe95d0aeb8495bc084fb00c43a3a0c610517850099880062cb2b62cf003b0907112f50c1d0a6bb807a010000010241102e4910e08c228808254892080437772bf95c2355a933071da5e2dac53dffd082c4ceb2cc6d2e1a4fb108521a8168b2de4a37403e12e0e059d69112201f589067f55ae36ef4af8a399befdffdbf3f22445b95080eae4b4645011849d37f89601cb33d814c38fa4928611960f7c0b6fe2dc483541bc3349f04043a837c955be9210689a1cfa81e3b1600f24b2a181cb48b4e1c45568cfb7aea10c3434e0432d8d726c700a0458aa5c079a9f22b4e918a4d50dd8e51813fd2f5b511e3882aee12fa69101463879621a0a607505221a1242e0c2d08dadaec6dc6c9060f81e04378e0f297808007d84effdefd82075b7df7f1c33be771e77eadf4759adf71f66710064a8c08a8f4d69791969c05d4a6d021998d3107060944948218eb18603beb0dfcf89c8e277c49ac8ca556fc638811a192d907a59d14aa3047b182c309de2c7837dbe38b0407e5390ab8205776ad3de1dafd5cf3d17c55980dc0b1583031665270f33db110c443386c10008048c263cc606d523c138af0578617279f03137248c60df31de95b7f383b700502c9682549d2d2869c7062b038211483000c40309102a04bd3044014d20ad891ea2982618af00541c4a4826054124043170802662bf304f2fb850c413d8cb2cf1406000b19e48171183c50282295c56f069ce8b3f2402acf2a56f711679625f64fb2abf0cfb43d53bdda240bdc6a9d7e],
[0x7387a9bf3a5904c94817fa5fc1644d888c571dbc4297fc50bc74649e9be8747c605d38e0d8690312718d39ba361a1a01ab64e0e20d066437774f3f9b36ff7bc1a986c7998fb1ff7cab5c83849cad0a5bd732f0670814a9cc8c4e76df3b3e6ec7e9f219d6dab9a498f893cfd7c9db9e3b42cc15c1e9ab572b6fb7a893c7682891bf63ab78f381dc15e65ada8982fc3baef474afcc7afe6b1eefd32227b5c79edd927ff7ff1ab7fcea4cce245e93ac1afb5792f16feebf6904da720121fef17dbf73f7d999fb9862a6cf9fee58ee96ef12f375ddb049cb9c87656f085da38e7ebe8e8da681d8556c8fc800177dd340e836ffb95efad4fdf97019f691ddca3cf1e03655fb944c02bac966f83595d101d1d9473e6fd3ff3e661098544ec0897610ceefb88fc7f999baa0171b0065a616654066c740884be9a93965a0e85188e4e9fdc09c5d38c68f3ba5f7a9ec8c8e20f5d7b0d48025ef12dd62319220715760263bf013e210f2d2c3d3f5e97cd8957ece55ef961dc8f385c410f5a531f96897a2273c9aed2ab4adb9bbd3219dec90eb9212c50bc06fcd8f787fe186b33e63fb3681549fd51fbdc8257c5eef809b624f841e60926b28a88bbe3081342aff0ab6a272c87e7a0bb457f7adb75d76c746fd9319e1493301eeb3ca2655afe7cddb0f522779fbcb17f78dd3380de8bc5caa26d92760e08090f1c46aa7c540647f4f7f873b4488910075212949dde0562e981faffcb70b0a48a17bf954a8f2fd2213e8d5f3d2e438bed782424e9a1d3d212682e09e9ffaa1b62b71d2934aa15243b0fbb4157a85cff19af70191a7dcdcfbfee231efd6bd3d1b8b24cf99052227c76426145a3f8373a571bf57b5a1f9effc614083b0ffc4937dfe0939623bf229f3d101cffec415ba446fca2e88e300587fd57f142095aa39ab1f3f047de95bad65c39f9d6cb76a876edff53be2a5cfcb657e007d543d7742820fccf25fa19c9b89a1f7fd49da3389928324d138a581015e793bc71f5cfb1a6ffcd9e119fbd7cecb1fae3351b7633f8f850321b98222c7e9faedf74fc8f711f1ff3397a1ddfb66befef5f78addcdad297f089daefa0e5dd2b9cbe33ffbe5e1e867dc4c55aa330caf1faa0928201973945accb31d9ad56e4c7dce646c037e593d7d737cc9074c731f63afe0ddbac3b7c298c3ef6cf9ddbed77ff2cc603bde9e2f2bdf5f58213d4835b8d85fed3b7238e77770973dee88ed82cd5c0304ef60c8699eec9a023a03fe2eca8b57ca47f1e65850deb2bc5c874502fee1a31acc36a96d9eaffd19e3bc86fc50875f0202cf68f51c7b618febd24f0e78ddffd550bcee6ab547901ec48f51bd6e08c15cfcde5fe4dffb3feb7f27639e5fabb3e3847f9e8dbf44febe0c7cfa928522f77e03fdbe1c91299094ee04339024b227c675e2dfb7ffb5b8512dda9f1fd06dbd7f,0xe712894e00571c4092358a0edb65998c3b055122b2b30912af51487abde0ff0b64dce8d407fb7f863f714985f17b2deae8829d4ad07f8218c05c4e820390065e627ebf9905b94de17d5905a738518dd24283dd67ab042b1b54fdc900467491a4c5884f303d0db84b6892d322194931c3a2c91c152d133d28a81d000f380c27174642a2483bdf42956f50188184b4d3a6f2b15442b016066307f3324ea5e330e956041627d080074c03db808202a4e387e78d219935db20db7781112a7eb17cf77f77fc31f314e3278f88aa7e838eeb56f6d6f902fbcb137f6d06882a2377fc7fdfff77f998ebfa9cd8901355fa567cb123ad8215011b71682784487dc000ef51a498305adc142fcdefbe11869001ff910df18e11344223306d0c1be39963b8cf85980fa6c4d89ea0773d0345a6a6018200a18001bbe0bc30e668480a04b529e0b581280523e6ea81eda6848eaee477d787b361b2217b1463019fc48d5f6467e8b0417cd9834c4ff821ec9f010eea17b42a352140900800937369c338acffd76ffceb69c07134f98512251cf491cbb95ec519c263e7b9770a9406873b62d3b7262720418b78828afc3326076f532862834094972fa801aa1205b149b2b2e0a186bf5a04dec002a037bc5a8265e6718eaf0a78f9e5540114266578c526f0ffe504b70a221ec784562fe13fa76a0e01dc2790008398a98b435d6b119ff8216896028780be870c811101cd00439acce5680c55687a78854406f402e271a006c88474aa443943bb4c7f462154f903a749409e9f3c37267d2681ccba4480e1306ebb133fa0cb644797458951a95541a0f5befec0038294d92cc4783e28053e6148004e07fc41e1c9e953aea1f7e5b9916134b35ecc1bfad11363159a404d33d0a153c074019ec42e723e9c2380fa6dc2e85884dc84c8a2ccb23179a3c72cfee70c77aa99321dfc5d881b32670f8a1c7a609d47291403aea135fbd865a99087f306e9c82a56ed3e834596a328dedc59f1b997174ae3d816c6e5517350a417038265c4c384285f3025039446cf7fb530dd15b31778ee09a0963d35845aa0860cd06568e5e10cf478afd8be2fd98381c2bd4e3636f625e0edff6073bbaf1505a38f6415413089651540e9461591241236fd4a8280703c6d3c5df6b63e408b76b3db5524f52c8b296d5ce00c1351dda10a1e2188c43c0812cff29702855e34d4249fd201fd02ca80a7fdc01d195e89162053dc3d0afbf3fcef3563f551aedb601b361108aa7cf7ec681c288d1560383d63c6887a58be80c01c03c73819e513068ff906aec66c13c0dbb9fba5cff8541c8268def7e595f46c2aa50e811e2f9b519e2926800c4d885d90ce0c3b1f9fb262295a216134e879ee153865db5586ceb0adef7316935161d2a861e60844c492a081433112b26a4d7e183100acf911a4a10404252501,0x6408480841a506045bc40030a442015840630c401d624ae58ba245ab24011b2b920b024f02098a180506820381a0841c1002a1a2325655f400e10004c9029066208420077804200c218668c8c742a30c29180b8ae42a10203300012cc0637a1b4210a08d18a2113481bc2626260a1306cc3401c0c14dd40006c1f640016440c9088800ad03c181681280ac80038420900886934e1cc59b82a8650ee1e697fa908803400102115018b4e436bd9053143808e00b010f89c92ad00647f86b3e643f122fbe7220734c7cac3756876e92e0cb060838541624b283c868379a1e16c170788083025b150773896ff00aecaa6641016e23000a9c5d974078268e218e5551e3885044ca6201121009ca82ccf80028c20203fd0dbdf60412d064b3a72ca0207a08f411f121689b0cd26c2e4101645d8f52010e042dbd8044971b0c5a38926a447b7d78dc32fffa6a304f2d6f8bc3400cdf3a0d7b52f084fc621102a33b1f924137a5224d80008002dbe143796fae1f7508d3059013f0581222041a1a775e288ab410310bc3ffe7d9a16194cf80f8cdcb043bc9187e24f81b683bc49dd741d9c7b8c124a79b7280e139f950a6d6c430280262806b9a550d06bb88c01ddfde0004a7a5fd41e15a887438159d051c0209d8c002f263b730f38b79e2ea048033d8c237d33186e80d1060d382a1525a32f8021f022770447a8296483482481f003981008f8513312e4810e0d9c1eb1a92b688a7e41f1e63801fd5ce863dfb452c2a6c56005e15a9b0afe596a1b80892a73d423588c1e4c82ea4153a791f6b20fd856041925db4449ec6008674c50c780000a147c062a2cf30453010dca19c95e7b501a0561c9e9602a50e4908ff4a1e4e1e02b3cb6010c808ae254cf298ad88c102026cc25813118352a58800853b138a5e0243c4546449b660686a19054df20486252004116005060e5860988293872bbac0e82c30040676138a68222088046b9015dad143b608286490010326060b92df00083ecc98502e01249010a9ecab27142bc9a07202c562a0658030c8e9b28cec122af75df7ffe3680923197a2c193e7036f7739710de4c140e3420f293b96204215d8598bbcafc014348f202e49db696c98836c7a18f84e8246680717b5b095a04ab0690a00921418f1a890aa0069188552a20802014300c01298820280efa295a6ce5940a01a381a540204d0f15b60444acf379c749e08d2590ec0102c0480ac28031e5befc04c1c0498d814bc68f56b91c1b4203fc00204130231c581224cc083c01c254300b2218fe75c3910a491193c1590c7e06268344ebb399d22108190221034083317c00c0b4a36107304151b63a8a063a23442000c01edf302cd8d913848a967ec5a40e79245613408c81648e1e01463209d20829c444496b1bd88d820e9bc2183843458d462b086a605bb0,0x1400440a00a440081800a2727081048140010029800942410811089e0241070542a8000e4814e30038b0030920814a84100402009818050ac0c06ca80c2808142808054014cf00ad82b442b8a0c52428b90f508a86c08638d4030020400f08108c9008001a128090621013741201405100c0128400100011402922098605826ea88c700104109f99030458520136bd83060808401101007823c824350404b3a041f0650800450900a000201cd0242440124dc305630300020209414c802402158024adb80a4000200802180050b39387144e2a4242050150201245920208a034524c900e0688c306ee74710ed13f800c300042101a481658c6e23655020004557201805c0aec9a6a07c140869f7b18c71cc02120191306680234044ca00af81852a1c04a0962a732d2c41af07091009912102b0140030b125410166853d90830082800341045790030000c104248180204c00100126a005f43183d45b1020b04c402480080b7821321c2660000002101e0245000000830148c30085080007140ff901366600000202ae61104740130a440122608010028006c09ad2243c00000128ab1840c8089a901828d10800034c9005a800112a540302411203202032c08881228b8a8027880202484a43800000282017010020486c801d04840fc407380c080441045a2815207c504c2922520000009c010004010128c05822609500060810000e900100cd00024024e508020c8488608804200354281b14c480509800088080006683810c2b10950c0042a38d012a4e0ba46c62cf1aa10809024280884a548022804a2a56330110308064031500408159a334000c3380009010e3e30e0020110121404a2c92c500225e71a474405098009421080e14184b460932c00b83482c14620d4a1624d5628c885230344514cd037408019024905ab0690128d050296fa5221930312f5607e1c802441d142083a1038d802d017c007a0a805c0508101d0585814734ca8458571001e080a104a360af43300c06c5627300004194245f00052001402a608200140772a0e8c0ac8a0080540094cc900051084100002a0c202d209032c492012c28600022522218344412028258493fe80b01a2c6e5418010e16200712d00250602118a12acd44bac5c68880808c1eeb15b4011472820816c44a0c51370f02028142030c0a4801a4a8014002000a4012080c04048c0464298202014805a48118011102320202a0f0a0001d0845200601aa50100b840e1a40e53008d1ca0884efd86881297b40a028bc30532d401001808408d121895200143827d030cb33d644328f4250c91d46d033436e83e010b608c3846800c4924f580e4087b0b846670004200092c81f9140040305a417600acac8f7a781091e156a949f04840c44220c8082cca0988506440200bc6069010800422076201],
[0x95f5f7b57adff3adb62a75d17f3b5c9ff7c8e1ace0248c44d8422d8c1208194f20000424f88c0895458c34eb852896090024c38d3dd66c4fae12717db57f2d170864603a8af89311a002c5204060d789a5f438007468a4e0c0039240dc4c45233e751072425c5034845c70f2c6d499a69525ebe25485960314e3d90ac7ec0829918d7711d0219eea100fc7aa4502f8180949877eeae8ecbfd8159361959b759409fbe8f90a27b88bcac434fc9a24189da977d8defbd0c45def535a454005f9f3ca8a2500902f1885c5d1a53e8100c0620786a313b2f8d9ae881556e3bc421ec4da08b57099c017585a108830ef2664c7fc10fcfedffb41f8267afd788a2cdeb7d0f7ab82c540810d557223492684057401ac27bee9fe6de15073dc33c02af1415863e5c30028af84918c1286408800cde214de81c444748f5ca6affe3263547fe5f56d28ad4098a0096af81c2e94f015a5030ba5d393d1e28e609bb00b6097874e8007222111f817fc0a631b95feca343ac01ebc6bb208afaccef6c3e6acef78826324dbc588405fc15150002d20a86c321ac616e7111706b990e32421cb05863dc2d241430baefca5490753a868ff8dbb6dfc806834c061dcf6737f981e03490e367edd754055001345fc8f312c2fa70c061b8deefbce405156186b5f402867a7c006f2be6109f7e3132361f40ee19760d00230afb7d32b52c6004790806a03b3a0cf87cacfe87b32ee25ed7fc835421dbce38068bfd9142055e10b8db9dd4afc5681ffdb8d346cd34acee0b15fa41512c6da0f545254d1f424baf498e32d7832a4abbe94712f14f9cd9bfa4a210b026afe3fcfd20d6be834047e692e940a0c0022bba3eebca837026e19c107269503e1c8ac351f78c45c00034034a3865c31c4147573a099f71dc047f083d2d68d8d4b6e62e2c889f4fd61f2aa639e8e1641431808001a55e2d6ce9071782c01670b1283c0a03bca392033f321c825f1de87c4436be16863523b6689037604e8701052541d040141800cd0502b888dc3c42a470920b333c4b4d96d4075cbcbed1e5e35094115eb0cb2f317d17c822dfc586bfe598cf927d914c81808d492b45bb5d8d7e162a49a8f3eb0a5d6c2d171f64d913bb25eac4c55fd1ce399f8fb44de7f24c0829ec321105c862d66914eecaba28086141e0104438260ac71f7df938607c90b614de963de5fdf7f5b7c91b79b20343bb8bc67971593d4a002d00baaf37c6a41e875b6ac302f3bfd7e9a6560eabe1626054e10c3ef62f23c742002396165617ac0fca40848d483dc028a33a92808e2a50d152a310edce9e809388542080a5261488248698a0100d1f61d7055a45e519600027401d384f2608993080d5cded387879a3f21cb40b06a3d51457c4d62099a8229409c8647a32ab4b35aa49b1d7cb5ae93a5ca721c056d4e243adc78d978,0x9519894819079900936100bfd85411cc337aec50afebcae198e2c48b19e1793b820f22cb204c2b503504088393288408f8c181ea1256746c185140e00012d4fe632e173d2d7d677d770047ab9449bfdc6ab34715bfef1733547ce09cc653ebaf95912fbd31279ee3687d13261e195b8bebcd11c1c9373c2c2f91f4493bf00f9f4c06fe69230f4abd5f18c486421640772b0b845ea8ca0cf3cb11a065c4a3fb926d9f40210293115827ee369f991afd7ceffd0e442f8c5651f406bd1341c3fabf9fe3dc056840325eb7ff77de6f05d0e2eefa791549ff91fed97c36b844426deefc0893129b9407226b118108ee436d29216893102abeeb16027400ddc4defb54e4c51000c1208196b109e6d07c16446f420e4bbf1ffc7e1f195c5e61bab4e18d7a1c9debf79979bd8a50d8eecb8e6de006c1a00e8c34e817dc995faf412b03fa6396defdd411bbaddeb84fad2eabd0570fdf17ed4792d604d109e4042b20efb6ff99ad36cf80288116c86fe717ffae3d6fb7d030942bf040498304643ba5eff7366c98f24d85f63ff9d353017f4be9cef758faf91f6f63f8137e3f7e4deb5adfadc8eb6effff76d039afe77766f2a6a06417f226abaef50c45b808609e9fff3ef67724df4a6bfb89547a9df57d1e0eafd48e138463ff049da7f99fead0463abbd5f3dff3ce68133f94f3dfa800e7cc49920f8223f8477f8e93e06062929f6a3f85009f8710212e5f30e8df8b4bfaaafd152b6e47d223a0fc8175bc72379cfd56eccdfdd399ea3d6cc0eae23c826ff51e52268320dc4b408ad8e458e65a6c2d15f7ebefdb9acbbf6543cc74d40e294efddc4702f7f76cc05c1631a5b94605244e0faeff86f5dfe375b3ce3cfe94711b4b3cb68b68d77dcea48a9963bf9bcdf101abff17739a5182b5b17baf8fb23300e6e83a1c78eca97ff87f5bac275b926529a748202afd0faf1e296744884c2ebdf1f2d82f1d04407e5a734b466101004aab1a96ef72b2ee2da08c214befa1bbb739c04cfb6d7f5a3c4c28eaeecb8deee6fe2bc521527023f6a0878235e8d9e0ac5c568f4333f77fafdec4452d4ebdf73bf2f7d1ab56803f641d0a65f7de96797696055b7fd4bfd9feb3b70dd8a06c8824039cedbfee0495ce8ff04eb7314e4a010ac875a41281733b5efd7a700aa717b1ee5105d9403814f91c618da920802fea04da616d556aa3a3a5f79275ed1f35c6f784eab7ef5ffce71d2958ec0160fc1040e953faf7aeefb515be5beee84982aece24b8bf44d0fc006285706582381260000af57be51cf741a7bce76f43e821f98f4bff88ec5542a0d147d2cfdee249d8b326256f416f879560fec4af6107f04160360826664a0b8cf91fa02edeea2cf1f1b225fa976fd5a61e092c5213618d6c032fe393071a19b20f3b34c400281701b4c05e9b9a1b30adff45e6ab08c4775fb0,0xd8589e98734081310c3204a4184e6a080120fbf42a7158a004b32075bfea9f71dade1b0ff53f528fefafaaddded75ffecfc5d50dd79a3a1b6a3b1197c7d79cfdf1b7079d673f7eed6a19b53a3fcc971d64f34872b10c6d7a9be5b7e3be8a6d0f96edfd6f731d9671e044df9f6a5a330e402001d8ad02ad3c3726bb4fc03d7fef533ff77ccfe750bdb322a5a38c50caa0ac87c837725725c03582cd81b206e04cde4a0f86dfca9e7791bd9c26d5fe560550ad842e50001a418f8428080c989840540065e4c8cf1815386411f7c6c040d217d7de904a428518b84805580611e4d91f2480c662b8200c6eefd8208da1626fc324cfbde443c00d00782d3fb3120b8ec419fab305f44a0b8440c3181686a2bfa43b06d56818a9927882b6c1400eebc222809b204cf106260222550927fb31271ad41fb700e4b568258e151044043879c0d301360098457980d20d271c0187f70244072a8242519310f443e809fc9e1b0529bebe12c042ac0150d1be61055830a3f2cbbf3cbc3008d96384462b0cc0775088a0c87574324244c900271776d4e0aaec33d0d0180053c8710bbd02016201041118a9a4242837dd0b9655500405c4011007714ca74a2e70c26bd5388a0f6fd90dff6748286db0b9f6042c1005040ca78dd12884ceb002c9607b3fb36be00dcf5e9eb787b3228043f1e10a135c721fdc0ff6c50c838f0ff11cb41229e13f88c5f3efd1010109320195394d032fff4546b7860a0187fa37e2d3a8478ba8251a1010460e852b9d23e078d0240845a6230e554406a943333195a0758afc0db9217147d0963a14f1aa53a8a2b5504851157f87d0901ba59c2fce20092934a11efd7f109d6f10bc0086c80060074c9c71695004bcf088080416e1654e700110d307601339960fd10564c0352028b2566340001f04d5764219e0f0551bc2f75f37ca4c5d28b9f7889c5f5f74063c0f7c0401613514ccab902a07f6a095edafd359af16ddcdc041457989976fec9823549cf715cc2b9732c92e78caae65770302af0701841b1581a0c1f171d7f17340a68a054887c08080e2400a430c48110644b68ea92810084000289079501216154891a808c21039c74711a411329a50c0987ec48994400a12b3725ee914e09a4a5e5bf3254344303fcf6f84a257ca417f93c7c9224c77cc36b63ffca8a3ef789a1151605a10181bdcb5cd9041be2b277035e607ddfcc9618aa0d12182c2bf790908291a04678946189d683baca755c973838ad16b2ecb37c202f89021cfe7f004d19a4413f21f5fd2d8562da9793f3d7d1f1167b10ca48a64046021f56c6a22748026acc0efc9cb456eac13a401c41c32b208223a5840971dcc80dc4f521b45f24433eec2361db16a123fb909a0a39431c008841617ee4c449ba4300eb1b3414c1c4019ded206fc4cddaec323deed3330d80ce,0x7a6a76127cc866ae251c5f25a64ba35344a110021008f1065b99c128a401d2884450d45407b756658b7044444a4523e2040b9e27c0a01a12414c0e02038002202050808421840800095d30980406300019200b6a107b50041a01298261a3180840032008088a049011e18e06085a0c0809006e36352840d0c0000042028408000250008807c08800204959e444a220c414a21b50901c02005064d30e2c0a014ba0181e07100204240411c20100000a02129123951069170a020cad2bf7227659d2a7b9302450017828402aa012ebf4200a018206b2595607707be82a3237c13128ba5a46dc9f8032b88114b88315e188030c1305213853613c08792c04c2c543193e2441672bc800493f90aec3120040012c1250a0022166c0238082ebb0194304463448f34045440816c12c282044421c503e442bfa970916421400939c006003828bc411ec630863e6942f1e5c428082d036922d71124644f21b8103a41418010b70d90cd7d8851ccf80e4086a339475c001040c4038ff1278cb9b9d5f32b8c88146273838bd981826239f82801231c14104c0a05ea4f806780f412c5b69210e22680424909c504020000a0a0219719f6a0e18144088821873498000405089010300088b090150b44000218c32330812d0c06c400110ab9329d80424b001bb0302140082800cc072ccc0804ed020a400140180a638c6502c3e3f84010100067220e000c8efd4a40206247884c04001435017980dc40608899244e2864673051abec28e3714421721ac334061b0005d201a0c11a12105cca480e0027035b06fe09b80e64d1090e11cd1755583d45000a0018020d454a22c020127402139d400400fe46008e01ad21071c03fe20418d02838240026003a28f1c8a4002240f00d989a40a04204482039b0051564c0584aa1fc8222180200613038230050010482133a3dd0408274190208bd911e080e92c8489c63247279560090cc80810c492500020103ca312867421c100004088216880238548042000b205419201309000888e4004002354b6258ff8820a250800321230082147109ad192e2208438ba01300287a8702ef6c041168764c090c72442007580f63200289b280020c923658282746a00508880082116c01c679421a8080ab02102004002012c8034108044e92249a3000240000803703c0080e08c89bf81a12741220022208a48b0c083cb10682000101e5556ae985d216384a036c6a4b9107411746086c01a503a12a500040984c014c871b4000bc21018066b60c5a38009a1a821048c920400c8410820c6984ef46b6481238b220a1394c0001000103e10021d141102d0190811880d41e3a809a28621a0400c42018826bb0d10c0059889b64391e840487c3a14618403a90500004132b9605a8d7004003c35c39ca22111800368601004000110581926007],
[0x88d48a0478083074942a0e2a476e750c82ead8a400e250600b9e901880984a464d5d270df3756a0da78682c4e4539e32c2d7c42cd200221cf4f3cfb36ed3a61a890c08720042a1c095d9018c0b1240018806072c086b180c6003b8c10bd266c62e020ce9630468462b120d3808096394ff81414a1a282fb2a6228c5c4980080ba7501b8dea01054a6801a0c82f410c9352630809226e31c2040400878048e4f20603fde5834cc96e811c261001206220003f60ac2388b9409b966429d1603051029d81cb4cf02c350064280fe790c04e90814a4000008031002817dd86361a302b27e2e46cb9069a08118800071010edd985febf4453a881008a4854ee001e42b41cf877a7f48890d0df064a9960d1e428214434400321ea0040110629a080322107c08c241d06084929b842820280fd0366049e03b8b801f7d00f04f8f921503ea9a9068002200400520221048218012b414d2aca003a43df2110900c418440f9bf0cd60042c82e0c700bc80003581100024ccf7f1d0404414392c19110087643662053c31b7603816ae0242000011f50200494848a0018c8694410c14682040192b61a08000080420a00a060c007c4c100219d4ee9c8e010e2a8f0080908009015a00b50886d8871d68229c121008d6f6c8058804ca8c462eba85af3013dc6831f109000908001124c4995894316260c48198d1c82cf1acb10b00d81e693e40083000110010800000505080d2d7b5c043162068085f48ab0011b9ba07229d01ad4e2278300a163a951596da80184920201fb6a1354f19c4802211e204900180da00414922f030e000d62f1584e14e8abb3db95454299d0204dc9049793210465e44451342234080d2f23ac3163bd04644035e0935361be08b81c8064c3536198a420289041d0939708d0e21059040264084a10b2448041ca1a1c6d11c8349b500b3e065701cd904c85480250f5a887c2b7ec30a7a5ed18009670e81f79548f420828302925214852410902503a20e9218031818102003000c002102242314bca4004140d24e1790bd8810200d9300880610c614b3599606f4503c4388a61809a4252031203ab40365224c09a4928c008e5b5761614389b20a120300482152856de82804f83a1002056b0caa84acccbea18a9100856c69328c021100044d8ab2004681a003a2ecbb0e0ec73d00a932f1849a5c195d5c7800e5833c88a21e819c1002086048188900402fb2202003200111034315da00061081058092301108c35b81744f0001dbc4c01180068508300077034817a093a402cd01f010204109a2205a40c416201a8c43aa401000028160a9810988a8806d02a22009c25a0123200c24101bf40007523110b4d5202b225d8a01c85e14e16ae592aa100410d9fec49ca8478119b004d50033100cdc0e8805a10822e1033512b0881e06198aa6c9,0xc8c08ad860489131103a0d803b1ee20885eaedf5f6e07fb2b1dbeaee7ffbfffef7be3bfdfb3d4b4cffef23fdde5fdff177fdd90df79f7e5feafbf7b3fef7bc71d51c0c3fa02b2fe8a78f298e96a323fec11a7aedc2bf8e092831e5d98ed760bea7870cf52b2f02c0b2e86f8d7aaa12048260ddde28cc3d387f6bc62e567d088935109b3d7f074693b329eddfc8d8fd8cdf0c05f5bf4ea8c8cecbcf91d424f57ba63f2df7ffdbcd6483fedfef58c127a08e2f0bade54c02e995feb4848446354a35226f4df0fc5996077d626fc6dd8891b60385eb6349ad15e90b6d38499a3c339f7cc677d2bfff4bde7d9818c9f75bedcb55ceff5ddd91eb473caaa3fff74bde90c9feb226bdc3bac47f6f7a495f3bf7ed3f5d34f3c57285650463ea6e2af9effa8c0090cc7a755fbef5adbfe72b30ffa0d60ff541e1fc0aaeab7f554de41fdda74d6feff73d46d983e6f6fbec7eee8680ce65febf5ff1dd89620f7f3ff058ffffe9ae9fd2c203ae21ced3fd97fdfdda01eddcaf3f5e78b86dcff46d57c5638530bea1cb3f34566d79e6e720d776cdd3aa63baf78109c8e7ff93b1f0f632df89ea4fff8815bfb836fc9c1f831d1845f2480647857ef3fb6a435e7df5cf7defac527fffdf4fc5effdbbf7dd39acfd250e7d7ce73eab3fb19e19607ff2bb9b6dbd2f7dd01f21bb7187d1f7a45bd6703aa6fff7fdb714c6ef3aef0db8bb67efcf98a57affd3c913fcc10f1db95d73fd7f460637057f63fff08210089d91f272a22651b04b065f6bbbbd30ea729d5b2bdd4edf4b641e1f851f7723b9e15eca2ff82a81e9415d764ae7eb2a7abef6d9e65033fbcbdeaa3181dc2d9c4d8910d0f2146f9a2b64dbe97644b720add4319d9c29ae17bcbd5097825d06f3bce8b291d6ff11aeeaa8e86fe9c39dae855e13a9fb47e3696b55c64096666f884c15d21fa0ef334d57dfaa25514e18bf404e2a4d960aac88b5cf1ebfda7000c0c5538f2fffff0d18bc38cb11f6b3fb4dfb536091d681fbf983bbf30edcdb38b83d1ff6db33a19afb7f39fcfdd28d95dfdf8cdb4bf16e83a188a9f694ea25aa277c9c36c931b793ce157a644efc5a023a5281d6b2da9a95bf79f33dafdfc4e192ad920eddc341284f89eff575dbddb27bbed0e62e666bf0140dd2dde44e9e0af1566bd7bea9d5ff7c8c67f473ff3ff9adb9efd5dde37dbaf407e1a9f79fff9aded8353e716f74ef9fbbbc9a727fc063b7cfa76b6a0eddfe4a63e85e999d64782c8fc9d67fedea1daf53b97b4ecbff2a75eeafd9adf9f74f97d33fb7e3895480097e4f796755b4827217a0b8479418a935656f2ade42d14eb5b93d7cf9806ffc32cc3adcff5e0c779d3739f35d7372ec4914ffd372bd2df5e2e8bdcb63122af9ef2e6bdcaea58985be269e7f3ffb858ec4f7f357fc716049fefb1e7f8301104764fcfde595afa79,0x8a12605665ca93ce80705a80bc723b147708f040ad590225048c415100000080a302084b00042262800101102a1602005788000a0209900a88504060000004386228382600c82091550034b76002548401c412085341421b40b0a58104808120160d4621214e0cc785413208000c60c8313180000530a8d490480538188827264004540a111e02c200c40044400b704003095330000084610002c002002001026580090080000301a32040200232e585a08c026c001ab451260cda4400141000dc299980b44391582060b800936013b0008a80090058052c6011290839c860a22348269ca6600048011002f43320910003089300000300e61b88350400028b441902043b2989765f469821e02084271409418e02a042008125081118509e514000056224c800c355fdf85088008810ed9818804593f282aa193414a2a2033e103c61224718962208411087911003292a49b8c108048808e35e6dd5402cc0d8040ee920001c5ae3f823e21280028100689021c034007c24402810088108010150216227c54808b24000d0000b40140380f15138d2d2c8bb82ca78c8002004025ea84606d160b4117c0020668417b962c008049b16576401c0400a9c02a4014d0c320800000b3408424c608b1034b01dbe2d272001144c0411d22898000440cd44210804c40104c8078908a1675050340e922b00130903010940808014b50078000080000260000696ed08886800001000230000275b0000a000004169ac0352a81380830d0a10441120706a88e869014960084a0e120fcc0044c520b012130203053020e2081c604840206410810b1a12880302842810a22029035a4c28100a002002c02b02003608102611380f260c29427310902132448810a106004e2600092060c4a2a2243529294ca214446181834b504192a09243800225805af408780148060024408a80084050171c2d678e2d810411dd914740b454b7a0f0760880260cd4262f124aac842cd2cc11ddc0a2200427e10003271c60533120040040d8aa440acc2ca9f29d0010000a020605d21386520a0414f1513b21c89348018b600400042e6feb075147f08a8844060206855e388622210180650624075a132208d11160286a5ef04a92480e304008008800e5a2aad2a0008b16e0f904a0545408324944082e40b4940301520100d2598856141328acc034a004d2c21ecc88cc80120600050048cc70a9d11104503d2010641428035a4050691004110112040560210009104883021c565dcb0961013ed00306c0d412015032f105a069082920a484c810b210618ca44c9405a01080100023be2000214aa0050038638e12b282000901c800028a008012a0061c402082080421d075408824d8456100002826916201a08040f94e4008d801b2e480006c28fa28106c0a104204a8c83001200d920080,0x560bf18207c60e87e8955184108808304c20d2202b361424c418cda11e0b92b1489fe942552dd9b2ff7c7c7f1fba7fe8001bfa5f0f04fe621a10104c912904600920839def1d56c8085484487508b58f61a1c95ace80028230c482c8a426a93991199941469910008c8412460014744d404e3f7dc4400041698b216017460d0049af6e40e0045214217a5a20146803b004c846eecc11980bb122fab2b1c2a300187c02182917254141fa49e9a6510b94d6104040f2664a893832096c089ea9c43422746400034001397471f6c1dc77d0e55fb511680f080196dd6b265011c0dc832c9a0199e97136aee677e9d9b666920620011209ccd7841f413daa54c7413b6a25014915423406a964b094768480bc3825991bd3fce4992f3ee638425f8ed7a4b839f31e9200a02002766cb3f6d7227e33f0804415c3e02c0c20c2800ade8c310d4b8c40095738b64d88e6fd0d05636470c775338f64282002a0e873f85f2f0149ccdc195df44093c7d65756c9f976f5c3b319801c824a900048d61a4c628d2181d3003df4026f14673003d43286f080cc73d8d970475050077bff1539fa155c2f92e9d2f22a4b1599951e8469d00b76b69a1009a3466def010703b96a2838dbea5ff40cb5299101816e9c82e2100c218f39e77fb2048195127ea70367a00d63de1cfcb0c53d872d74202000ac2150000830476fceed2eb772b16089f0239f5a0ef85d37ff87bffee73b173daeab6d8fff9c080a386035e29e6845318d847f4298452a2a8b0e8c52088663106f63610f584584ec021a8b93a594e01e56dfcf20bf9b7f7d901260f9e00d04c04c00041044042dbab5261123f02e1b76e3dff59fc1bf6dc5fc8412e280e45b459f2261008ff4300ce9a37ce0430af41abf1065d87132931d8e056d427558158724f152103060644593cf87d8812a503f794206c00b68d3a05c1113f072317c088205603f4802014302e03989a4cc60c004a96313ad9106c949000d32511ae527911f9c26d1edc51400206748826abfcab277023452d12500020a6671d37d893a265ea55c8a45b690ea64500050cb23e74de65f4e389181ef82e4ad71e013820af6052814339059eea7f9850d9f4717eefef04c68ad684a907856dcc4083b0c65310f81a14040201fc34610562f848a703e64c1c34414180c0248c46a9c802a22652208a45c4613a8303a32d12c98137580e64e2eefedf97008d54e84bea280b830c0af0d1789dbb8e98adebeefc4f589bafd025b66a2e1cff40259810369e192008c54c3d8744d4252514c3261a4bc088497a12e10d0c06c01aa408da17cb307b0a5a10046f48151d7861d0551d3335685e4a3020a214e02fcc2c245ea3be0a78d4d94a749eb5261b3f1a98ab47535100abe46b7f170c181ff5a3286400caa823d045204fd5c50838ca420456ba3862455a30],
[0x9b7bb71ebc2bf9faefb9df8ddbd93baf3f8cf301b2919818f7ceda7275f7668019282fc022cc8befa00387d0389eca14871b221f008f99ca08f0c06048100430b4e72f5e753b67e321a05dfc7b8438f27a2b8f955cd33c2c39cdc523a78511d8870be9388087a13c186e1b0b3f3b68d20d236a2b1b4dd5d4c05d52f82293f8592432a24d3751ebe9d9796533fc0bc73fc9957c91250995b377bbfd968bcd51801a1c0020e5ca427812ca59226cc50804fff40eb436cabe63752dfacd889d8ae3b9f19beb67c3e15ca7c8897913751f7b1cd34feeedb3637af7957e8c459acd2ce5451bff252079e5767fe7e7558d1ab923af83142b220609e7855b76b5c32b4e5eeb547de9297764b389caea37fff2e5bcdd9a2c90c1b9626ea3bb5d2e4107bc91cf47dece9e4fc6fdbdfedbdec79bbd918bbf741fa7e2fdfc085fae6d3aad82be61a9c61bee6edbc4c314e1d1341f7f45b3e7a000cf2e1dd8048ac6dc9b2224bfe12d369e79b3fd1df09e266c8000628adc00430c762fe7035bce81bfc9b9d0b3590fd64e4eb459061bde733c5b8422fbfdc5e227c9fb824a7948bade889e066b372efa7ab59d0312361ea15b257bc397ed9f707c6562d43ac1cd30e368710b8ad981220a9e21670c828a447fd3edff2daf35fa10003509ba68bd1050cfc4f8180c16364d76f6ef9a00e15715c5da010d247c6c0eb3950c11ae90fcfde0ffc43f7f407aeddec5a5cf1726230f253809b41809f0c584001f5d7d227f4c9fff61964cf301947ccdf46c734245546d46eabf0b20c89e86a0640b1f8dfd4d4b42fb9a3a5bca228deb6f1d7b7514b3337ea0c941c2650db65603edefff7e9a01f1fbe181cd984609fe7e7f4415ba39f94d651ab174a0d6e6c5165f2d1c7ff2fd22c3899b9dffc767c2e33ff775e6a8a9aad2ff3dcf4597d6581a91d75e387e6508b34b9f681d78a2672f7d47638fc0d909cdd7bc9c40e105d5d9af74dc117a02227503483a7e6ff7b84372caa6685ab4bfe1e7e3218244a743bc07c11f16f050dd4b189edf2cbdfa98401ac20f245f52e9b569d36d6e9e710d5b6606ae3991672496c216fa565c37c12eecfbffebf4f01ef75e22bab2250100775eadf5e7ff43fb7fde26e939ffb24aa7bd2c91b30e299351e934c13c5f7a9407384b7df2db452bc5087919ff5fa80c9367d2610a607cbaf294a4c1b7e4a2002652507f0e586da07ac04743be5056675bdb7f15dd7d7fb3d5bc66cc684471f9fc3f3762faa405c1a77da825cff003dd4efa4a8fffa03ef285b7ca5a94e1576096bd991a086ff406ba152e36b3f3ebbf75583404667fdef70dbb777dbe7cde6bb307b9c0c6bad7bebfcf7ff1fbee287bd8ad4ee041aa56040c9271156389fe9a55130d19ecbb7fad65397f57ea6af00ffb13dbc8a7db70c3f3ca506e52168dcb475311c1c1afb50306,0x90102010393a9188c8e1509d997091043758e132b280b152330144a125e0e2103480f2d40553d7582a76c20650c123f680423c8ae020478e19f040e4c902c490a1b220205d496c6103862e600b9f0ada433acdc708552d043f0cc932673451d7d793892084c5a32c795659012f135c9516cd91d5494a412c7dd4828d0364485824aedccd18c04b9dd41ce80101f2e3a6f99dbbac1ccf1f21efe06caf075640181b9f4c0002835074321fa41e91df1c5cf61400480a38ddeba4a2d39d1cd8000039f1fb7efba33e0202110601831c102dd0fe44f11621a3a90503800e0011d02900b7d611420becd580fef12301980270014fa20100a3141152741306211c3f45570c40441996800d2d0c4c52a8edd9f7841c05c09b7dd40992d476424c4348acc995c051c0e0a00a84133cc587bf01f20ba38100082d959b2af141a368128788e47964288e297677d0854802c140a70011902bd77ae0e4003202800ed85f8866fea778f98014a48134d5ee02798699a2009e3231002000004b0000ad08513148f05abcc242deb31ad354a07150430003ff540170421827090d00609fd33895a662f3826a79ec24009ab93e10e664e6922084faa1c035225f420998d28b7623b2cba4a1230ac2513504009cc8f65d9fae0e5ec27323fe344458a8a54820ff09231a0628c84000171fe5049919102a127200000114098f015b6dd95b8eda60ed01440821024710395e30e80630a00d5802c8c49850c423a64356388bfe6b00010258218f9f25a3848bad5f792306ebf2aa8d03a7f838c2a3260b3e11b82b01d48108207456f7ca2a03004644813a158a4f9d05c29603a396112038f34fddeee9f31051725b0a956311bc1e3e795d7944157a45c01206b955032f15194b210f02c6d4150c2efd42046ba7c4786c191bcbb1d93b544d93cdc480c01111c144ee90a34248929be027a120755f010ae0873843243022a21030c411983210468c04813329783232876611641115111e22d0a3c6008405b3618a431b0c56fcea6fc7c1671709b3226423b084e21f00f832f7b6f84487b4597d3187338123203e3e12b5021567746114c082540518d57025a516a6854c025125bb0d294e5d38779a87bb3fd0207ab9addeca7b74241440aa1100d05276c93e7cec04272fa8e8082706c545042cd9c08040410061a40102b822b82012c584ae5030010473029c85880878db446676d8c2789e0daa08c7a06a201a2a288808519950b9d04691ea29d296279019a7626a1cc6807b5860571cbd204ac582cb4c8340c5502066881d80792d1290110e51a12361a74a8f38d40738e62fdf20b46f4a8cd46952d05c7ca41e08c04c583ed3e47e2ffffe365060211208b0c9482400001904830098a24c80a12b81e7677d9240382060842af4a0496b02d1f5825389c20fbfe25404c29029e6c51eb6,0x7663560b58956e647c1c0f17272f001b40c1112400b8c854f42205d60a004943200c0c0000c9015734851d43a1320408a80023e510d66c14200001000002010680c60f028f01d600a00000045cc08b4b9633900360412848024f41400a6648c349111900c88132088252452759515b5280246be25809d504048dc090236828112d2280c220810c40c94bc92506821be6c454b08ed8cc8b12ffc7132785cfb0b2b21fc100c203720804c434bc92a41899461109d91fd77d00d0628161a2a4146b20940419939024249e192c668092371230156eb2e94bc4d7ad6848241306321a068db4c1c0d56e8f9000164d5a468d90022100040ba1b0102dfe6821400c9012867570144442a2c997e00109d30191d0043c67ec19bc75705873c4f009c2a001c9eeae453510bca0008708250404442da6d21e800b992131e5aae800de60e80ac19c4e2887c499a02ecb5800a0b4a440a04000856a0bc0202d623bb0544033b3400e031203c31b453d2371411116c80055c01904081208bfb1ebc25ac63a6c070cb3212b858449dfe321a1ed91acba6f0041060460a6407ca106a00443981481509990071f2eaefc734f0172684e9d13fbfa65002801c2389d4241d23a3e22410c6c24d74b43f12420421684434da2010048220d36b200226411606a840f6067adca023435e449d003f30612e60728a20010823887b490075746243b49618503b6a85f858deee96cdfe625cedced084883306b8809f7801488f6955381610593635630d215c4790ea80d896114b2e8838fdea8876a4016409e20f00230989d6c4885421a90c800811e551981fa6014a2204600035a2ca4491026ad13041414140fa03201a1b418b711c908c46204b132fdc0bc39f60a096a30402850d1209acac4156854259b66bcc2005072159a440c927e2aa14f3f2401c47a2f41888f110c8b3a0c2407a76b36a403fe657a00275c157480812482994f82409a01810c81a902014051c921902b4229039e5502452700a30042cc92e119f0c80da81d8a014517413e9206e521e80f4272e968e57e4df1e9d175e30cb6805ca922b2bc1a5ce6367904a83d009002c8035596b1935162a144409c9c8c3e82a8910609069045022bd35790004d855a19d0028331085b60009c5f2c5c2304890700004e28aa8383081331801cc00c104400501a38a264a902fe854a0034018325c82021a7c1100a21a8b860021192e46683d189c1cf62009b02b7acbe250229916c9a26eacb0f4e0101ca0843f5e33c20952400f840270af4022820880f7c53790b848bd086062084ce44ff98a3592fe881298c5ab5ff5411546e6b90059012c7af50e62d24df4d5e045fe4d42b3fe3092ee10250dcddf101d4043211cb5c800a255dc7dd668564361d161910a007202a042082a03f290e501ec7950a3180011d562018c8671930,0xe19481a50362950182e6a0e25814dcc4bb3fec9ee005050200c5a8051a0884741585c030df16dc885a7afabc46c939f72b655c48cd2013b91eb370f97c7dfdb10930403c50fc090d0285afe0833b5081004c6bc0902c81c0b502befd5418271434e480f64e7e45a4e70532d8a6cc82a953d9901480e2022bbb622b2dc48040e891117f37dd20139e14842208c0394800390b0430a623742d00148e881a004f0c09e025f808348887fa118241015b0464a187d323e00502e52fd57eb03f7b1f80c80c42c2085c13fb69c6e0996d8b284dedaa814904f82d2c5016a171aaed0e15e03a4930a28a900060fee81202f9820ffcd2cdfbf446aee84a0286d3ef728aa44190aba09c14118448740cd0286e082cc3a278006243809702843889051c59612230199a0a49532e9d08f78809a93092492ce18c604400021b5735fb914252053b8290d67001045e3104a4934148193fc507953284a02bc34300a07a881f88450e90d6e97c066c12c01402bee48071e38a0a25f967a5f4585c243032218281d7ede090c8ca530aa008761e8cc2b412003e1ec19a8f611b826efe18e1b0244a2629442e50c05011500c90be83042122ac4414900180ae9402438c362d810041f84390db20349c86982345e802b8a20cb6f717d996894ceeaf8ec65a81fb701a004535edcb308980279c247dcca2e0d3c560f00104d84b2df8a8b14f4196166a3e01003002301014132008101c00d2f7b1774b160860587f43f68a7a8478e880d8899a4921ea0a84c116f256822a590a20101155611493b933819f03f99b52409292ae3d2169333bf2a30aaa2a0447eb4d7fba7f1c54c2599c051100acf1480ba96e5081f6512a25c08cb53100052a7a458734400e28a1445544f715a026c63c391882348a9a00014714702d18cc640bbb6c01b16e88e0509d198130a012700b4da46434839d5088d99098886a9b8f5401a00362021bb80824398665de2df3145afd193aa004526b1cb09410402ae070c8d65c23b9b10982028f07e244e244fe3a600600cdab06d71f801d4513010a00b28c34240a08c2489aba1c540401650308c98e83d6423743f837548a28044485997eaa7b6d003503fcf426289a0179820574358828f7127aa4e6995d389585649cd54990c3019c50ee38261814c4a924089266ae03200363ec8a543fd5c3d81549c11b004179ca5c7c521bd5b81026e6b1df144516102d693005d02a62a430514407684010418823962c92040010707009660a84368c0032c3c0e7529e4553cdae02fcd7d754f88ba1846493702823519b332028404f0cc2502702ca400008008a6a88800068bae9211050ac1140c000222060ac1221d4c015527110f4ed82232acc030089861021bef19a021020090a8bc000a8548619901c1170d3100480e631b5a10060d1487a14e8880f223618c4c8],
[0xf594c9e45aa69f45daa620c37d365c94f309e1c8edffc6251c6621181808190fb2860a2bd840290a758929b9a53a1409fba4e1683f599019ae1271fdf47dac5f4aaa50398679f591d486ac6726738dc486ab6f1923ecc79bf5bcd7211e5a8db43de9df733f571967614411f4f6d3aba5b2d9900008d22a2bb8624e0dfe182f5edc8bf757c85e1f9c5f8e62cc035ed0632bcd5462662b756d631642405736e4266dfca8f90826e9925f2010c00265e985e51edd6bc11325d52c9453b762a96d9c0e8644869038ffba6ba0921f8192e3f4e792710100a03978896c2141d3cc0cdcfb4035905874020b4918a24eb8427747fc52ecfade7b6507538ca059ca224ab4e790eb9e959637df97a26941606c2f76886d8c7f54c18219058c38e1d1a2e02000112bf63d28923bf96a74ac019d4c906df6c105d01d09338822d1fa3a03ac77b08802411012811a2a30238d6f837016bf4bc9e899901921776dd54c2f60d5f40ece0d263d88277bf72b135ba6eb067effa1eebdf3ae2418fd26303e62a6ef67acf631e34104489c10f01184918439ce361afa9757a71bffdaeecfa0d05f165ff54c57f75e1217acb5505fe7d1bf229c481691878334c165c7b6323f9789ed043e9a5ede75378d027b3feb3b71801eb6250f3181cd49ce77ed576023df46ec24a00a20ee83e5c80789fb276c4249e59bf2fb0237a98353295789a410bc097a0285809e8723210613ed08cdc070203d06b8acea0f7a4859e376be3706ca488174a0138f63c96935413642cc1e0bd9533750e70b2f5c1a6e997d4563fb89e62b1677e1e90a20a72fd8e1e8a06a424b8f5e6afa7f9ca8abe9d91b30202ad0d2ecbd367c0193c1e825988c873304d635a02f547e1bdf0eb54eafa16777284c8ec532a171d6b2b9b9345b444cfa0907254f8f486905f0e8f0fbfd233db1feab0cfd49c22882053f58a9c436d39e0c7361d275a177439d9f0f2603d64f036e7ff1fc8be8b6fffd94eafcf42dc2ce19feeb31f05475fd44cb753e6877612e01806cd5e204424c1de3079535a7003510a54d3a1056fdfe4008cc749e1adae5f4106c0c6beb1a86fefd1e77cbe492dd2426baf49b7eb1e6689e43f176e56f37590111a785f9e94c6ef6537ff4e2437839d7d72d645f9cae0381b9ff1feab79ca0d4512032cb667f2ec0b79673c87d87c7f179406d0d2da909e3dffeddde9374f0b7d598b5389ccf1f1d9173905590000335a054244773739f32076593ec5a12361c49797c371398300b381cd7015a3c63611bd48b4ec14c9600d5fe169f927e3be82aa8d6d9dda16c0b0882ccb8ed299d923902aaf60ced090ba5fd4038538f407328010003f28c62d1f8c8d3d2e32f4a6d266b3625d2ee1fe1a15d310018042b678dc16f009dfae9ca466a5c0232f7d80cadcd398dac742fc30afebea0ac2432b68fc648,0xf0f456a0dbe37e35eeeea563becfd57ffba74f8be00dfd0ed8a77349481e942c1da5d570dd9e5e4d5bf86c7c464179e32b34fe7fedaf8a39a753f31df46dbc31bcf56844828eb09fa1a6ade0a6b604a094a9241800918084e981beaf3d0a2f702c6ad0e68e3c479093819adff0baacfe45036a3e93e11603c22b6abce69398c1b8a9013ed931bf80892b63bcbf49c449044768c14739752f700d5358f29d9e862078a8d9ed7eeaae7ed19b4166730ca5b096dff3f2e911d56eb094b7eb2a657b5aa7988e20fcc9e5dc0640a16f9afc46278a86aaa000797ac2e8c05df2af40f1597243503a3e80031c98281ae05473c7dddaefefdf7e6d60e609e8ad5a214bea03a0cbaed2d415a4d81e298943682e4afb4f823e60c3b17cc4a3b08dc1b51e7026473c50fd675caa60342c3011f1fe926d7edf39f071a041d652885a7e2186772c0b3b1261482b926367b4ce4f5c482b77d7d952953f195a35649bcc0b241e580059bdcf70ad54afdccf02d8a0e833f7f5c02fcf6b87dfffb46ef21ece0f2b674dd510e34811bab92c2d8d85c2949420c1f2044caa4e2b75548757c1b0dbc227750d5494e6808d278470bea09f277baddb7e96c1289a5463bbfe6f0de10801810b825a083f15879a3f87e02fa5b06cfffb11cc88dd05cfe22f6ffa91af7097204c31e33986fba8e78aec85b6471921946df0fd6c7efbfbf8b817af402c1711f87bfff07abbefd024021734503c32c7b2ecd7958828cc5f177ede56f6f0c0051501f70721764d05051ec14456a1791a3d02d31c19161367d96585e7aa87a4226f6061826969301498f8e1d76a5667af00a2f97f0c80c7a987efdaa4a8b1fa14b1b65d407411420ebe5ce502bcd3a58e05048824af1f865a2f81e6f4d0a2b0c436911044d053a972666504a005c7e566884cfd430393e498662c7eda9a7c148f5cefbdde8147726ace56d0bc0812564b110463c001ee3b7113a7e5039e5afb7c69f86231ef4ee15217c76eb6c00e8e9af83d181e5c987622aa774909148058ff12305a406dea2cd375285d0214cd48c81629337d409e3301042a5ae0b9030ba60f0a9221d852182fa43f94dce7d4deee4d2c8901992322016f47e623cd0039c3af5b436004b28271220b457abbd9ff3feddba90211028dcc6f000f8df29844479a92f27e3ee72ba27f8d21efcf6350e9a95dac8984df685e5e5a81b43e68132f163e154831455b0acb14a73fef1453f7b55617076257ef65ba45b51734bc78517fe30a84f12f195d89220a99616009fcab7bb7c9523460cdee1ef411742f5a49f1b6cd2d66ff82bee15c8fa32d57030209c96a909d2143fbc001800153520d3f90a7ff8c690bf440d5c0fd83be45570f26cd838aaeefeea52f83d71b7e3a45c3ed509c68a5c0cfff70039b9b7e949ccfb92db13a27d68f56033b195fd3b6aa81ce,0x8011000400129900822000a41a3198443338e032a001219220b108008000c0106450d01425b25c840a7040044241a1e200401c08e0298248591c4c66838046b001708084010c02810a586620280a448221c58c2004686c204281a89084040120060d4020004464b8855f70001f44348c10018c14202401001104111a200400280acc0881023082aa390414430702e31ccd334320000004b10480100e0452c0411a00130650000405821182010ba802c7aa64229810708e592501140401528040281820009b478041000081a08108006014a70002b2250178040096820c21300341774571012af9d412908c01243410d1000191050103028836004c2000100e0540d320088f000d0d8c2417542c87b7b40cf18400024019a6c4001003084f0802918150000660c600f72d9a8364b0008208008002bc045484ab6d03af65871400206a01042b43000410860092804c258285035b1214a10080a2948085584400040ee01cf9000c203820040282008231a000020200042010c32048c700840801c8c243e0d07c3000000a1460602e0040113210000262701702040040410220e326211802c04041c8248a800628912022a30085948840350a520080d102802001b0430000008000003688028808b2419ea61616c881040004c062c00004207984000200080008000007e50439e11cad105200000198090b01592890cb08f2e0fc04438020020e801100000000112725400348c494004004260000010998041008a80420c10d254e0f2141f26081144d04808d00749817230342028488a408020200082004064d043a0d5431030020850e031c00024504410404080fd1380b2a0a00100208490ea0a00a0204d101382329c14a4100900060f5140091880400c602c456008d278422ad090257a0e201a8d9a1d8041048808050018084005a20090201505019e28000102808304009244000031a8020a0b175816004013a00760082040c00222c2143032320ce943001c230000280053328bd61365812c1609041c403c420d2403500d240687f822205055210a0001880080008729700980042808100002c047900d0805001c182000c0604a0d62082314033002a0c54c95263440093302408384450481039009476001002824043c9ec7c058026380387a1d8405501240088ad6460411310700128140423c06400520ad0100004522494088022401800000000a0201800120012207220380a08a20402011161105490005125348030a04d400844008d5264c8486183885a71b2c0448b824010006469080028ad128125021183c13d8158b30c500108862544a15000021888011e0318708c1804813cc90051900404331680145020800000044a08000000200001e782a0acaa6b1091d80245a04de04843d512a0480000103088012000204004441810102404006001,0x88d28b9a60800db4903f058008066208c460fcd4fde467924183ed6c3ff24e4cafb2bafd86401b2e08d312a3c16da01943c60b00f004467e60fbf9b37ef3b411c83cfc3ae03f67e8878d01cdc31fb7fff56f03d7c86b9e8844e534cda9f6e8fabf439cf5631a2086e3a81d6c1a7d061cffe15c9ee8683ffaebebd45c5ffb0b097538172ee00747766b2961df8543f73e074931d4bf2e99caf8ee23118442f773267fadebffdfed34c2e6d7ef480123a4c62f406cf06ea8c99db08408094010da1506101470b6782427f56407c740f94d15058145b12888207f917d3c542238a0605b8af45547dff050103ed15000936dcb14cead4c48a1f81f791801aad34a93e41df97787f6a7223c1f2255593d889769273c3dd3c66823854475662c0079effb8c6053397215504c38273f646ef6df6e740f9441b1ff83482e65419cce99d40f05e3cce10112186106b70902385c0386c028dca0cc53c989020397480207bf13e8204e2b08742c3207c589105cc094514fccaf7d1c308c5153dab5000009832184f3cb4ad0462d7884d621c6f049204a2382d1896c475a191b01e4f1431d9d892912f9d2d200b164fc01a60de845e20826979d7cbbfbca004a24d6eb7be4a886d7a03b4637eedc3bd77d2424dc140c0a82600bab2cb1410073fdd0b0f53dc7639f50d711f731860c8000bb99619886fdffcc3d0c428a68549203f487f84ff0c57017855202bc8ddf1da27131f8fbd80030a67b23bd948ab20840917277a035c167a7c58b0023cf310062fce92edc2ede0e3a7897cd8114a205e06c48904064895409596eac014a20498be6d88a1ec22bc3dfb2f348fbbc0e05ec74c45f452c9d0960c1e174101e34aee4708d083e893079347c95f29f36b0a2f8b7f798ff3016d2a840dce9884ca1808ea301fb44817822cb02c190e06c889e585919680743d81c36c225515e1adc747f4411070fe79ff5e714e8896eb8018112f01fb3640f2a18090319cd0588511212e71154d093bb9024a5480cd90a090049b0cbf235debf1bf8306de2cbdd2a0c8df32a825484ac482f56182dee145d349f7fd10569c1dc5098139c192a2c26e23154aa1d92a01d0454244cccd00a80bd4237cde2950805c53d20824b34902dbea4c82a4e46dbe16516dfee26dc19754621d23aa88dfff8107d19b9fbeecda8e1ed725a6463b2344fe320d4dfd58a1ed0a5360e83fc939733ac8a2078406ea2de8168b0cc9fbb1848a099e9c9a021200fd8f58cf97c043f633b1f8d6a2a55b2494009ae50750c534115837afa7dc039ce07c4654430002c01a0504f3411408f21f3abdf5ff94501fffdf462d169fc4af42afee9be0e77893539dd5fb3f287f036d968729b2c3167e15c806007fea0c70e69285b2f57e2fffbb0f95299084fc0d1fb43cf6164455e2c5b7e972b112e6cbeede59dfbe79],
[0x7e8600aa1f5504031257aa5900006608884511a8522c8cd0b32aa4e325e82f87018820a4da098870c40ea22b9da41c1d042f41803d5fd59506a2321dbd6fa8070804680258800af02001b0906972461a40f4b7ce4800c880d080120010e85423e27c40420e5ab0088d82c6f881dee966143481c1448197d794bfc936c764482198890110cb91584300dcca4d83a183c0d410c02e1afcea0ecce52ee3b0d1949eb27b64d8caa79acb68ce74fe92b21c990092d903cc81d2beda9e207b3634072261d42674471b85bcec110c0610e7284f1d4da85816048e81fc022943a23490d071c5810d26216ed4a0665591688b957fdef55ceafee01271087082022f6e34b1889ebfe9be9dc500703221a28883fec30d7d8bae69be448a365047bb05c5b0cccd8cc04902a028c86ea1c1498f12112dda2d6046f3d23681609318589531039f5e71e6ea9ea4dce9a900ec11b0808f68c6236c45f24ae7434a06000ed09b0bcaf06c4d02ad4a442bd410ed3dd9048800009c37c867d220183636381e03727c8839a81a0603c24bdfc3230effc1d3fa4c084703a08030848013e82c1e239c898003a8a888033e76a4e7092150b540c44e248060b17c516298048db6cd387e42028c24fff57ec855672b0574ee0b6f8001086002f2bfb6fa6b8056456b0b89a4639604223844e11718701b422312ce13f460d00228008414225269948a2160940581800f8506102dc810e00780e80d05030aa4e078a56bd91422d6c00b25430706625b44b04298f09b931c9d23ed12b0c0af1ee04166d4c83d723a1201a214df82881a123c967844fae476a0abab70f10023febd0a07199de03a1a78252c46c94611fe32288a7550fd20390cc1b849645222b9c8a63f0a03059f42cc1385e326f8ce9608dc367722149ab085705a5ec11f36aac006440b3405d057889b2ce710e60a2e241800d722e647ac8c1397ce610a800370639a4980a40ee1df9ed6ff15d5e94840cc0124785014538706005210079892248288b6613950c4188eff830c05430df3334ef6289775003ada5dfa4def1829c91fe3ccea0c3877e2022c91586f3e5d529e02f6eaf018c0569e91138028a1ce188a988a3d00195201338eb415502cc4d691012db6c90e216939b19ca5163408456d5cc1cc001507e4bab3429857868a766c4063826388a206e70b0a101b877a0d8281485df92dc1231107258148defab1e08219e6243fd9c05312c04d0ab2993aa6f832d447c248ea3957c61eb7eaa66a3e18e48da1c4193afdfd1f364c80098e12c110ca6a582201b7918e0648002c5339b8e105137c3c94c76ae62f54ca98826b94300072c02cf0f6cd62c16d5f927be625d337e8c4854041b78dd2df0426015a11f10365187454a9c2364a0827e06cb1f6766a483ac6535967c737062ffea3e0da701401bd5e852ad96a99f8,0x3e7b7b7234860e96c5a7f56400c4c8384c0108c401574506470acd59a08404441541c24f82480d3508fbfea249a9215282562e52d89edc767ae3f1fbfff2b010880e8badbf09380885be0046d26930bb410a4b074b8a8ec88821242b90e4c033a7a50524258602c110ea8dccfc0a4649524e7e27484830354ee9822c5fc60089bcd7713c03014683047972b43419b15c87ccc3ceaf0e99cbc968de5105ce5551be3fbfeda25fea2ec04247c9892161a1b63f406c926f22c8b536a4488058b88e0182340032b9c8041d18d18001107393908835916b1cc80347d5ee3ed200e449345a0a923f47ddf6266ca7d15e9905efe116cfaf4c0a2f909f29753ef6c14a35373ebbc05402ec042f2120d4f83b2a00df1eb80e93e4c53b673cd1a4c4c5143dde7cb8f3328332471a983236c085c0dee4e7e807fc554ae319fa754bdc4fe0d5f7de4aa8e8e156003c8f88080109cbef0604c25d208e3e3ab942a37d41b881b40440a3420dbdb7ec930707ed514c8004f481fb86f90082c8c8435c36180809f27104538b6ea0242c34253696c3402300a4fc51685b71477b996e02423002b8158cab8850509200886492019bd4edd0ef7fb698840110a71d94c366d28360249003cfb21bec9d4268b05768a0a6fa1000820331ebafeea481407384ddb09cc4426cc04c6390541d072e06443b89ec3d560d0008806348422006ea01f29e1960570205100c77ee97bffee202533cd35439a9c81a021bbd9002801f4092939d8fbd73ac070c281cae9d30206e53516a4809dd8a05f01f41231a23a5a578ad346fcda0f39b494754f3fab2e8abae880510063bc3d4b5e015fa128045b532ea4df180e019ba26f3c984902a8cb45140bf5e08d08f48d284eb972140268244362beff0986b92d45aac904d23705f25f7ed519b38262c6103b8c9dd18d0239b6e2814cd806a7441fd7d8f0ca80637680cf601e1be7e0209f8d88c79cb2f7d876f9161ec569088c6980c05c73d3852650624020daf704c209b7e134a000228c6c8b0929836d7ea31fe621bb6022c5e906aa04eb854098df61009a41349ddeb26f74940ddc4988803be190dad0cb02180881c17853eab824408e0e9019c2c55c71f648f8261792904924b34cf6d9c98c0494f474aa0051af5d11d0891de596ed74ebe201ae94062dc0a306639c7056d5a7865769a757d6e3a1ce5d7a297f49b130e80928ff303c46b20d8174f243c04adb034c6a18e04018ca144e2e792699574cebb77907448216c0d7efa4988d0aff9be91777c408b6ae4b08a4fca3218b3c010c066a01e215d5a0bd5d3434ac914918bd2d16d81882624059903ed26f6cbe7ccadf6559007794a5f3b721e0abd102cdd997ef065e1429003a5cf17c79e5ea963abb7c8a1e69f8d9764de3fce613daa4a23446bdb2e5e5ecb61846744a343f5858f8ff,0x28608e2024000010012aa440100440088161c98408614800090a8008008443440510024da61a180608aa22804809815c0e540000d0031e176af3f9b3fed7ae9cb0af7a5d7c1fc1cde5cc20391ad0840a6026bf3879587b79c7c521efb38a6c479e21fc6b3bb0857700889d3c8c1c23166c81400ac9e6a2f6b623881dc144796f677dd70e4ce9434e6421e0880f400b732e82880523662cc03404e861d220e6d45e4bfde1834ada249000040010ce3625e6af602c004002c0b35e20014c003054400625d08cc32db720e48406c011809c930d4e15f07080331023ed7e40200882480082001011110a06650100489080ede905deaf4449869000482822f7204a12412ab8044400800403236159c00000a43a25003760232090b0c00425c14504236100428001140000a004a0a681c28606084600e4fc01c120501d255408400158685b9d5708d044c1589a00100200080b0040440a0002342d09b6403801be0280010c0146e404002c010003cc2120401002b0cf8f389e040cd85356441100008a200c0103a6701202042ce001c0841120c07019d885044850ae8180060203d0010413902987550001cc6800e4000400c0400000e808a9c28c004229d0280e0347040db22b48a2688831d600248220200c84808128848ea0d828602850b061b004af5c9c1000900007408581808700f64f0c00080d0402ca481284020031e013a04080000101004162008500393129ffc00030a00210879e0202048501c0008800e8d3e205302c2a65b0515042320540200e8116029b04033685a0a14a088d080858a742504ba0077a202b02bd48071fd17b83d58002419b8202085826002c100580300263ca211409370e2010408ce90183c4345c8452010541201c0300025302b830208488888a050205f884c451c32a490d82f1b0609851e81a4040570e2443542a34282f891c96afb0012c4a9d042ac93632e0a48124858aac5c981f71776d36c849020906ff09d3048a9a001052e9a1ee2a977081041082ee441622522f4b02c002140020111c2228020000a21a3cc8400aa084204c8d27c4a84d08203890988030686e640b1120401082900800a0086595044504000b003c80c626c002a24088100010833825601ed0c2084243e0a54200300226a5040a40311041011b8b685c7019803ebecda0c0ee58f2d3204a1815a8009695c78082701982006ef83fa100d00a8a0600001502982420c0f2a0988801004880006000015058308b000525c001e0000008884a0469c06930056403fa3695eb7850c22a400f45101f54c6a32c8906412040223625a400000d0a2468cec20805c006d3cd0ac194248001aa084201261d888005b0121d43521220a260a60881610202a1550aa1001005e1a2c83bb44831fb00cc5e053100490160265a0007fe587b0ba20a80e17108da44f,0x1d61d749dd95eb767c49059b66bf22bb40daae751ff1aa6ddfee17bf7ff63bfbab2f3d8b00c82137b5051dd3b93e4408ffdaa3d532d64c24990180e4801251aed7cf105e0c33676e76273317c0cb1a7d43334c0d5b45435b043f445d02d0f2c783910f95e161da63eb44652916310d1772eefbebda13bcf83f91e4a13b6bbf9f6daaaa61022f685ddd3dc1f07f1bbc2a2f04a7ff29ca8952fb3bf171c0bddbb0cc1f402167db5148a1ee7dbef73afdf945180abc3cf2ee02d06a894948d578f287ca44a8dce32a4697f7743efc74d3b2e27c6fbaa0f8d6d48b94401419b89e4c9a08a4c4be4006495d008bc4da66e4e0202421140bbd6b96bdff6cf9d01df01ece6954772b8972fbb6c0057a2286417d720e25bc1bbc4572d17fce7c902aa79c6a7aebe70eaffdf584c491d09246b30d9a9b1ef9200722f1c8bc6da18f72fbea5878543bcd71d8a598735bcc3e97fb7f480ca82d53d7dcb93f695ff427e05fa7feb08b22d12333453f2afd031f6dca5dbaf7d2060c7fcfe7635aca20a6ecfeb7953fab0f8d85427fe599901a5173afee36a8fe287dc18808f117b33e41eb12d8cebdc65b9b4aaffff989e1f5ecdd9d41fb7865f6fffe75813d7bd5625e5f2e7ff43e24df4176dbc950e21fdd518c7051e50f376966b71154679027fad4867364f93bcf37f77efff80f331e1df5aff41b9f2bfe7b7774fa83d3c650d3de166bfdfeffdffdbbcfeaeddff7bfcc6c3aaab3bfbfe9d7deb7a0f40074b94bb1abd75ae160ca1c80d7395988138af8d222e957720689b6484896c61c61b4411e702d783754cf9b92c32f0019cd0bd01f3a045f5c468013af39e053d5e478954cb40a5ea7a0938dd31f6d37f0883cc01ac70b6ad7c7bc38372914ca0a31c3f3e957480fe4757072a955773988d80a1b93b3e925027e33d9673de77a6f724a618a9a7dbba6dd481e9d2d6b0ea14772646836b76c353493dc70822105e34422300408c8a914874f51d82f858bca296bdffc7e69196569df2d7a58bcc8dbfbdfde0c963bd83713ad9e88d928cabf407dcdd8f53e4c73dd5355eb0ebe32a58135773e7e9f62f7d5dd29f909154bea475f93d2db29d3895927c29e9fbc5601f10eb28c8854100bb71eef16558c1fa1ba06c3447a5b4901d6be80a37113d9fd50f04e2bbbea6c595891d207dc751c64a7f81870f305b60af6a5092eb6a383a558626bd7f166e705ebb0e71fbe97f6682ef9dda5f3a2d5e4467dace8b99669fb6eee2ae0a74f9f8da9fe81f3ed737e6357e4023944a1203d761dc734ad7173d98fef4bc679f926cf1dbf6ad44458bdc71be6b7f75808f03d467ed46f868680eb371361a7a57fe13645066dc02b0ceb16aabe9dcadefdf1a1f5fff7e7cb7a9a6b2d5b555dcca166937d921c3889d7343b0d2ceff36b290c924ed78a0b31a8bd5fe7dae8c9f51db0],
[0xf21a004719331c0081f50a1d1800980c33515036b208e9d2b31504e5a7e1e25055d0f294053af4180a76d21650c121f643c21ca8e02fc79c51bc4e06cb82c798433c98a0794800e17edb2eeb2f1a769b48fd8dbc9bab1e5373b28c710403d93b941ce6286d04ab4b8f32d60c391c7cc6280505d564513d04059d836c3b744f6743d85c860f5f4b832958f00541094b45c2b9c01c0cd91c63cca1acedcaf111d3f79b5306d283175d37dfa41e93fbffdfa29c25210aa549fbe4c299b92268142aadd422e64b3498259c51ae01018e300f10ee005d165da7fc6478880242ddb353117fc81be23eecb600ff610b629893700247a00100a284115a720202219cbe01000c006812369c04a847dd964079fec38c5df9c00b7dc489b7d8778a3fd549aecda080713de02b8e732b2561a7bb5db20f6981829b983503e3d82c0384fd43887810462ba6a75df7b2844c32c1408ea84160eb575a6aec05009de47fd81fca5bf16a1add90ce04391415ee407b84d9e2c5bf3231000c04103a20011410423158d9ecd8eaf2f20e9bf36521fcc0f7d3110815013202161f7a7510209f9fa8a1a72af484bc456c6574ca993ebcb563a6922086f0af28112a1f42098440a97613fef3a5a12180d55137a84294cca2cd9cb723b1ca7237fe34622881454c20f98dbb17063ed87480971feccc3966aa2b06109024018c080f015a2c59ff8b67619401408021022630395e30e8061c282d40026bc490788573a6bfd7da8ec6636425a243e1059128e3cf898568623705ebbaa08f0bf6d091e63126237f51ab531246844d653614f74cc48b42660884aaf79e111506c2a6038314200919211b95efe5e37850b65a081554bd3c0fcdc75c796085a989c0a2369e79617e7cf81b81298acdf71cac4c16622a668680a2703e1a5af0d8bb350c80cb8d80c65e199b20e26aa61a6e11fba08db62393348cfa9ae6a59348480d2d85b584a65c0790567a080033290d342c85f407c838e7dd878b9040c00c86c4f3a3add37aff6bf8ee6dcbd8afcbe3f38eed01b5ae60bfc0fb7cf204fd84312d99e3008200a809a2026e13911714635048c0c183012db1fcb69c274521ff6880a940be0d6e4d7c39288985b245d0501291f326c02b54f814049319c0927948716e5ccc82b647a1eeaf77fad47724eef8ee4060419332f01130c4d35444265b1612d02001047bae94810002515a456676f8aabc8e243e89c260d6401c4e3eaa0a33cb25f7d04690eab95d9666f398e663229cd4bf21008f5a7dfac8fbde8289580b4348486d64299504280fb6d478dea1b59bf9c34157bcd50f68c72d7e8c1103634411795ffa5c5cae0c92c0465de0dbe43407f7fc84d04023028b90cd782c6000c16007c59ce6f0aaa2331091676040b375666850ee7680496b06f1371a43a3c83a7847eb5d62910ce6727bb1,0x6625e47c195e3747c580f96259e883b40c8b2671d7a2b6fcfa517fd6e16db4b8ea6dd1f251b74131f755d57e373e5ea7b92bfd5d2f67e44890080600102016e569d1f4709020212742040875050462d20d41b12c781667b50722cc18064d0234014060175021ec786994622086c154a243663fe5235bc0004c995041977b727491000002dcf206202e18df63a8c0cdd0384804f99c48bc2b86b433de9ad90b2e4034101a749530d21f5adbcfc16f5180ae9066408a2699ac0c6c3484814e037060224b10044405da4399d460018d396220d32105b03d6836a80ffa255db92812cb2d8885b8b87118f801644dc52ed00020401010098711799fb2009500f541fa23a60565c9632f20be422cabe040c04302031d30d3c7ed0b97bc53698b0ae115862ae2508567ab19dca589e50708a0f82321eb58f997d644fd93aa4ca73ea78c1144e69b4b6d8a80cfc5f5f2ef3c3008828a09f6ffed818cd6b5f7827247fc74e8a12dd1f673f540b2ff1811b7ddfdcb061f006983c2f64028104480074562fc634011989904347c59d40186d28afec30a13e8310f05c8a6f6f2b0501d705f8c6bcc750011b3383610f61d42cd59d10fb7961472b24010a3d7b00d07cd7cec5356e24dd4174f81050b81f95908c70512777ee6c72b711118710207aa4b0614082ca221cbf16edd06a372646e1563c689f2b7f43263cc2562edf1bb3dd8868c1f877fffda14ffe6cdff7e9d7cbc8504ce27071b75fb386b4824190d1a9315cb267e432123880782ec114a17e18a6ad15422cdc90604ddd84d4e13c14263abd6825448294dd4460454c9438d1883e90b008068042fa0ca043d1c48d15077ec014f6701a40ad34bc2553c819c16284383a8fb2bf6af06e94cb70a10214fd34590e7564e3438310d2b180cbd2911012680682522b10603b6f636262cf8701836f9b89835094058d4a1b880036650137a32e83a4a13d41b63aadc00d8a27a00c6bac2287c701f89aaec86e857927dc0f6c162523f9140e51bcc7832110991cb3118443132c9e91c9248c451f70ffe8b0044d93580375e3cce25a50610b73ae1bdce4344d5a06dcce4f13e9030897f38d39c1db7d86b59aedffcc00b0c602e18454c223fb1fef563d8c8a10b2a080e06ad8c13d80b64082872bb9e7d0004e60bac7a24d5900921bdc9c802659d01068df26640a56ec401621a383a5c8806b4756b00605a9b1618f8ae8e66137c22ce7ef889f5cacb3aebd20026981ec89435293cf0a191edaa12fed726743d7b0001852a9400d402020a91a2274611be58b96f0ac24e813e4d8508a58a76461b0b0d510d870360212f59ba08681eeb5b32225237fc31441060f90270425093a8e6970faddf16bd4fe34f04b19c489a751415090e5e44e9e05593600053b290d4ca7f33f380e520fd798187004ab8f6751c848e219b0,0x79e4b7fcbe48e5fb260ff5f9c3f9efe38ceda28b5294854a574bfef275fea6842ca8edf0fdd2fff7eaffe7ee7cdf7bf7c4bf5e97cda04f972ee2b3793c7fa8097e5b7f78def7fd62d524b11711320a78c63234cd0b40a29b827d5b005a8cd483b9711f522fd9ca430bc081d0c0b188603406ebff5f986ad394bac804df63ff16d417f7d8fe2e7c01403fc33abc220422174a942debf8684cdb3a3df97928043c45ffedf8afefbbc6491fff5ffe24f999451bd99ffc5b77a69b9b24393fb38fc055e59b61f41871a04b9985f892ef2b5d0d51cb53ed82ca809387c069a315cc7dd432cfec048a940076e64ff4119d08affdfc5effffe10278a5f5db76bf6d31ee1dae9fd1ba1de3697e9c016b3a064955318c1dacf9be4d677b7bcfc555025edd4c4e93efc2dea648951c92d09b6e83027aa57e704062c27f0be1c0f80112298fd71be4a985607661e546f842107cb35524b33437c2ede75b32094e8e84dfe06efe817dcba235ffd7fdf5fc3cdf04b9800afd3cfa6fea1bb7bf7ffa91efcbb88078af3f0602deb89acd7e3e97b2cb1523f9eec576e589f0061581207f61085ca013e2ba4a3b88ac27146f00156a40dd6db7696f77146460aaf8c57b7f6a5e2287b17cfb233eca755127857ec2dd3e61481e3ef7ffbffafbaa506ec5597bb64923140c20ee49f777f81304e0c20782df47fdc07d70073c947779f71ff690806ac53ff76178c8def8fbffff263214c86d0954581df8e4efdfa0a2b7e1a201dad3c2d80870b0e69c80d9b2981c72f006e84a30c286400cd40375887a964184cb44fb975a79fad3f175b2bd5fc7ba4b54e1b2cbffbd8a5f705ba6e4f42263274c094ac1d27be3401dead3613b1d7875c9f4607240f417cf3a84154e43c42771f73430b897119bb0cd648df9f35704dbd7251125ae4a060419559e539146e14eeb70f30ab9789c5a5fe1d561cfab17f6b8e8440317f1ce7b7849987bf24dcf24f3b457e35c0ed24a37c4977a8d7b5fd074bf01fb75c190c70310ce50e43fbaff9204e4071d2d63113a6ad51a5d0ddc13ffbfeaede3503b7d318f134a15648bbcf4708ede75fc388e300affd14a575960578ade73e23a2f25a90f99138304b29de258c00e26bba94df4bb1dc72549bb9da4b7b5303da81303f65230756e7058ef17ae648a9f37513f8b0ee0efd266cd932399d6d36905ed35da5d7a2113eb97f8692160fa733cc65ad29f5fecefd63f293fa1b1b264cc5889409c6e2ba7fa6e70bb3684eea326f73cc740f7fee0979e7d25082c75488e16e107fc1a99d0023c47f2a02f4c3c862228c83c3c801004662758d83375eefed43c9e02a1fd452c72e6477ee212092a7debdf8cee6d9ba1218f5d96cbec77756b499e9b709afb414419542e8857613e08b09007a33aed3bb7f7e207c467f3cdffca3298a8266bc4fad14d9878,0x38f81a20211000101122a64400044c8802011e84d451e31a066a000100940048202002fda080040408820b804081001132540002f0fa001a602319db57d280188046018a3349980a002808828a524068c80e04000179d84cc8016037919046c2aea705b8290203870364ad1cfc8f0370ad81000008b572f68274cd3c4040009b8ad2313d151941c94c202090378830cfcd26c806222601e0491000490d1d48c1a60a4f84824a8aa48e01241008000001382d822c280981c4830a40215031ba22010608803af8e87c5a0389800011082d90405a412e90804f406094780c83d06814d1003c02068f4610180016201105efe117cfafe400007100080508ee084a14051ab8a04e21412112180810091b6a00c71826c40801004040408022a4100008194518a08280891606308050c00002060046001db8c3580600889504429000706efa1802a9c0880009927a0800b1416ba08dea898020b042004004070000200014641323048002ac200003e841120488a00ce8863861400c48630687380880820000000040004010a83926102048080064bf80415310c05408004600e94cb58901d3c9002240150864040839191403e04800080eb11c3318004222d04291c0008115a003e3c0c264b65613e0bc39011398119008800cadc000600015b0984980bc0123204618000780040bd1008c11962ef002b80801420142880086560970200080000260003050000880838052542398c86073308595c21442058000ca4448b480822cc0148401b8334098ea00180dfc831a082188a1902010240d8c402109a8a0b0c042b9b39e128802ef02a514c42f83d3920414d9c2b0ad1144881c008200f05806a68156c9010228381008508088600a519010380b02a0b708c0026f04cea18544eab122052288d6a212c8440b010c1713b06821d9147293a2e048a440002a2201af206e6449840800d4855a2740b4e328a4980000665d72853f11420c8e008cc110852500142860029220000d4d2040208b66d300305020002051001188e526d84224611e08207206c0849050214db02828040841614c7c400e70018cb18800040e0a18828a1288a9210903988927cd000028054b87201050004013a2c00c05212003346ba034909049c25240701412ddd11d5008a1595a210412101c74006aee0771263882406c741502000c5a02193a1eafc7880116150300318abb8100826900001101240018356400a0e0dd140221032400678021095840850361604511440009d88852a08e38409b240c00222a408808603fa496230010c060b21223191b0210501782c1851caae27c4c099802a02600432020852c448588114cf44718015d03300d2054d000d0622061402000b80f00035001c1ca882ae080a2000e8a2c0704a5400821758048014028db02225d5853d15b19805131028854e]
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
    (rawBigPlanes.map fun lv => extractMask13 lv 0) = [7,56,73,448,1537,6145,0,0,0,0,0] := by
  decide +kernel

theorem lane0_activeFamily_eq_extracted_row :
    slotLineActiveFamily rawBigPlanes 0 =
      (((rawBigPlanes.map fun lv => extractMask13 lv 0).filter fun m => m ≠ 0).toFinset.image (decode 13)) := by
  rw [slotLineActiveFamily_eq_nonzeroLaneMasks_image_decode]
  rw [laneMasksOfPlanes_eq_extract]

theorem lane0_activeFamily_eq_row0_pure :
    slotLineActiveFamily rawBigPlanes 0 =
      ([7,56,73,448,1537,6145].toFinset.image (decode 13)) := by
  rw [lane0_activeFamily_eq_extracted_row]
  rw [lane0_extract_eq]
  rfl


end CycRawPlaneW
