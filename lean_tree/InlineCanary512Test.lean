import Mathlib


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

set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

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

/-! inlined from E19m.TerminalCompute -/

/-!
Pure computational definitions shared by kernel-checking artifacts and their
soundness proofs.  This file deliberately imports nothing, so finite certificate
chunks can use the same constants without loading the Mathlib environment.
-/

namespace E19Atomic

def clear (m : Nat) : Nat := m &&& (m-1)

def pos (w i : Nat) : Nat := (w >>> (5*i)) % 32

def permOK (n w : Nat) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

def fits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clear (b &&& u) == 0)

def colorOK (n : Nat) (blocks : List Nat) (groups : List (List Nat)) : Bool :=
  let assigned (a : Nat) := groups.any fun g => g.contains a
  decide (groups.length ≤ n) &&
    groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := 2^i ||| 2^j
      !(fits blocks pair) || assigned pair)

def ovMask (e : Nat × Nat × Nat) : Nat := (1 <<< e.1) ||| (1 <<< e.2.1)

def ovLookupMask : List (Nat × Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | e :: es, m => if ovMask e = m then some e.2.2 else ovLookupMask es m

def largeElems (blocks : List Nat) (packed c : Nat) : List Nat :=
  blocks.zipIdx.filterMap fun bp =>
    if pos packed bp.2 = c then some bp.1 else none

def ovElems (ov : List (Nat × Nat × Nat)) (c : Nat) : List Nat :=
  ov.filterMap fun e => if e.2.2 = c then some (ovMask e) else none

def pairIndices (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

def modPairs (n : Nat) (blocks : List Nat) (ov : List (Nat × Nat × Nat)) (c : Nat) : List Nat :=
  (pairIndices n).filterMap fun ij =>
    let p := (1 <<< ij.1) ||| (1 <<< ij.2)
    if fits blocks p && decide (ovLookupMask ov p = none) && decide ((ij.1 + ij.2) % n = c) then
      some p
    else none

def groupMod (n : Nat) (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) (c : Nat) : List Nat :=
  largeElems blocks packed c ++ ovElems ov c ++ modPairs n blocks ov c

def groupsMod (n : Nat) (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) : List (List Nat) :=
  (List.range n).map (groupMod n blocks packed ov)

def allPairsBool {α : Type} [DecidableEq α] (xs : List α) (p : α → α → Bool) : Bool :=
  xs.all fun x => xs.all fun y => p x y

def largeCert (blocks : List Nat) (packed : Nat) : Bool :=
  allPairsBool blocks.zipIdx fun bp bq =>
    decide (bp.2 = bq.2) || ((bp.1 &&& bq.1) == 0) || (pos packed bp.2 != pos packed bq.2)

def largeColorsCert (n : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  blocks.zipIdx.all fun bp => decide (pos packed bp.2 < n)

def ovBasicCert (n : Nat) (blocks : List Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  ov.all fun e =>
    decide (e.1 < e.2.1) && decide (e.2.1 < n) && decide (e.2.2 < n) &&
      fits blocks (ovMask e)

def ovLargeCert (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  ov.all fun e =>
    blocks.zipIdx.all fun bp =>
      if bp.1.testBit e.1 || bp.1.testBit e.2.1 then
        pos packed bp.2 != e.2.2
      else true

def ovPairCert (ov : List (Nat × Nat × Nat)) : Bool :=
  allPairsBool ov fun e f =>
    if ovMask e = ovMask f then decide (e.2.2 = f.2.2)
    else ((ovMask e &&& ovMask f) == 0) || (e.2.2 != f.2.2)

def noLargeModCert (n : Nat) (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  blocks.zipIdx.all fun bp =>
    (List.range n).all fun x =>
      let c := pos packed bp.2
      let z := (c + n - x) % n
      let p := (1 <<< x) ||| (1 <<< z)
      !(bp.1.testBit x) ||
        decide (z = x) ||
        !(fits blocks p) ||
        decide (ovLookupMask ov p ≠ none)

def ovEndpointCert (n : Nat) (blocks : List Nat) (ov : List (Nat × Nat × Nat))
    (x y c : Nat) : Bool :=
  let z := (c + n - x) % n
  let p := (1 <<< x) ||| (1 <<< z)
  decide (z = x ∨ z = y) || !(fits blocks p) || decide (ovLookupMask ov p ≠ none)

def noOvModCert (n : Nat) (blocks : List Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  ov.all fun e =>
    ovEndpointCert n blocks ov e.1 e.2.1 e.2.2 &&
    ovEndpointCert n blocks ov e.2.1 e.1 e.2.2

def modCertOK (n : Nat) (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  largeColorsCert n blocks packed && largeCert blocks packed &&
    ovBasicCert n blocks ov && ovLargeCert blocks packed ov && ovPairCert ov &&
    noLargeModCert n blocks packed ov && noOvModCert n blocks ov


end E19Atomic

namespace E19AtomicMask

open E19Atomic

def applyPosGo (w b : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | i :: is, acc => applyPosGo w b is (if b.testBit i then acc ||| (1 <<< pos w i) else acc)

def applyMaskPos (n w b : Nat) : Nat := applyPosGo w b (List.range n) 0

/-- `packed` is NOT stored in the certificate: it is the (untrusted) SDR output
    computed inside the same `decide`, and only rechecked by `modCertOK`. -/
def termRowOK (n w : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  permOK n w && blocks.all (· < 2 ^ n) &&
    (blocks.map (applyMaskPos n w)).all (· < 2 ^ n) &&
    modCertOK n (blocks.map (applyMaskPos n w)) packed []

end E19AtomicMask

namespace E19Sat

def costof (s : Nat) : Nat := if s = 3 then 2 else if s = 4 then 5 else 9

def popc (b : Nat) : Nat :=
  (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) + ((b >>> 4) &&& 1) +
  ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1) + ((b >>> 7) &&& 1) + ((b >>> 8) &&& 1) +
  ((b >>> 9) &&& 1) + ((b >>> 10) &&& 1) + ((b >>> 11) &&& 1) + ((b >>> 12) &&& 1)

end E19Sat

namespace E19E2E

def supBits (bs : List Nat) : Nat := bs.foldr (· ||| ·) 0

end E19E2E

namespace E19TerminalScan

open E19Sat E19E2E

def terminalEntryValid (e : Nat) : Bool := decide ((e &&& 1) = 1)
def terminalEntryW (e : Nat) : Nat := (e >>> 1) &&& ((1 <<< 65) - 1)
def terminalEntryPacked (e : Nat) : Nat := (e >>> 66) &&& ((1 <<< 62) - 1)

def scanTerminalNodes (target : Nat) (core : List Nat)
    (extOfNode : Nat → List Nat) (candAt termEntryAt : Nat → Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, limit, i =>
    if limit ≤ i then true else
    let t := extOfNode i
    let bs := core ++ t.map candAt
    let exact := decide (popc (supBits bs) = target)
    let e := termEntryAt i
    if exact then
      terminalEntryValid e && E19AtomicMask.termRowOK 13 (terminalEntryW e) bs (terminalEntryPacked e) &&
        scanTerminalNodes target core extOfNode candAt termEntryAt fuel limit (i+1)
    else
      decide (e = 0) && scanTerminalNodes target core extOfNode candAt termEntryAt fuel limit (i+1)

end E19TerminalScan

namespace E19Sat

open E19Atomic E19AtomicMask

def blocksOf (core candL t : List Nat) : List Nat := core ++ t.map (fun a => candL.getD a 0)

def costL (bs : List Nat) : Nat := (bs.map (fun b => costof (popc b))).sum

def legalBits (bs : List Nat) (b : Nat) : Bool :=
  decide (b < 8192) && decide (3 ≤ popc b) && decide (popc b ≤ 5) &&
    bs.all (fun u => clear (b &&& u) == 0) && decide (costL bs + costof (popc b) ≤ 23)

def wfBlocks (bs : List Nat) : Bool := bs.all (· < 8192) && decide bs.Nodup

def setEqL (xs ys : List Nat) : Bool := xs.all (ys.contains ·) && ys.all (xs.contains ·)

def setBits : List Nat → Nat
  | [] => 0
  | b :: bs => setBits bs ||| (1 <<< b)

def setEqB (xs ys : List Nat) : Bool := xs.all (ys.contains ·) && ys.all (xs.contains ·)

def quickLegal (ext : List Nat) (cst : Nat) (bc : Nat × Nat) : Bool :=
  ext.all (fun u => clear (bc.1 &&& u) == 0) && decide (cst + bc.2 ≤ 23)

def attemptOK (core candL perms : List Nat) (mem : List Nat → Bool) (bs : List Nat) (b : Nat)
    (wt : Nat × List Nat) : Bool :=
  decide (wt.1 < perms.length) && mem wt.2 &&
    setEqB ((b :: bs).map (applyMaskPos 13 (perms.getD wt.1 0))) (blocksOf core candL wt.2)

def checkNode (core candL perms : List Nat) (mem : List Nat → Bool) (bs ext : List Nat) (cst : Nat) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], _ => true
  | bc :: cs, ws =>
    if quickLegal ext cst bc then
      match ws with
      | w :: ws' => attemptOK core candL perms mem bs bc.1 w &&
          checkNode core candL perms mem bs ext cst cs ws'
      | [] => false
    else checkNode core candL perms mem bs ext cst cs ws

def candList (core : List Nat) : List Nat := (List.range 8192).filter (legalBits core)

def candCost (candL : List Nat) : List (Nat × Nat) := candL.map fun b => (b, costof (popc b))

def satOK (core candL : List Nat) (candC : List (Nat × Nat)) (perms : List Nat) (mem : List Nat → Bool)
    (nodes : List (List Nat × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    wfBlocks (blocksOf core candL nw.1) &&
      checkNode core candL perms mem (blocksOf core candL nw.1) (nw.1.map (fun a => candL.getD a 0))
        (costL (blocksOf core candL nw.1)) candC nw.2


end E19Sat

namespace E19SatTarget

open E19Sat E19E2E

def quickViable (target : Nat) (bs : List Nat) (cst : Nat) (bc : Nat × Nat) : Bool :=
  let sup := supBits bs ||| bc.1
  let cc := cst + bc.2
  decide (popc sup ≤ target) && decide (target ≤ popc sup + 3 * ((23 - cc) / 2))

def checkNodeTarget (target : Nat) (core candL perms : List Nat) (mem : List Nat → Bool)
    (bs ext : List Nat) (cst : Nat) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], _ => true
  | bc :: cs, ws =>
    if quickLegal ext cst bc then
      if quickViable target bs cst bc then
        match ws with
        | w :: ws' => attemptOK core candL perms mem bs bc.1 w &&
            checkNodeTarget target core candL perms mem bs ext cst cs ws'
        | [] => false
      else checkNodeTarget target core candL perms mem bs ext cst cs ws
    else checkNodeTarget target core candL perms mem bs ext cst cs ws

def satOKTarget (target : Nat) (core candL : List Nat) (candC : List (Nat × Nat)) (perms : List Nat)
    (mem : List Nat → Bool) (nodes : List (List Nat × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    wfBlocks (blocksOf core candL nw.1) &&
      checkNodeTarget target core candL perms mem (blocksOf core candL nw.1)
        (nw.1.map (fun a => candL.getD a 0)) (costL (blocksOf core candL nw.1)) candC nw.2


end E19SatTarget

/-! inlined from E19m.Mod -/


open Finset

namespace E19Atomic

variable {α : Type*} [Fintype α] [DecidableEq α]

def incType : List (Finset α) → α → ℕ
  | [], _ => 0
  | B :: bs, x => (if x ∈ B then 1 else 0) + 2 * incType bs x

theorem incType_eq_head_tail {B : Finset α} {bs : List (Finset α)} {x y : α}
    (h : incType (B :: bs) x = incType (B :: bs) y) :
    (x ∈ B ↔ y ∈ B) ∧ incType bs x = incType bs y := by
  unfold incType at h
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx, hy] at h
  · exact ⟨iff_of_true hx hy, h⟩
  · omega
  · omega
  · exact ⟨iff_of_false hx hy, h⟩

theorem mem_iff_of_incType_eq {bs : List (Finset α)} {x y : α}
    (h : incType bs x = incType bs y) {B : Finset α} (hB : B ∈ bs) :
    x ∈ B ↔ y ∈ B := by
  induction bs with
  | nil => simp at hB
  | cons C cs ih =>
    rcases List.mem_cons.mp hB with rfl | htail
    · exact (incType_eq_head_tail h).1
    · exact ih (incType_eq_head_tail h).2 htail

theorem incType_symm_of_preserving {bs : List (Finset α)} {σ : Equiv.Perm α}
    (hσ : ∀ x, incType bs (σ x) = incType bs x) (y : α) :
    incType bs (σ.symm y) = incType bs y := by
  have h := hσ (σ.symm y)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem map_eq_of_incType_preserving {bs : List (Finset α)} {σ : Equiv.Perm α}
    (hσ : ∀ x, incType bs (σ x) = incType bs x) {B : Finset α} (hB : B ∈ bs) :
    B.map σ.toEmbedding = B := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact (mem_iff_of_incType_eq (hσ x) hB).mpr hx
  · intro hy
    refine Finset.mem_map.mpr ⟨σ.symm y, ?_, ?_⟩
    · exact (mem_iff_of_incType_eq (incType_symm_of_preserving hσ y) hB).mpr hy
    · simp

theorem exists_mem_of_incType_ne_zero {bs : List (Finset α)} {x : α}
    (h : incType bs x ≠ 0) : ∃ B ∈ bs, x ∈ B := by
  induction bs with
  | nil => simp [incType] at h
  | cons C cs ih =>
    unfold incType at h
    by_cases hx : x ∈ C
    · exact ⟨C, by simp, hx⟩
    · simp [hx] at h
      obtain ⟨B,hB,hxB⟩ := ih h
      exact ⟨B, List.mem_cons_of_mem C hB, hxB⟩

theorem eq_of_same_nonzero_incType {bs : List (Finset α)} {c : Finset α}
    (hlinear : ∀ B ∈ bs, (B ∩ c).card ≤ 1)
    {x y : α} (hx : x ∈ c) (hy : y ∈ c)
    (htype : incType bs x = incType bs y) (hne : incType bs x ≠ 0) :
    x = y := by
  obtain ⟨B,hB,hxB⟩ := exists_mem_of_incType_ne_zero hne
  have hyB : y ∈ B := (mem_iff_of_incType_eq htype hB).mp hxB
  exact Finset.card_le_one.mp (hlinear B hB) x (mem_inter.mpr ⟨hxB,hx⟩) y (mem_inter.mpr ⟨hyB,hy⟩)

theorem incType_testBit (bs : List (Finset α)) (x : α) (i : ℕ) :
    (incType bs x).testBit i = true ↔
      ∃ B ∈ bs[i]?, x ∈ B := by
  induction bs generalizing i with
  | nil =>
    cases i <;> simp [incType]
  | cons C cs ih =>
    cases i with
    | zero =>
      unfold incType
      by_cases hx : x ∈ C <;> simp [hx, Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ]
      rw [show incType (C :: cs) x = (if x ∈ C then 1 else 0) + 2 * incType cs x from rfl]
      have hdiv : ((if x ∈ C then 1 else 0) + 2 * incType cs x) / 2 = incType cs x := by
        by_cases hx : x ∈ C <;> simp [hx] <;> omega
      rw [hdiv]
      simpa [List.getElem?_cons_succ] using ih j

theorem exists_testBit_of_ne_zero {m : ℕ} (hm : m ≠ 0) : ∃ i, m.testBit i = true := by
  cases hb : m.bitIndices with
  | nil =>
    have hsum := Nat.sum_map_two_pow_bitIndices m
    rw [hb] at hsum
    simp at hsum
    omega
  | cons i is =>
    refine ⟨i, ?_⟩
    exact Nat.mem_bitIndices.mp (by simp [hb])

theorem disjoint_incType_of_linearity {bs : List (Finset α)} {c : Finset α}
    (hlinear : ∀ B ∈ bs, (B ∩ c).card ≤ 1)
    {x y : α} (hx : x ∈ c) (hy : y ∈ c) (hxy : x ≠ y) :
    (incType bs x) &&& (incType bs y) = 0 := by
  by_contra hne
  obtain ⟨i,hi⟩ := exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and] at hi
  simp at hi
  obtain ⟨hxbit,hybit⟩ := hi
  obtain ⟨B,hB,hxB⟩ := (incType_testBit bs x i).mp hxbit
  obtain ⟨C,hC,hyC⟩ := (incType_testBit bs y i).mp hybit
  have hBC : B = C := by
    exact Option.some.inj (hB.symm.trans hC)
  subst C
  have hBl : B ∈ bs := List.mem_of_getElem? hB
  have hcard := hlinear B hBl
  have xmem : x ∈ B ∩ c := Finset.mem_inter.mpr ⟨hxB,hx⟩
  have ymem : y ∈ B ∩ c := Finset.mem_inter.mpr ⟨hyC,hy⟩
  exact hxy (Finset.card_le_one.mp hcard x xmem y ymem)


def fiberIn (ty : α → ℕ) (q : ℕ) (s : Finset α) : Finset {x : α // ty x = q} :=
  univ.filter (fun x => (x : α) ∈ s)

theorem fiberIn_card (ty : α → ℕ) (q : ℕ) (s : Finset α) :
    (fiberIn ty q s).card = (s.filter fun x => ty x = q).card := by
  classical
  have himage : (fiberIn ty q s).image (fun x : {x : α // ty x = q} => (x : α)) =
      s.filter (fun x => ty x = q) := by
    ext x
    simp [fiberIn]
  rw [← himage]
  exact (Finset.card_image_of_injective (fiberIn ty q s) Subtype.val_injective).symm

theorem fiber_perm_map (ty : α → ℕ) (s t : Finset α)
    (hcard : s.card = t.card)
    (h : ∀ q, (fiberIn ty q s).card = (fiberIn ty q t).card) :
    ∃ σ : Equiv.Perm α, s.map σ.toEmbedding = t ∧ (∀ x, ty (σ x) = ty x) := by
  classical
  choose τ hτ using fun q => Equiv.Perm.exists_map_finset_eq (fiberIn ty q s) (fiberIn ty q t) (h q)
  let σ := Equiv.ofFiberEquiv (f := ty) (g := ty) (fun q => τ q)
  have hval (x : α) : σ x = ((τ (ty x)) ⟨x, rfl⟩ : α) := by
    rw [show σ x = ((τ (ty x)) ((Equiv.sigmaFiberEquiv ty).symm x).snd : α) from
      Equiv.ofFiberEquiv_apply (fun q => τ q) x]
    congr 1
  have hsub : s.map σ.toEmbedding ⊆ t := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    have xmem : (⟨x,rfl⟩ : {z : α // ty z = ty x}) ∈ fiberIn ty (ty x) s := by
      simp [fiberIn,hx]
    have xmem2 : ((τ (ty x)) ⟨x,rfl⟩) ∈ fiberIn ty (ty x) t := by
      rw [← hτ (ty x)]
      exact Finset.mem_map.mpr ⟨⟨x,rfl⟩,xmem,rfl⟩
    have htmem : ((τ (ty x)) ⟨x,rfl⟩ : α) ∈ t := by
      simpa [fiberIn] using xmem2
    show σ x ∈ t
    rw [hval x]
    exact htmem
  refine ⟨σ, ?_, ?_⟩
  · exact Finset.eq_of_subset_of_card_le hsub (by simpa [Finset.card_map] using hcard.ge)
  · intro x
    exact Equiv.ofFiberEquiv_map (fun q => τ q) x

theorem card_eq_zero_add_hittypes (ty : α → ℕ) (c : Finset α)
    (h1 : ∀ q, q ≠ 0 → (c.filter fun x => ty x = q).card ≤ 1) :
    c.card = (c.filter fun x => ty x = 0).card + ((c.image ty).erase 0).card := by
  classical
  let f := fun q => (c.filter fun x => ty x = q).card
  have hsum : c.card = ∑ q ∈ c.image ty, f q := Finset.card_eq_sum_card_image ty c
  have hsplit : (∑ q ∈ c.image ty, f q) = f 0 + ∑ q ∈ (c.image ty).erase 0, f q := by
    by_cases hz : 0 ∈ c.image ty
    · exact (Finset.add_sum_erase (c.image ty) f hz).symm
    · have he : (c.image ty).erase 0 = c.image ty := Finset.erase_eq_of_notMem hz
      have hz0 : f 0 = 0 := by
        rw [Finset.card_eq_zero]
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        by_contra hty
        apply hz
        exact Finset.mem_image.mpr ⟨x,hx,hty⟩
      rw [he,hz0,zero_add]
  have hone : ∀ q ∈ (c.image ty).erase 0, f q = 1 := by
    intro q hq
    have hqimg : q ∈ c.image ty := Finset.mem_of_mem_erase hq
    have hq0 : q ≠ 0 := Finset.ne_of_mem_erase hq
    obtain ⟨x,hx,hty⟩ := Finset.mem_image.mp hqimg
    have hxq : x ∈ c.filter (fun z => ty z = q) := Finset.mem_filter.mpr ⟨hx,hty⟩
    have pos : 0 < f q := Finset.card_pos.mpr ⟨x,hxq⟩
    have le := h1 q hq0
    exact Nat.le_antisymm le (Nat.succ_le_of_lt pos)
  calc
    c.card = ∑ q ∈ c.image ty, f q := hsum
    _ = f 0 + ∑ q ∈ (c.image ty).erase 0, f q := hsplit
    _ = f 0 + ∑ q ∈ (c.image ty).erase 0, 1 := by
      congr 1
      exact Finset.sum_congr rfl hone
    _ = f 0 + ((c.image ty).erase 0).card := by
      simp

theorem canonicalize_candidate {bs : List (Finset α)} {c canonical : Finset α}
    (hcard : c.card = canonical.card)
    (hfiber : ∀ q, ((c.filter fun x => incType bs x = q).card) =
      ((canonical.filter fun x => incType bs x = q).card)) :
    ∃ σ : Equiv.Perm α, c.map σ.toEmbedding = canonical ∧
      ∀ B ∈ bs, B.map σ.toEmbedding = B := by
  classical
  have hf : ∀ q, (fiberIn (incType bs) q c).card = (fiberIn (incType bs) q canonical).card := by
    intro q
    rw [fiberIn_card,fiberIn_card]
    exact hfiber q
  obtain ⟨σ,hmap,hty⟩ := fiber_perm_map (incType bs) c canonical hcard hf
  exact ⟨σ,hmap,fun B hB => map_eq_of_incType_preserving hty hB⟩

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

def typeMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: bs, v => (if b.testBit v then 1 else 0) + 2 * typeMask bs v

def selMask (n b : ℕ) (bit : Bool) : ℕ :=
  if bit then b else (((1 <<< n) - 1) ^^^ b)

def atomMask : ℕ → List ℕ → ℕ → ℕ
  | n, [], q => if q = 0 then (1 <<< n) - 1 else 0
  | n, b :: bs, q => selMask n b (q.testBit 0) &&& atomMask n bs (q / 2)

theorem incType_eq_typeMask {n : ℕ} (blocks : List ℕ) (x : Fin n) :
    incType (blocks.map (decode n)) x = typeMask blocks x.val := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    unfold incType typeMask
    have hx : x ∈ decode n b ↔ b.testBit x.val = true := by
      simp [decode]
    by_cases hb : b.testBit x.val = true
    · have hxm : x ∈ decode n b := hx.mpr hb
      simp [hxm,hb,ih]
    · have hxm : x ∉ decode n b := by
        intro h
        exact hb (hx.mp h)
      simp [hxm,hb,ih]


theorem testBit_selMask {n b v : ℕ} (bit : Bool) (hv : v < n) :
    (selMask n b bit).testBit v = (if bit then b.testBit v else !(b.testBit v)) := by
  unfold selMask
  cases bit
  · simp only [Bool.false_eq_true, if_false]
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    simp [hv]
  · simp

theorem testBit_atomMask {n v : ℕ} (blocks : List ℕ) (q : ℕ) (hv : v < n) :
    (atomMask n blocks q).testBit v = true ↔ typeMask blocks v = q := by
  induction blocks generalizing q with
  | nil =>
    unfold atomMask typeMask
    by_cases hq : q = 0
    · subst q
      simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hv]
    · rw [if_neg hq]
      simp
      exact fun h : 0 = q => hq h.symm
  | cons b bs ih =>
    unfold atomMask typeMask
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_selMask _ hv, ih (q / 2)]
    constructor
    · rintro ⟨hhead,htail⟩
      have hm : (if b.testBit v then 1 else 0) = q % 2 := by
        rw [Nat.testBit_zero] at hhead
        rcases Nat.mod_two_eq_zero_or_one q with hqmod | hqmod <;>
          cases hbv : b.testBit v <;> simp [hbv,hqmod] at hhead ⊢
      omega
    · intro hqeq
      have hzero : (if b.testBit v then 1 else 0) < 2 := by
        cases b.testBit v <;> simp
      have hparts : typeMask bs v = q / 2 ∧ (if b.testBit v then 1 else 0) = q % 2 := by
        omega
      constructor
      · have hm := hparts.2
        rw [Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one q with hqmod | hqmod <;>
          cases hbv : b.testBit v <;> simp [hbv,hqmod] at hm ⊢
      · exact hparts.1


theorem fullMask_lt (n : ℕ) : (1 <<< n) - 1 < 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

theorem selMask_lt {n b : ℕ} (bit : Bool) (hb : b < 2 ^ n) : selMask n b bit < 2 ^ n := by
  unfold selMask
  cases bit
  · simp
    exact Nat.xor_lt_two_pow (fullMask_lt n) hb
  · simpa using hb

theorem atomMask_lt {n : ℕ} (blocks : List ℕ) (q : ℕ)
    (hb : ∀ b ∈ blocks, b < 2 ^ n) : atomMask n blocks q < 2 ^ n := by
  induction blocks generalizing q with
  | nil =>
    unfold atomMask
    by_cases hq : q = 0
    · subst q
      rw [if_pos rfl]
      exact fullMask_lt n
    · rw [if_neg hq]
      exact Nat.two_pow_pos n
  | cons b bs ih =>
    unfold atomMask
    exact Nat.and_lt_two_pow _ (ih (q / 2) fun x hx => hb x (List.mem_cons_of_mem b hx))

theorem decode_atomMask {n : ℕ} (blocks : List ℕ) (q : ℕ)
    (hb : ∀ b ∈ blocks, b < 2 ^ n) (x : Fin n) :
    x ∈ decode n (atomMask n blocks q) ↔ incType (blocks.map (decode n)) x = q := by
  have hmem : x ∈ decode n (atomMask n blocks q) ↔
      (atomMask n blocks q).testBit x.val = true := by
    simp [decode]
  rw [hmem, testBit_atomMask blocks q x.isLt, incType_eq_typeMask]

theorem count_typeIn {n : ℕ} (C : Finset (Fin n)) (blocks : List ℕ) (q : ℕ)
    (hb : ∀ b ∈ blocks, b < 2 ^ n) :
    count (encode C &&& atomMask n blocks q) =
      (C.filter fun x => incType (blocks.map (decode n)) x = q).card := by
  have hde : encode (decode n (atomMask n blocks q)) = atomMask n blocks q :=
    encode_decode (atomMask_lt blocks q hb)
  rw [← hde, ← encode_inter, count_encode]
  congr 1
  ext x
  simp [decode_atomMask blocks q hb x]


def hitScan (blocks : List ℕ) (c : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | v :: vs, acc =>
    hitScan blocks c vs
      (if c.testBit v && typeMask blocks v != 0 then acc ||| (1 <<< typeMask blocks v) else acc)

theorem testBit_hitScan (blocks : List ℕ) (c : ℕ) (q : ℕ) :
    ∀ (vs : List ℕ) (acc : ℕ),
      (hitScan blocks c vs acc).testBit q = true ↔
        acc.testBit q = true ∨
          ∃ v ∈ vs, c.testBit v = true ∧ typeMask blocks v = q ∧ q ≠ 0 := by
  intro vs
  induction vs with
  | nil =>
    intro acc
    simp [hitScan]
  | cons v vs ih =>
    intro acc
    unfold hitScan
    by_cases hv : c.testBit v && typeMask blocks v != 0
    · rw [if_pos hv]
      rw [ih (acc ||| (1 <<< typeMask blocks v))]
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        decide_eq_true_eq]
      constructor
      · rintro ((hacc | hqeq) | ⟨w,hw,hwc,hwt,hq0⟩)
        · exact Or.inl hacc
        · subst hqeq
          right
          refine ⟨v, List.mem_cons_self, ?_, rfl, ?_⟩
          · have hcv : c.testBit v = true := (Bool.and_eq_true_iff.mp hv).1
            exact hcv
          · have htne : typeMask blocks v ≠ 0 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp hv).2
            exact htne
        · exact Or.inr ⟨w, List.mem_cons_of_mem v hw, hwc, hwt, hq0⟩
      · rintro (hacc | ⟨w,hw,hwc,hwt,hq0⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hw with rfl | hwtail
          · subst hwt
            exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨w,hwtail,hwc,hwt,hq0⟩
    · rw [if_neg hv]
      rw [ih acc]
      constructor
      · rintro (hacc | ⟨w,hw,rest⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨w, List.mem_cons_of_mem v hw, rest⟩
      · rintro (hacc | ⟨w,hw,hwc,hwt,hq0⟩)
        · exact Or.inl hacc
        · rcases List.mem_cons.mp hw with rfl | hwtail
          · subst hwt
            exfalso
            apply hv
            exact Bool.and_eq_true_iff.mpr ⟨hwc, bne_iff_ne.mpr hq0⟩
          · exact Or.inr ⟨w,hwtail,hwc,hwt,hq0⟩

def hitMask (n : ℕ) (blocks : List ℕ) (c : ℕ) : ℕ := hitScan blocks c (List.range n) 0


theorem testBit_hitMask {n q : ℕ} (blocks : List ℕ) (c : ℕ) :
    (hitMask n blocks c).testBit q = true ↔
      q ≠ 0 ∧ ∃ v < n, c.testBit v = true ∧ typeMask blocks v = q := by
  unfold hitMask
  rw [testBit_hitScan]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]
  constructor
  · rintro ⟨v,hv,hc,ht,hq⟩
    exact ⟨hq,v,hv,hc,ht⟩
  · rintro ⟨hq,v,hv,hc,ht⟩
    exact ⟨v,hv,hc,ht,hq⟩

theorem testBit_hitMask_encode {n q : ℕ} (blocks : List ℕ) (C : Finset (Fin n)) :
    (hitMask n blocks (encode C)).testBit q = true ↔
      q ≠ 0 ∧ ∃ x ∈ C, incType (blocks.map (decode n)) x = q := by
  rw [testBit_hitMask]
  constructor
  · rintro ⟨hq,v,hv,hc,ht⟩
    rw [testBit_encode_nat] at hc
    obtain ⟨x,hxC,hvx⟩ := hc
    refine ⟨hq,x,hxC,?_⟩
    rw [incType_eq_typeMask]
    rwa [hvx]
  · rintro ⟨hq,x,hxC,ht⟩
    refine ⟨hq,x.val,x.isLt,?_, ?_⟩
    · rw [testBit_encode_nat]
      exact ⟨x,hxC,rfl⟩
    · rw [← incType_eq_typeMask blocks x]
      exact ht


theorem filter_card_le_one_of_linear {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1)
    {q : ℕ} (hq : q ≠ 0) :
    (C.filter fun x => incType (blocks.map (decode n)) x = q).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [mem_filter] at hx hy
  have hne : incType (blocks.map (decode n)) x ≠ 0 := by
    rw [hx.2]
    exact hq
  exact eq_of_same_nonzero_incType hlinear hx.1 hy.1 (hx.2.trans hy.2.symm) hne

theorem filter_card_eq_hit_indicator {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1) (q : ℕ) :
    (C.filter fun x => incType (blocks.map (decode n)) x = q).card =
      if q = 0 then (C.filter fun x => incType (blocks.map (decode n)) x = 0).card
      else if (hitMask n blocks (encode C)).testBit q then 1 else 0 := by
  classical
  by_cases hq : q = 0
  · subst q
    rfl
  · simp only [hq, if_false]
    by_cases hh : (hitMask n blocks (encode C)).testBit q = true
    · rw [hh]
      obtain ⟨_,x,hxC,ht⟩ := (testBit_hitMask_encode blocks C).mp hh
      have hxmem : x ∈ C.filter (fun z => incType (blocks.map (decode n)) z = q) :=
        mem_filter.mpr ⟨hxC,ht⟩
      have pos : 0 < (C.filter fun z => incType (blocks.map (decode n)) z = q).card :=
        Finset.card_pos.mpr ⟨x,hxmem⟩
      have le := filter_card_le_one_of_linear blocks C hlinear hq
      exact Nat.le_antisymm le (Nat.succ_le_of_lt pos)
    · have hbfalse : (hitMask n blocks (encode C)).testBit q = false :=
        Bool.eq_false_iff.mpr hh
      rw [hbfalse]
      have hempty : C.filter (fun x => incType (blocks.map (decode n)) x = q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hxC htq
        have hit : (hitMask n blocks (encode C)).testBit q = true := by
          rw [testBit_hitMask_encode]
          exact ⟨hq,x,hxC,htq⟩
        rw [hbfalse] at hit
        contradiction
      simp [hempty]


theorem count_hitMask {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n)) :
    count (hitMask n blocks (encode C)) =
      ((C.image fun x => incType (blocks.map (decode n)) x).erase 0).card := by
  have eq : (hitMask n blocks (encode C)).bitIndices.toFinset =
      (C.image fun x => incType (blocks.map (decode n)) x).erase 0 := by
    ext q
    simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_erase, mem_image]
    rw [testBit_hitMask_encode]
  have h := congrArg Finset.card eq
  simpa only [count, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup] using h


def expectedTypeCount (hitMask z q : ℕ) : ℕ :=
  if q = 0 then z else if hitMask.testBit q then 1 else 0

def canonicalSpec (n : ℕ) (blocks : List ℕ) (hitMask z cmask : ℕ) : Bool :=
  (cmask < (1 <<< n)) &&
  count cmask == count hitMask + z &&
  (List.range (1 <<< blocks.length)).all fun q =>
    count (cmask &&& atomMask n blocks q) == expectedTypeCount hitMask z q

theorem canonicalSpec_sound {n : ℕ} {blocks : List ℕ} {hitMask z cmask : ℕ}
    (hblocks : ∀ b ∈ blocks, b < 2 ^ n)
    (h : canonicalSpec n blocks hitMask z cmask = true) :
    cmask < 2 ^ n ∧
      (decode n cmask).card = count hitMask + z ∧
      (∀ q < 1 <<< blocks.length,
        ((decode n cmask).filter fun x => incType (blocks.map (decode n)) x = q).card =
          expectedTypeCount hitMask z q) := by
  unfold canonicalSpec at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hbnd,hcard⟩,hall⟩ := h
  have hbnd' : cmask < 2 ^ n := by
    have hb := of_decide_eq_true hbnd
    rwa [Nat.shiftLeft_eq, one_mul] at hb
  refine ⟨hbnd', ?_, ?_⟩
  · have hc := beq_iff_eq.mp hcard
    have hde : encode (decode n cmask) = cmask := encode_decode hbnd'
    calc
      (decode n cmask).card = count cmask := by
        have hcount := count_encode (decode n cmask)
        rw [hde] at hcount
        exact hcount.symm
      _ = count hitMask + z := hc
  · intro q hq
    have hqmem : q ∈ List.range (1 <<< blocks.length) := List.mem_range.mpr hq
    have hqcheck := List.all_eq_true.mp hall q hqmem
    have hqeq := beq_iff_eq.mp hqcheck
    have hde : encode (decode n cmask) = cmask := encode_decode hbnd'
    have hcnt := count_typeIn (decode n cmask) blocks q hblocks
    rw [hde] at hcnt
    rw [← hcnt]
    exact hqeq


theorem typeMask_lt (blocks : List ℕ) (v : ℕ) : typeMask blocks v < 2 ^ blocks.length := by
  induction blocks with
  | nil =>
    simp [typeMask]
  | cons b bs ih =>
    unfold typeMask
    rw [List.length_cons, pow_succ]
    by_cases hb : b.testBit v <;> simp [hb] <;> omega

theorem incType_lt {n : ℕ} (blocks : List ℕ) (x : Fin n) :
    incType (blocks.map (decode n)) x < 2 ^ blocks.length := by
  rw [incType_eq_typeMask]
  exact typeMask_lt blocks x.val

theorem filter_card_zero_of_type_ge {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    {q : ℕ} (hq : 1 <<< blocks.length ≤ q) :
    (C.filter fun x => incType (blocks.map (decode n)) x = q).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hxC ht
  have lt := incType_lt blocks x
  rw [ht] at lt
  rw [Nat.shiftLeft_eq, one_mul] at hq
  omega

theorem candidate_canonical_perm {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hitMask z cmask : ℕ)
    (hblocks : ∀ b ∈ blocks, b < 2 ^ n)
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1)
    (hhit : hitMask = E19AtomicMask.hitMask n blocks (encode C))
    (hz : z = count (encode C &&& atomMask n blocks 0))
    (hcanon : canonicalSpec n blocks hitMask z cmask = true) :
    ∃ σ : Equiv.Perm (Fin n), C.map σ.toEmbedding = decode n cmask ∧
      ∀ B ∈ blocks.map (decode n), B.map σ.toEmbedding = B := by
  classical
  obtain ⟨hbnd,hcardcanon,hcountcanon⟩ := canonicalSpec_sound hblocks hcanon
  let D := decode n cmask
  have hcardC : C.card = count hitMask + z := by
    have hdec := card_eq_zero_add_hittypes (incType (blocks.map (decode n))) C
      (fun q hq => filter_card_le_one_of_linear blocks C hlinear hq)
    have hchit := count_hitMask blocks C
    rw [← hchit, ← hhit] at hdec
    have hzfilter : z = (C.filter fun x => incType (blocks.map (decode n)) x = 0).card := by
      rw [hz]
      exact count_typeIn C blocks 0 hblocks
    rw [← hzfilter] at hdec
    omega
  have hcard : C.card = D.card := by
    rw [hcardC, hcardcanon]
  have hfiber : ∀ q, (C.filter fun x => incType (blocks.map (decode n)) x = q).card =
      (D.filter fun x => incType (blocks.map (decode n)) x = q).card := by
    intro q
    by_cases hqR : q < 1 <<< blocks.length
    · have hleft := filter_card_eq_hit_indicator blocks C hlinear q
      rw [← hhit] at hleft
      have hzeroeq : (C.filter fun x => incType (blocks.map (decode n)) x = 0).card = z := by
        have hct := count_typeIn C blocks 0 hblocks
        exact hct.symm.trans hz.symm
      rw [hzeroeq] at hleft
      rw [hleft]
      exact (hcountcanon q hqR).symm
    · have hge : 1 <<< blocks.length ≤ q := le_of_not_gt hqR
      rw [filter_card_zero_of_type_ge blocks C hge, filter_card_zero_of_type_ge blocks D hge]
  exact canonicalize_candidate hcard hfiber


theorem hitScan_lt (blocks : List ℕ) (c : ℕ) :
    ∀ (vs : List ℕ) (acc : ℕ), acc < 2 ^ (1 <<< blocks.length) →
      hitScan blocks c vs acc < 2 ^ (1 <<< blocks.length) := by
  intro vs
  induction vs with
  | nil =>
    intro acc hacc
    exact hacc
  | cons v vs ih =>
    intro acc hacc
    unfold hitScan
    by_cases hv : c.testBit v && typeMask blocks v != 0
    · rw [if_pos hv]
      apply ih
      have ht : typeMask blocks v < 2 ^ blocks.length := typeMask_lt blocks v
      have hbit : (1 <<< typeMask blocks v) < 2 ^ (1 <<< blocks.length) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
        exact Nat.pow_lt_pow_right (by decide) ht
      exact Nat.or_lt_two_pow hacc hbit
    · rw [if_neg hv]
      exact ih acc hacc

theorem hitMask_lt (n : ℕ) (blocks : List ℕ) (c : ℕ) :
    hitMask n blocks c < 2 ^ (1 <<< blocks.length) := by
  unfold hitMask
  exact hitScan_lt blocks c (List.range n) 0 (Nat.two_pow_pos _)


def pairwiseHit (R hitMask : ℕ) : Bool :=
  (List.range R).all fun q1 =>
    (List.range R).all fun q2 =>
      if hitMask.testBit q1 && hitMask.testBit q2 && q1 != q2 then
        (q1 &&& q2) == 0
      else true

theorem pairwiseHit_sound {R hitMask q1 q2 : ℕ}
    (h : pairwiseHit R hitMask = true)
    (hq1 : q1 < R) (hq2 : q2 < R)
    (hb1 : hitMask.testBit q1 = true) (hb2 : hitMask.testBit q2 = true)
    (hne : q1 ≠ q2) :
    q1 &&& q2 = 0 := by
  unfold pairwiseHit at h
  have h1 := List.all_eq_true.mp h q1 (List.mem_range.mpr hq1)
  have h2 := List.all_eq_true.mp h1 q2 (List.mem_range.mpr hq2)
  rw [hb1, hb2, bne_iff_ne.mpr hne] at h2
  simp at h2
  exact h2



theorem count_mono {a b : ℕ} (h : ∀ j, a.testBit j = true → b.testBit j = true) :
    count a ≤ count b := by
  have ha := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := a))
  have hb := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := b))
  rw [count, count, ← ha, ← hb]
  apply Finset.card_le_card
  intro j hj
  simp only [List.mem_toFinset, Nat.mem_bitIndices] at hj ⊢
  exact h j hj

theorem count_pos_of_testBit {m j : ℕ} (h : m.testBit j = true) : 0 < count m := by
  have hj : j ∈ m.bitIndices := Nat.mem_bitIndices.mpr h
  have : m.bitIndices ≠ [] := by
    intro he
    rw [he] at hj
    simp at hj
  rw [count]
  exact List.length_pos_iff.mpr this

theorem card_eq_count_hitMask_add_zero {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1) :
    C.card = count (hitMask n blocks (encode C)) +
      (C.filter fun x => incType (blocks.map (decode n)) x = 0).card := by
  have hdec := card_eq_zero_add_hittypes (incType (blocks.map (decode n))) C
    (fun q hq => filter_card_le_one_of_linear blocks C hlinear hq)
  have hchit := count_hitMask blocks C
  rw [← hchit] at hdec
  omega

theorem card_eq_count_hitMask_add_z {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hblocks : ∀ b ∈ blocks, b < 2 ^ n)
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1) :
    C.card = count (hitMask n blocks (encode C)) +
      count (encode C &&& atomMask n blocks 0) := by
  rw [card_eq_count_hitMask_add_zero blocks C hlinear, count_typeIn C blocks 0 hblocks]

def presentHit (n : ℕ) (blocks : List ℕ) (R hitMask : ℕ) : Bool :=
  (List.range R).all fun q =>
    if hitMask.testBit q then decide (0 < count (atomMask n blocks q)) else true

theorem presentHit_sound {n : ℕ} {blocks : List ℕ} {R hitMask q : ℕ}
    (h : presentHit n blocks R hitMask = true) (hq : q < R)
    (hb : hitMask.testBit q = true) :
    0 < count (atomMask n blocks q) := by
  unfold presentHit at h
  have hqcheck := List.all_eq_true.mp h q (List.mem_range.mpr hq)
  rw [hb] at hqcheck
  exact of_decide_eq_true hqcheck

def structuralHit (n : ℕ) (blocks : List ℕ) (hitMask : ℕ) : Bool :=
  let R := 1 <<< blocks.length
  !(hitMask.testBit 0) &&
  pairwiseHit R hitMask &&
  presentHit n blocks R hitMask

def validPattern (n M : ℕ) (blocks : List ℕ) (hitMask z : ℕ) : Bool :=
  structuralHit n blocks hitMask &&
  decide (z ≤ count (atomMask n blocks 0)) &&
  decide (3 ≤ count hitMask + z) &&
  decide (count hitMask + z ≤ M) &&
  blocks.all (fun u => decide (count hitMask + z ≤ count u)) &&
  decide (blocks ≠ [] ∨ z = M)


theorem validPattern_of_candidate {n M : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hblocks : ∀ b ∈ blocks, b < 2 ^ n)
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1)
    (s3 : 3 ≤ C.card) (sM : C.card ≤ M)
    (horder : ∀ u ∈ blocks, C.card ≤ count u)
    (hstart : blocks = [] → C.card = M) :
    validPattern n M blocks (hitMask n blocks (encode C))
      (count (encode C &&& atomMask n blocks 0)) = true := by
  classical
  set hm := hitMask n blocks (encode C) with hmeq
  set z := count (encode C &&& atomMask n blocks 0) with hzdef
  have h0 : hm.testBit 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro hbit
    have hx := (testBit_hitMask_encode blocks C).mp hbit
    exact hx.1 rfl
  have hpair : pairwiseHit (1 <<< blocks.length) hm = true := by
    unfold pairwiseHit
    rw [List.all_eq_true]
    intro q1 hq1
    rw [List.all_eq_true]
    intro q2 hq2
    by_cases htrig : hm.testBit q1 && hm.testBit q2 && q1 != q2
    · rw [if_pos htrig]
      have hb1 : hm.testBit q1 = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp htrig).1).1
      have hb2 : hm.testBit q2 = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp htrig).1).2
      have hne : q1 ≠ q2 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp htrig).2
      obtain ⟨_,x,hxC,htx⟩ := (testBit_hitMask_encode blocks C).mp hb1
      obtain ⟨_,y,hyC,hty⟩ := (testBit_hitMask_encode blocks C).mp hb2
      have hxy : x ≠ y := by
        intro hxyeq
        apply hne
        rw [← htx, ← hty, hxyeq]
      have hd := disjoint_incType_of_linearity hlinear hxC hyC hxy
      rw [htx, hty] at hd
      exact beq_iff_eq.mpr hd
    · rw [if_neg htrig]
  have hpresent : presentHit n blocks (1 <<< blocks.length) hm = true := by
    unfold presentHit
    rw [List.all_eq_true]
    intro q hq
    by_cases hb : hm.testBit q = true
    · rw [hb]
      obtain ⟨_,x,hxC,htx⟩ := (testBit_hitMask_encode blocks C).mp hb
      have htype : typeMask blocks x.val = q := by
        rw [← incType_eq_typeMask blocks x]
        exact htx
      have hbit : (atomMask n blocks q).testBit x.val = true :=
        (testBit_atomMask blocks q x.isLt).mpr htype
      exact decide_eq_true (count_pos_of_testBit hbit)
    · have hbfalse : hm.testBit q = false := Bool.eq_false_iff.mpr hb
      rw [hbfalse]
      simp
  have hzle : z ≤ count (atomMask n blocks 0) := by
    rw [hzdef]
    apply count_mono
    intro j hj
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact hj.2
  have hcard : C.card = count hm + z := card_eq_count_hitMask_add_z blocks C hblocks hlinear
  have hcardfull : C.card = count (hitMask n blocks (encode C)) +
      count (encode C &&& atomMask n blocks 0) :=
    card_eq_count_hitMask_add_z blocks C hblocks hlinear
  have hstruct : structuralHit n blocks hm = true := by
    unfold structuralHit
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, hpair⟩, hpresent⟩
    rw [h0]
    rfl
  simp only [validPattern, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨hstruct, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact decide_eq_true hzle
  · exact decide_eq_true (by omega)
  · exact decide_eq_true (by omega)
  · rw [List.all_eq_true]
    intro u hu
    exact decide_eq_true (by have ho := horder u hu; omega)
  · by_cases hempty : blocks = []
    · subst blocks
      have hzcard : z = C.card := by
        rw [hzdef]
        rw [count_typeIn C ([] : List ℕ) 0 (by simp)]
        simp [incType]
      exact decide_eq_true (Or.inr (hzcard.trans (hstart rfl)))
    · exact decide_eq_true (Or.inl hempty)


theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq
  simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero,encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq,encode_eq_zero,nonempty_iff_ne_empty]

theorem inter_nonzero_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter,encode_nonzero_iff]

theorem encode_pair {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    encode {i,j} = 2^i.val ||| 2^j.val := by
  simp [encode,fold_insert,hne]

theorem pair_mask_iff {n : ℕ} (A : Finset (Fin n)) :
    A.card = 2 ↔ ∃ i j : Fin n, i < j ∧ encode A = 2^i.val ||| 2^j.val := by
  constructor
  · intro h
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo|hi
    · exact ⟨i,j,lo,encode_pair i j hn⟩
    · exact ⟨j,i,hi,(encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i,j,lo,e⟩
    have eq : A = {i,j} := encode_injective (e.trans (encode_pair i j lo.ne).symm)
    rw [eq,card_pair lo.ne]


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

theorem clear_twice_test (m : ℕ) : (clear (clear m) != 0) = decide (3 ≤ count m) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,decide_eq_true_eq,ne_eq,← count_zero_iff,count_clear,count_clear]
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

def Tree.get : Tree → ℕ → Option TRow
  | .leaf, _ => none
  | .node l v r, k =>
    if k == 0 then some v else if k % 2 == 1 then l.get (k / 2) else r.get (k / 2 - 1)


def Tree.all (p : TRow → Bool) : Tree → Bool
  | .leaf => true
  | .node l v r => l.all p && p v && r.all p

theorem Tree.all_get {p : TRow → Bool} :
    ∀ {T : Tree} {k : ℕ} {r : TRow}, T.all p = true → T.get k = some r → p r = true
  | .leaf, _, _, _, h => by simp [Tree.get] at h
  | .node l v r', k, r, ha, h => by
    simp only [Tree.all, Bool.and_eq_true] at ha
    simp only [Tree.get] at h
    split at h
    · cases h; exact ha.1.2
    · split at h
      · exact Tree.all_get ha.1.1 h
      · exact Tree.all_get ha.2 h

theorem tree_all_node {p : TRow → Bool} {l : Tree} {v : TRow} {r : Tree}
    (hl : l.all p = true) (hv : p v = true) (hr : r.all p = true) :
    (Tree.node l v r).all p = true := by
  simp [Tree.all, hl, hv, hr]


def evens {α : Type*} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evens xs

def odds {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: y :: xs => y :: odds xs

def buildBraunFuel : ℕ → List TRow → Tree
  | 0, _ => .leaf
  | _ + 1, [] => .leaf
  | fuel + 1, r :: rs => .node (buildBraunFuel fuel (evens rs)) r (buildBraunFuel fuel (odds rs))

def buildBraun (rows : List TRow) : Tree := buildBraunFuel rows.length rows

structure AEntry where
  hit : ℕ
  zero : ℕ
  dst : ℕ
  canon : ℕ

structure ARow where
  blocks : List ℕ
  entries : List AEntry

def atomEntryQ (n P : ℕ) (pre : List ARow) (T : Tree) (blocks : List ℕ) (e : AEntry) : Bool :=
  canonicalSpec n blocks e.hit e.zero e.canon &&
    if blocks.length < P then
      match pre[e.dst]? with
      | some dst => dst.blocks == blocks ++ [e.canon]
      | none => false
    else
      match T.get e.dst with
      | some dst => dst.blocks == blocks ++ [e.canon]
      | none => false

theorem count_eq_card (m : ℕ) : count m = m.bitIndices.toFinset.card := by
  rw [count, List.toFinset_card_of_nodup Nat.bitIndices_nodup]

theorem bitIndices_lor_toFinset (a b : ℕ) :
    (a ||| b).bitIndices.toFinset = a.bitIndices.toFinset ∪ b.bitIndices.toFinset := by
  ext x
  simp [Nat.testBit_lor]

theorem count_lor_of_disjoint {a b : ℕ} (h : a &&& b = 0) :
    count (a ||| b) = count a + count b := by
  have hunion := bitIndices_lor_toFinset a b
  have hdisj : Disjoint a.bitIndices.toFinset b.bitIndices.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x xa xb
    have ta : a.testBit x = true := by simpa using xa
    have tb : b.testBit x = true := by simpa using xb
    have hboth : (a &&& b).testBit x = true := by
      simp [Nat.testBit_land, ta, tb]
    rw [h] at hboth
    simp at hboth
  rw [count_eq_card, count_eq_card, count_eq_card, hunion,
    Finset.card_union_of_disjoint hdisj]

def orTypes : List ℕ → ℕ
  | [] => 0
  | q :: qs => q ||| orTypes qs

theorem land_lor (q a b : ℕ) : q &&& (a ||| b) = (q &&& a) ||| (q &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_land, Nat.testBit_lor]
  cases hq : q.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> rfl

theorem land_orTypes_eq_zero_of_forall {q : ℕ} {L : List ℕ}
    (h : ∀ r ∈ L, q &&& r = 0) : q &&& orTypes L = 0 := by
  induction L with
  | nil => simp [orTypes]
  | cons r qs ih =>
    have hr0 : q &&& r = 0 := h r List.mem_cons_self
    have hrest : ∀ x ∈ qs, q &&& x = 0 := by
      intro x hx
      exact h x (List.mem_cons_of_mem r hx)
    rw [orTypes, land_lor, hr0, ih hrest]
    simp

theorem exists_testBit_of_ne_zero {q : ℕ} (hq : q ≠ 0) : ∃ i, q.testBit i = true := by
  by_contra h
  push_neg at h
  have hz : q = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hf : q.testBit i = false := Bool.eq_false_iff.mpr (h i)
    rw [hf]
    simp
  exact hq hz

theorem length_le_count_orTypes (L : List ℕ) (hnodup : L.Nodup)
    (hnonzero : ∀ q ∈ L, q ≠ 0)
    (hdiff : ∀ q ∈ L, ∀ r ∈ L, q ≠ r → q &&& r = 0) :
    L.length ≤ count (orTypes L) := by
  induction L with
  | nil => simp [orTypes]
  | cons q qs ih =>
    have hqne : q ≠ 0 := hnonzero q List.mem_cons_self
    obtain ⟨i,hi⟩ := exists_testBit_of_ne_zero hqne
    have hqpos : 0 < count q := count_pos_of_testBit hi
    have hqnotmem : q ∉ qs := (List.nodup_cons.mp hnodup).1
    have hdisjor : q &&& orTypes qs = 0 := by
      apply land_orTypes_eq_zero_of_forall
      intro r hr
      apply hdiff q List.mem_cons_self r (List.mem_cons_of_mem q hr)
      intro hqr
      rw [hqr] at hqnotmem
      exact hqnotmem hr
    have hqs : qs.length ≤ count (orTypes qs) := by
      apply ih (List.nodup_cons.mp hnodup).2
      · intro x hx
        exact hnonzero x (List.mem_cons_of_mem q hx)
      · intro x hx y hy hxy
        exact hdiff x (List.mem_cons_of_mem q hx) y (List.mem_cons_of_mem q hy) hxy
    rw [orTypes, count_lor_of_disjoint hdisjor, List.length_cons]
    omega

theorem count_le_of_lt_two_pow {x k : ℕ} (hx : x < 2 ^ k) : count x ≤ k := by
  rw [count_eq_card]
  have hsub : x.bitIndices.toFinset ⊆ Finset.range k := by
    intro j hj
    have hjbit : j ∈ x.bitIndices := by simpa using hj
    have hle : 2 ^ j ≤ x := Nat.two_pow_le_of_mem_bitIndices hjbit
    have hltpow : 2 ^ j < 2 ^ k := lt_of_le_of_lt hle hx
    have hjk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow
    exact Finset.mem_range.mpr hjk
  calc
    x.bitIndices.toFinset.card ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := by simp

theorem orTypes_lt_two_pow_four {L : List ℕ} (h : ∀ q ∈ L, q < 2 ^ 4) :
    orTypes L < 2 ^ 4 := by
  induction L with
  | nil => decide
  | cons q qs ih =>
    have hq : q < 2 ^ 4 := h q List.mem_cons_self
    have hqs : ∀ x ∈ qs, x < 2 ^ 4 := by
      intro x hx
      exact h x (List.mem_cons_of_mem q hx)
    rw [orTypes]
    exact Nat.or_lt_two_pow hq (ih hqs)



def hitPositions4 : List ℕ := List.range' 1 15

def maskOfPositions (L : List ℕ) : ℕ := (L.map fun q => 1 <<< q).sum

def smallHitMasks4 : List ℕ :=
  (List.range 5).flatMap fun len =>
    (List.sublistsLen len hitPositions4).map maskOfPositions



theorem count_le_four_of_pairwiseHit16 {hm : ℕ}
    (hb0 : hm.testBit 0 = false) (hh : hm < 2 ^ 16)
    (hp : pairwiseHit 16 hm = true) : count hm ≤ 4 := by
  have hq16 : ∀ q ∈ hm.bitIndices, q < 16 := by
    intro q hq
    have hbit : hm.testBit q = true := Nat.mem_bitIndices.mp hq
    have hle : 2 ^ q ≤ hm := Nat.two_pow_le_of_mem_bitIndices hq
    have hltpow : 2 ^ q < 2 ^ 16 := lt_of_le_of_lt hle hh
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow
  have hnonzero : ∀ q ∈ hm.bitIndices, q ≠ 0 := by
    intro q hq hqz
    have hbit : hm.testBit q = true := Nat.mem_bitIndices.mp hq
    rw [hqz] at hbit
    rw [hb0] at hbit
    simp at hbit
  have hdiff : ∀ q ∈ hm.bitIndices, ∀ r ∈ hm.bitIndices, q ≠ r → q &&& r = 0 := by
    intro q hq r hr hne
    exact pairwiseHit_sound hp (hq16 q hq) (hq16 r hr)
      (Nat.mem_bitIndices.mp hq) (Nat.mem_bitIndices.mp hr) hne
  have hlenle := length_le_count_orTypes hm.bitIndices Nat.bitIndices_nodup hnonzero hdiff
  have hq16pow : ∀ q ∈ hm.bitIndices, q < 2 ^ 4 := by
    intro q hq
    exact hq16 q hq
  have horlt : orTypes hm.bitIndices < 2 ^ 4 := orTypes_lt_two_pow_four hq16pow
  have hcor : count (orTypes hm.bitIndices) ≤ 4 := count_le_of_lt_two_pow horlt
  exact le_trans hlenle hcor

theorem bitIndices_sublist_hitPositions4 {hm : ℕ}
    (hb0 : hm.testBit 0 = false) (hh : hm < 2 ^ 16) :
    hm.bitIndices.Sublist hitPositions4 := by
  have hsubset : hm.bitIndices ⊆ hitPositions4 := by
    intro q hq
    have hbit : hm.testBit q = true := Nat.mem_bitIndices.mp hq
    have hq0 : q ≠ 0 := by
      intro hqz
      rw [hqz, hb0] at hbit
      simp at hbit
    have hle : 2 ^ q ≤ hm := Nat.two_pow_le_of_mem_bitIndices hq
    have hltpow : 2 ^ q < 2 ^ 16 := lt_of_le_of_lt hle hh
    have hq16 : q < 16 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow
    rw [hitPositions4, List.mem_range']
    refine ⟨q - 1, by omega, by omega⟩
  have hsubperm : hm.bitIndices.Subperm hitPositions4 :=
    Nat.bitIndices_nodup.subperm hsubset
  exact List.sublist_of_subperm_of_pairwise hsubperm Nat.bitIndices_sorted.pairwise
    (List.sortedLT_range' 1 15 (by decide : (1 : ℕ) ≠ 0)).pairwise

theorem maskOfPositions_bitIndices (hm : ℕ) :
    maskOfPositions hm.bitIndices = hm := by
  simp [maskOfPositions, Nat.shiftLeft_eq, one_mul]

theorem mem_smallHitMasks4_of_pairwise {hm : ℕ}
    (hb0 : hm.testBit 0 = false) (hh : hm < 2 ^ 16)
    (hp : pairwiseHit 16 hm = true) :
    hm ∈ smallHitMasks4 := by
  have hcount : count hm ≤ 4 := count_le_four_of_pairwiseHit16 hb0 hh hp
  have hlen4 : hm.bitIndices.length ≤ 4 := hcount
  have hlenrange : hm.bitIndices.length ∈ List.range 5 :=
    List.mem_range.mpr (Nat.lt_succ_of_le hlen4)
  have hsub : hm.bitIndices.Sublist hitPositions4 := bitIndices_sublist_hitPositions4 hb0 hh
  have hmemlen : hm.bitIndices ∈ List.sublistsLen hm.bitIndices.length hitPositions4 :=
    List.mem_sublistsLen.mpr ⟨hsub, rfl⟩
  have hmemsmall : maskOfPositions hm.bitIndices ∈ smallHitMasks4 := by
    unfold smallHitMasks4
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨hm.bitIndices.length, hlenrange, hm.bitIndices, hmemlen, rfl⟩
  rwa [maskOfPositions_bitIndices hm] at hmemsmall


def pairMasks4 : List ℕ := [0,2,4,6,8,16,18,20,22,24,32,36,64,66,128,256,258,260,262,264,272,274,276,278,280,288,292,320,322,384,512,516,528,532,576,1024,1026,1040,1042,1056,2048,2064,4096,4098,4100,4102,4104,8192,8196,16384,16386,32768]

def pairwiseHitFast (hitMask : ℕ) : Bool :=
  hitMask.bitIndices.all fun q1 =>
    hitMask.bitIndices.all fun q2 =>
      if q1 != q2 then (q1 &&& q2) == 0 else true

theorem pairwiseHitFast_of_pairwiseHit16 {hm : ℕ}
    (hh : hm < 2 ^ 16) (hp : pairwiseHit 16 hm = true) :
    pairwiseHitFast hm = true := by
  unfold pairwiseHitFast
  rw [List.all_eq_true]
  intro q1 hq1
  rw [List.all_eq_true]
  intro q2 hq2
  by_cases hne : q1 = q2
  · simp [hne]
  · have hb1 : hm.testBit q1 = true := Nat.mem_bitIndices.mp hq1
    have hb2 : hm.testBit q2 = true := Nat.mem_bitIndices.mp hq2
    have hq1lt : q1 < 16 := by
      have hle : 2 ^ q1 ≤ hm := Nat.two_pow_le_of_mem_bitIndices hq1
      have hltpow : 2 ^ q1 < 2 ^ 16 := lt_of_le_of_lt hle hh
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow
    have hq2lt : q2 < 16 := by
      have hle : 2 ^ q2 ≤ hm := Nat.two_pow_le_of_mem_bitIndices hq2
      have hltpow : 2 ^ q2 < 2 ^ 16 := lt_of_le_of_lt hle hh
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow
    have hz := pairwiseHit_sound hp hq1lt hq2lt hb1 hb2 hne
    simp [hne, hz]

def pairMasks4RefineCheck : Bool :=
  smallHitMasks4.all fun hm =>
    if pairwiseHitFast hm then pairMasks4.contains hm else true

set_option maxHeartbeats 20000000 in
theorem pairMasks4RefineCheck_true : pairMasks4RefineCheck = true := by
  decide +kernel

theorem pairMasks4_complete {hm : ℕ}
    (hb0 : hm.testBit 0 = false) (hh : hm < 2 ^ 16)
    (hp : pairwiseHit 16 hm = true) :
    hm ∈ pairMasks4 := by
  have hsmall : hm ∈ smallHitMasks4 := mem_smallHitMasks4_of_pairwise hb0 hh hp
  have z := List.all_eq_true.mp pairMasks4RefineCheck_true hm hsmall
  have hfast := pairwiseHitFast_of_pairwiseHit16 hh hp
  rw [hfast] at z
  exact List.contains_iff_mem.mp z

def minCountWithM (M : ℕ) : List ℕ → ℕ
  | [] => M
  | u :: us => min (count u) (minCountWithM M us)

theorem le_minCountWithM {x M : ℕ} {blocks : List ℕ}
    (hM : x ≤ M) (hall : ∀ u ∈ blocks, x ≤ count u) :
    x ≤ minCountWithM M blocks := by
  induction blocks with
  | nil => exact hM
  | cons u us ih =>
    simp only [minCountWithM]
    exact le_min_iff.mpr ⟨hall u List.mem_cons_self,
      ih (fun v hv => hall v (List.mem_cons_of_mem u hv))⟩

def zLo (hitMask : ℕ) : ℕ := 3 - count hitMask

def zHi (n M : ℕ) (blocks : List ℕ) (hitMask : ℕ) : ℕ :=
  min (count (atomMask n blocks 0)) (minCountWithM M blocks - count hitMask)

def zCandidates (n M : ℕ) (blocks : List ℕ) (hitMask : ℕ) : List ℕ :=
  if zLo hitMask ≤ zHi n M blocks hitMask then
    (List.range (zHi n M blocks hitMask + 1 - zLo hitMask)).map fun z => zLo hitMask + z
  else []

theorem mem_zCandidates_of_valid {n M z : ℕ} {blocks : List ℕ} {hitMask : ℕ}
    (hvalid : validPattern n M blocks hitMask z = true) :
    z ∈ zCandidates n M blocks hitMask := by
  simp only [validPattern, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  have hz0 : z ≤ count (atomMask n blocks 0) := hvalid.1.1.1.1.2
  have h3 : 3 ≤ count hitMask + z := hvalid.1.1.1.2
  have hM : count hitMask + z ≤ M := hvalid.1.1.2
  have hall : ∀ u ∈ blocks, count hitMask + z ≤ count u := hvalid.1.2
  have hmincount : count hitMask + z ≤ minCountWithM M blocks :=
    le_minCountWithM hM hall
  have hsub : z ≤ minCountWithM M blocks - count hitMask := by omega
  have hzhi : z ≤ zHi n M blocks hitMask := by
    unfold zHi
    exact le_min_iff.mpr ⟨hz0,hsub⟩
  have hzlo : zLo hitMask ≤ z := by
    unfold zLo
    omega
  unfold zCandidates
  rw [if_pos (le_trans hzlo hzhi)]
  simp only [List.mem_map, List.mem_range]
  refine ⟨z - zLo hitMask, ?_, ?_⟩ <;> omega



def structuralHitCand (n : ℕ) (blocks : List ℕ) (hitMask : ℕ) : Bool :=
  if blocks.length = 4 then presentHit n blocks 16 hitMask else structuralHit n blocks hitMask

def validPatternCand (n M : ℕ) (blocks : List ℕ) (hitMask z : ℕ) : Bool :=
  structuralHitCand n blocks hitMask &&
  decide (z ≤ count (atomMask n blocks 0)) &&
  decide (3 ≤ count hitMask + z) &&
  decide (count hitMask + z ≤ M) &&
  blocks.all (fun u => decide (count hitMask + z ≤ count u)) &&
  decide (blocks ≠ [] ∨ z = M)

theorem validPatternCand_of_valid {n M z : ℕ} {blocks : List ℕ} {hitMask : ℕ}
    (hvalid : validPattern n M blocks hitMask z = true) :
    validPatternCand n M blocks hitMask z = true := by
  simp only [validPattern, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  have hstruct : structuralHit n blocks hitMask = true := hvalid.1.1.1.1.1
  have hpresent : presentHit n blocks (1 <<< blocks.length) hitMask = true := by
    unfold structuralHit at hstruct
    simp only [Bool.and_eq_true] at hstruct
    exact hstruct.2
  have hfast : structuralHitCand n blocks hitMask = true := by
    unfold structuralHitCand
    by_cases hlen : blocks.length = 4
    · rw [if_pos hlen]
      rw [hlen] at hpresent
      exact hpresent
    · rw [if_neg hlen]
      exact hstruct
  simp only [validPatternCand, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨hfast,hvalid.1.1.1.1.2⟩,hvalid.1.1.1.2⟩,hvalid.1.1.2⟩,hvalid.1.2⟩,hvalid.2⟩


def entryKey (e : AEntry) : ℕ × ℕ := (e.hit, e.zero)

def validKeys (n M : ℕ) (blocks : List ℕ) (hitMask : ℕ) : List (ℕ × ℕ) :=
  (zCandidates n M blocks hitMask).filterMap fun z =>
    if validPatternCand n M blocks hitMask z then some (hitMask, z) else none


def hitCandidates (blocks : List ℕ) : List ℕ :=
  if blocks.length = 4 then pairMasks4 else List.range (1 <<< (1 <<< blocks.length))

def allValidKeys (n M : ℕ) (blocks : List ℕ) : List (ℕ × ℕ) :=
  (hitCandidates blocks).flatMap fun hitMask => validKeys n M blocks hitMask

theorem mem_validKeys_of_valid {n M z : ℕ} {blocks : List ℕ} {hitMask : ℕ}
    (hvalid : validPattern n M blocks hitMask z = true) :
    (hitMask, z) ∈ validKeys n M blocks hitMask := by
  simp only [validKeys, List.mem_filterMap]
  refine ⟨z, mem_zCandidates_of_valid hvalid, ?_⟩
  simp [validPatternCand_of_valid hvalid]

theorem mem_allValidKeys_of_valid {n M z : ℕ} {blocks : List ℕ} {hitMask : ℕ}
    (hcand : hitMask ∈ hitCandidates blocks)
    (hvalid : validPattern n M blocks hitMask z = true) :
    (hitMask, z) ∈ allValidKeys n M blocks := by
  simp only [allValidKeys, List.mem_flatMap]
  exact ⟨hitMask,hcand,mem_validKeys_of_valid hvalid⟩


def atomEntryMatches (n P : ℕ) (pre : List ARow) (T : Tree) (blocks : List ℕ)
    (hitMask z : ℕ) (e : AEntry) : Bool :=
  e.hit == hitMask && e.zero == z && atomEntryQ n P pre T blocks e

def atomicRowQ (n M P : ℕ) (pre : List ARow) (T : Tree) (row : ARow) : Bool :=
  row.blocks.all (· < (1 <<< n)) &&
    row.entries.all (atomEntryQ n P pre T row.blocks) &&
    (row.entries.map entryKey == allValidKeys n M row.blocks)

theorem all_range_at {p : ℕ → Bool} {limit q : ℕ}
    (h : (List.range limit).all p = true) (hq : q < limit) : p q = true :=
  List.all_eq_true.mp h q (List.mem_range.mpr hq)

theorem atomEntryMatches_sound {n P : ℕ} {pre : List ARow} {T : Tree} {blocks : List ℕ}
    {hitMask z : ℕ} {entries : List AEntry}
    (h : entries.any (atomEntryMatches n P pre T blocks hitMask z) = true) :
    ∃ e ∈ entries, e.hit = hitMask ∧ e.zero = z ∧ atomEntryQ n P pre T blocks e = true := by
  rw [List.any_eq_true] at h
  obtain ⟨e,he,hcheck⟩ := h
  unfold atomEntryMatches at hcheck
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcheck
  exact ⟨e,he,beq_iff_eq.mp hcheck.1.1,beq_iff_eq.mp hcheck.1.2,hcheck.2⟩


def tstate (n : ℕ) (row : TRow) : Finset (Finset (Fin n)) :=
  row.blocks.toFinset.image (decode n)

def InTree (T : Tree) := {r : TRow // ∃ k, T.get k = some r}

theorem atomic_pre_step {n M P : ℕ} {pre : List ARow} {T : Tree}
    (hall : pre.all (atomicRowQ n M P pre T) = true) (row : ARow) (hrow : row ∈ pre)
    (Ws : List (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hbl : row.blocks = Ws.map fun A => encode (A.map e.toEmbedding))
    (B : Finset (Fin n)) (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ Ws, (B ∩ U).card ≤ 1)
    (horderWs : ∀ U ∈ Ws, B.card ≤ U.card)
    (hstart : Ws = [] → B.card = M) :
    (Ws.length < P → ∃ row' ∈ pre, ∃ e' : Fin n ≃ Fin n,
      row'.blocks = (Ws ++ [B]).map fun A => encode (A.map e'.toEmbedding)) ∧
    (P ≤ Ws.length → ∃ (d : InTree T) (e' : Fin n ≃ Fin n),
      tstate n d.val = (Ws ++ [B]).toFinset.image (Finset.map e'.toEmbedding)) := by
  classical
  have q := List.all_eq_true.mp hall row hrow
  unfold atomicRowQ at q
  rw [Bool.and_eq_true, Bool.and_eq_true] at q
  obtain ⟨⟨hb,hentryall⟩,hkeyeq⟩ := q
  have hlen : row.blocks.length = Ws.length := by rw [hbl, List.length_map]
  have hblocks : ∀ u ∈ row.blocks, u < 2 ^ n := by
    intro u hu
    have hbv := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at hbv
  let B0 := B.map e.toEmbedding
  have hcardB0 : B0.card = B.card := by simp [B0]
  have lin' : ∀ U ∈ row.blocks.map (decode n), (U ∩ B0).card ≤ 1 := by
    intro U hU
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hU
    rw [hbl, List.mem_map] at hu
    obtain ⟨A,hA,rfl⟩ := hu
    rw [decode_encode, ← Finset.map_inter, Finset.card_map]
    have hl := linear A hA
    rw [Finset.inter_comm B A] at hl
    exact hl
  have s3' : 3 ≤ B0.card := by omega
  have sM' : B0.card ≤ M := by omega
  let hm := hitMask n row.blocks (encode B0)
  let z := count (encode B0 &&& atomMask n row.blocks 0)
  have hmdef : hm = hitMask n row.blocks (encode B0) := rfl
  have hzdef : z = count (encode B0 &&& atomMask n row.blocks 0) := rfl
  have hstartB0 : row.blocks = [] → B0.card = M := by
    intro hempty
    have wslen0 : Ws.length = 0 := by
      rw [← hlen, hempty]
      rfl
    have wsempty : Ws = [] := List.length_eq_zero_iff.mp wslen0
    rw [hcardB0]
    exact hstart wsempty
  have horderB0 : ∀ u ∈ row.blocks, B0.card ≤ count u := by
    intro u hu
    rw [hbl, List.mem_map] at hu
    obtain ⟨A,hA,rfl⟩ := hu
    have ho := horderWs A hA
    have hc := count_encode (A.map e.toEmbedding)
    have hmcard : (A.map e.toEmbedding).card = A.card := Finset.card_map _
    omega
  have hvalid : validPattern n M row.blocks hm z = true := by
    have hv := validPattern_of_candidate row.blocks B0 hblocks lin' s3' sM' horderB0 hstartB0
    rwa [← hmdef, ← hzdef] at hv
  have hmbound : hm < 1 <<< (1 <<< row.blocks.length) := by
    have hlt := hitMask_lt n row.blocks (encode B0)
    simpa only [Nat.shiftLeft_eq, one_mul] using hlt
  have hzcardbound : z ≤ B0.card := by
    have hct := count_typeIn B0 row.blocks 0 hblocks
    have hfilter : (B0.filter fun x => incType (row.blocks.map (decode n)) x = 0).card ≤ B0.card :=
      Finset.card_filter_le _ _
    rw [hzdef]
    omega
  have hzlt : z < min n M + 1 := by
    have hb0n : B0.card ≤ n := by
      simpa using Finset.card_le_univ B0
    omega
  have hstructvalid : structuralHit n row.blocks hm = true := by
    simp only [validPattern, Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1.1.1
  have hb0pair : hm.testBit 0 = false ∧ pairwiseHit (1 <<< row.blocks.length) hm = true := by
    unfold structuralHit at hstructvalid
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hstructvalid
    exact ⟨hstructvalid.1.1, hstructvalid.1.2⟩
  have hcand : hm ∈ hitCandidates row.blocks := by
    by_cases hlen4 : row.blocks.length = 4
    · rw [hitCandidates, if_pos hlen4]
      apply pairMasks4_complete hb0pair.1
      · have hmb16 := hmbound
        rw [hlen4] at hmb16
        norm_num [Nat.shiftLeft_eq] at hmb16
        exact hmb16
      · have hp16 := hb0pair.2
        rw [hlen4] at hp16
        exact hp16
    · rw [hitCandidates, if_neg hlen4]
      exact List.mem_range.mpr hmbound
  have hkeyvalid : (hm,z) ∈ allValidKeys n M row.blocks :=
    mem_allValidKeys_of_valid hcand hvalid
  have hkeys : row.entries.map entryKey = allValidKeys n M row.blocks :=
    beq_iff_eq.mp hkeyeq
  rw [← hkeys] at hkeyvalid
  obtain ⟨ae,hae,hkey⟩ := List.mem_map.mp hkeyvalid
  have aehit : ae.hit = hm := congrArg Prod.fst hkey
  have aezero : ae.zero = z := congrArg Prod.snd hkey
  have hentry : atomEntryQ n P pre T row.blocks ae = true :=
    List.all_eq_true.mp hentryall ae hae
  unfold atomEntryQ at hentry
  rw [Bool.and_eq_true] at hentry
  obtain ⟨hcanon,hdstcheck⟩ := hentry
  obtain ⟨hbnd,hcardcanon,hcountcanon⟩ := canonicalSpec_sound hblocks hcanon
  obtain ⟨σ,hmapB0,hfix⟩ := candidate_canonical_perm row.blocks B0 ae.hit ae.zero ae.canon
    hblocks lin' aehit aezero hcanon
  let e' := e.trans σ
  have hmapws : (Ws.map fun A => encode (A.map e'.toEmbedding)) =
      Ws.map fun A => encode (A.map e.toEmbedding) := by
    rw [List.map_eq_map_iff]
    intro A hA
    have hmemEnc : encode (A.map e.toEmbedding) ∈ row.blocks := by
      rw [hbl]
      exact List.mem_map_of_mem hA
    have hmemDec : A.map e.toEmbedding ∈ row.blocks.map (decode n) := by
      refine List.mem_map.mpr ⟨encode (A.map e.toEmbedding), hmemEnc, ?_⟩
      rw [decode_encode]
    have hfixed := hfix (A.map e.toEmbedding) hmemDec
    calc
      encode (A.map e'.toEmbedding) = encode ((A.map e.toEmbedding).map σ.toEmbedding) := by
        congr 1
        rw [Finset.map_map]
        rfl
      _ = encode (A.map e.toEmbedding) := by rw [hfixed]
  have hmapBenc : encode (B.map e'.toEmbedding) = ae.canon := by
    calc
      encode (B.map e'.toEmbedding) = encode ((B.map e.toEmbedding).map σ.toEmbedding) := by
        congr 1
        rw [Finset.map_map]
        rfl
      _ = encode (decode n ae.canon) := by rw [hmapB0]
      _ = ae.canon := encode_decode hbnd
  have hnewlist : row.blocks ++ [ae.canon] =
      (Ws ++ [B]).map fun A => encode (A.map e'.toEmbedding) := by
    rw [hbl, List.map_append, List.map_cons, List.map_nil, hmapws, hmapBenc]
  constructor
  · intro hP
    have hcond : row.blocks.length < P := by omega
    rw [if_pos hcond] at hdstcheck
    cases hget : pre[ae.dst]? with
    | none =>
      rw [hget] at hdstcheck
      simp at hdstcheck
    | some dst =>
      rw [hget] at hdstcheck
      have hdstmem : dst ∈ pre := List.mem_of_getElem? hget
      refine ⟨dst,hdstmem,e', ?_⟩
      have hbeq := beq_iff_eq.mp hdstcheck
      rw [hbeq, hnewlist]
  · intro hP
    have hcond : ¬ row.blocks.length < P := by omega
    rw [if_neg hcond] at hdstcheck
    cases hget : T.get ae.dst with
    | none =>
      rw [hget] at hdstcheck
      simp at hdstcheck
    | some dst =>
      rw [hget] at hdstcheck
      refine ⟨⟨dst,ae.dst,hget⟩,e', ?_⟩
      have hbeq := beq_iff_eq.mp hdstcheck
      rw [tstate, hbeq, hnewlist]
      ext X
      simp only [tstate, Finset.mem_image, List.mem_toFinset, List.mem_map, List.mem_append,
        List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · rintro ⟨m,⟨A,hA,rfl⟩,rfl⟩
        exact ⟨A,hA,(decode_encode _).symm⟩
      · rintro ⟨A,hA,rfl⟩
        exact ⟨encode (A.map e'.toEmbedding),⟨A,hA,rfl⟩,decode_encode _⟩


theorem take_succ_eq {α : Type*} (ws : List α) (k : ℕ) (hk : k < ws.length) :
    ws.take k ++ [ws[k]] = ws.take (k+1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl


theorem atomic_chain {n M P : ℕ} {pre : List ARow} {T : Tree}
    (hall : pre.all (atomicRowQ n M P pre T) = true)
    (row0 : ARow) (hrow0 : row0 ∈ pre) (hrow0empty : row0.blocks = [])
    (hP : 1 ≤ P)
    (b : Finset (Fin n)) (hbM : b.card = M) (hM : 3 ≤ M)
    (ws : List (Finset (Fin n))) (hlen : ws.length = P)
    (size : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M)
    (order : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, ws[k].card ≤ U.card)
    (linear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, (ws[k] ∩ U).card ≤ 1) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      tstate n d.val = (b :: ws).toFinset.image (Finset.map e.toEmbedding) := by
  have step0 := atomic_pre_step hall row0 hrow0 [] (Equiv.refl (Fin n)) (by simpa [hrow0empty])
    b (by omega) (by omega) (by intro U hU; simp at hU) (by intro U hU; simp at hU) (by intro _; exact hbM)
  have base0 := step0.1 (by simp; omega)
  have claim : ∀ k, k < P → ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      row.blocks = (b :: ws.take k).map fun A => encode (A.map e.toEmbedding) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact base0
    | succ k ih =>
      intro hk
      obtain ⟨row,hrow,e,hbl⟩ := ih (by omega)
      have hk' : k < ws.length := by omega
      have hs := size ws[k] (List.getElem_mem hk')
      have hlin := linear k hk'
      have st := atomic_pre_step hall row hrow (b :: ws.take k) e hbl ws[k] hs.1 hs.2 hlin
        (order k hk') (by intro h; simp at h)
      have hlt : (b :: ws.take k).length < P := by
        simp
        omega
      obtain ⟨row',hrow',e',hb'⟩ := st.1 hlt
      refine ⟨row',hrow',e', ?_⟩
      rw [hb', List.cons_append]
      rw [take_succ_eq ws k hk']
  obtain ⟨row,hrow,e,hbl⟩ := claim (P-1) (by omega)
  have hk' : P - 1 < ws.length := by omega
  have hs := size ws[P-1] (List.getElem_mem hk')
  have st := atomic_pre_step hall row hrow (b :: ws.take (P-1)) e hbl ws[P-1] hs.1 hs.2
    (linear (P-1) hk') (order (P-1) hk') (by intro h; simp at h)
  have hge : P ≤ (b :: ws.take (P-1)).length := by
    simp
    omega
  obtain ⟨d,e',hd⟩ := st.2 hge
  refine ⟨d,e', ?_⟩
  rw [hd, List.cons_append, take_succ_eq ws (P-1) hk',
    show P - 1 + 1 = ws.length by omega, List.take_length]


theorem witness_list_of_card_four {α : Type*} [DecidableEq α] {F : Finset α} {b : α}
    (hcard : F.card = 4) (hb : b ∈ F) :
    ∃ ws : List α, ws.length = 3 ∧ (b :: ws).Nodup ∧
      (∀ x ∈ ws, x ∈ F) ∧ (b :: ws).toFinset = F := by
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := Finset.card_eq_four.mp hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · refine ⟨[y,z,w], by simp, ?_, ?_, ?_⟩
    · simp [hxy, hxz, hxw, hyz, hyw, hzw]
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl <;> simp
    · ext a
      simp <;> try tauto
  · refine ⟨[x,z,w], by simp, ?_, ?_, ?_⟩
    · simp [hxy.symm, hxz, hxw, hyz, hyw, hzw]
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl <;> simp
    · ext a
      simp <;> try tauto
  · refine ⟨[x,y,w], by simp, ?_, ?_, ?_⟩
    · simp [hxz.symm, hyz.symm, hxy, hxw, hyw, hzw]
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl <;> simp
    · ext a
      simp <;> try tauto
  · refine ⟨[x,y,z], by simp, ?_, ?_, ?_⟩
    · simp [hxw.symm, hyw.symm, hzw.symm, hxy, hxz, hyz]
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl <;> simp
    · ext a
      simp <;> try tauto


theorem not_mem_take {α : Type*} {ws : List α} (nd : ws.Nodup) (k : ℕ) (hk : k < ws.length) :
    ws[k] ∉ ws.take k := by
  intro h
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at he
  have hi' : i < k := by simp at hi; omega
  have := (nd.getElem_inj_iff (i := i) (j := k) (hi := by omega) (hj := hk)).mp he
  omega

theorem sorted_order_step {n : ℕ} {ws : List (Finset (Fin n))} {b : Finset (Fin n)}
    (hsort : ws.Pairwise fun a b => b.card ≤ a.card)
    (hbmax : ∀ x ∈ ws, x.card ≤ b.card)
    (k : ℕ) (hk : k < ws.length) :
    ∀ U ∈ b :: ws.take k, ws[k].card ≤ U.card := by
  intro U hU
  rcases List.mem_cons.mp hU with rfl | hUtake
  · exact hbmax ws[k] (List.getElem_mem hk)
  · obtain ⟨i,hi,hieq⟩ := List.mem_iff_getElem.mp hUtake
    have hiws : i < ws.length := by
      have : i < (ws.take k).length := hi
      rw [List.length_take] at this
      omega
    have hrel := (List.pairwise_iff_getElem.mp hsort) i k hiws hk (by
      have : i < (ws.take k).length := hi
      rw [List.length_take] at this
      omega)
    have hui : (ws.take k)[i] = ws[i] := List.getElem_take
    rw [← hieq, hui]
    exact hrel

theorem atomic_reach_exact4 {n M : ℕ} (pre : List ARow) (T : Tree)
    (row0 : ARow) (hrow0 : row0 ∈ pre) (hrow0empty : row0.blocks = [])
    (hM : 3 ≤ M)
    (chkpre : pre.all (atomicRowQ n M 3 pre T) = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlinear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hlarge : (L.filter fun a => 3 ≤ a.card).card = 4)
    (hbL : b ∈ L) (hbM : b.card = M)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      tstate n d.val = (L.filter fun a => 3 ≤ a.card).image (Finset.map e.toEmbedding) := by
  classical
  let F := L.filter fun a => 3 ≤ a.card
  have hbF : b ∈ F := Finset.mem_filter.mpr ⟨hbL, by omega⟩
  obtain ⟨ws0,hlen0,wsnd0,wsF0,wsEq0⟩ := witness_list_of_card_four hlarge hbF
  let r : Finset (Fin n) → Finset (Fin n) → Prop := fun a b => b.card ≤ a.card
  let ws := ws0.insertionSort r
  haveI : Std.Total r := ⟨fun a b => le_total (b.card : ℕ) a.card⟩
  haveI : IsTrans (Finset (Fin n)) r := ⟨fun a b c hab hbc => le_trans hbc hab⟩
  have hperm : List.Perm ws ws0 := by
    dsimp [ws]
    exact List.perm_insertionSort r ws0
  have hlen : ws.length = 3 := by
    dsimp [ws]
    rw [List.length_insertionSort, hlen0]
  have wsnd : (b :: ws).Nodup := by
    have hb0 : b ∉ ws0 := (List.nodup_cons.mp wsnd0).1
    have hw0 : ws0.Nodup := (List.nodup_cons.mp wsnd0).2
    have hbn : b ∉ ws := by
      intro hbw
      exact hb0 ((List.mem_insertionSort r).mp hbw)
    have hwn : ws.Nodup := hperm.nodup_iff.mpr hw0
    exact List.nodup_cons.mpr ⟨hbn,hwn⟩
  have wsF : ∀ x ∈ ws, x ∈ F := by
    intro x hx
    exact wsF0 x ((List.mem_insertionSort r).mp hx)
  have wsEq : (b :: ws).toFinset = F := by
    have hp : List.Perm (b :: ws) (b :: ws0) := hperm.cons b
    rw [List.toFinset_eq_of_perm _ _ hp, wsEq0]
  have wsH : ∀ B ∈ ws, B ∈ L := by
    intro B hB
    exact (Finset.mem_filter.mp (wsF B hB)).1
  have ws3 : ∀ B ∈ ws, 3 ≤ B.card := by
    intro B hB
    exact (Finset.mem_filter.mp (wsF B hB)).2
  have wsize : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M := by
    intro B hB
    have hbig := ws3 B hB
    have hle := hbmax B (wsH B hB) hbig
    omega
  have hsorted : ws.Pairwise r := by
    dsimp [ws]
    exact List.pairwise_insertionSort r ws0
  have wmax : ∀ x ∈ ws, x.card ≤ b.card := by
    intro x hx
    exact hbmax x (wsH x hx) (ws3 x hx)
  have worder : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, ws[k].card ≤ U.card :=
    sorted_order_step hsorted wmax
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have wlinear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k,
      (ws[k] ∩ U).card ≤ 1 := by
    intro k hk U hU
    have mk := List.getElem_mem hk
    rcases List.mem_cons.mp hU with rfl | hU
    · exact hlinear _ (wsH _ mk) _ hbL (fun h => bnot (h ▸ mk))
    · exact hlinear _ (wsH _ mk) _ (wsH _ (List.mem_of_mem_take hU))
        (fun h => not_mem_take wnd k hk (h ▸ hU))
  have base := atomic_chain chkpre row0 hrow0 hrow0empty (by norm_num) b hbM hM ws hlen wsize worder wlinear
  rwa [wsEq] at base


theorem atomic_reach_exactK {n M : ℕ} (K : ℕ) (pre : List ARow) (T : Tree)
    (row0 : ARow) (hrow0 : row0 ∈ pre) (hrow0empty : row0.blocks = [])
    (hK : 2 ≤ K) (hM : 3 ≤ M)
    (chkpre : pre.all (atomicRowQ n M (K - 1) pre T) = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlinear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hlarge : (L.filter fun a => 3 ≤ a.card).card = K)
    (hbL : b ∈ L) (hbM : b.card = M)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      tstate n d.val = (L.filter fun a => 3 ≤ a.card).image (Finset.map e.toEmbedding) := by
  classical
  let F := L.filter fun a => 3 ≤ a.card
  have hbF : b ∈ F := Finset.mem_filter.mpr ⟨hbL, by omega⟩
  let ws0 := (F.erase b).toList
  let r : Finset (Fin n) → Finset (Fin n) → Prop := fun a b => b.card ≤ a.card
  let ws := ws0.insertionSort r
  haveI : Std.Total r := ⟨fun a b => le_total (b.card : ℕ) a.card⟩
  haveI : IsTrans (Finset (Fin n)) r := ⟨fun a b c hab hbc => le_trans hbc hab⟩
  have hperm : List.Perm ws ws0 := by
    dsimp [ws]
    exact List.perm_insertionSort r ws0
  have hlen0 : ws0.length = K - 1 := by
    dsimp [ws0]
    rw [Finset.length_toList, Finset.card_erase_of_mem hbF, hlarge]
  have hlen : ws.length = K - 1 := by
    dsimp [ws]
    rw [List.length_insertionSort, hlen0]
  have wsnd : (b :: ws).Nodup := by
    have hb0 : b ∉ ws0 := by
      intro hbw
      dsimp [ws0] at hbw
      rw [Finset.mem_toList, Finset.mem_erase] at hbw
      exact hbw.1 rfl
    have hw0 : ws0.Nodup := by
      dsimp [ws0]
      exact Finset.nodup_toList _
    have hbn : b ∉ ws := by
      intro hbw
      exact hb0 ((List.mem_insertionSort r).mp hbw)
    have hwn : ws.Nodup := hperm.nodup_iff.mpr hw0
    exact List.nodup_cons.mpr ⟨hbn,hwn⟩
  have wsF : ∀ x ∈ ws, x ∈ F := by
    intro x hx
    have hx0 : x ∈ ws0 := (List.mem_insertionSort r).mp hx
    dsimp [ws0] at hx0
    rw [Finset.mem_toList, Finset.mem_erase] at hx0
    exact hx0.2
  have wsEq : (b :: ws).toFinset = F := by
    have hp : List.Perm (b :: ws) (b :: ws0) := hperm.cons b
    rw [List.toFinset_eq_of_perm _ _ hp]
    ext x
    simp only [List.mem_toFinset, List.mem_cons]
    constructor
    · rintro (rfl | hx)
      · exact hbF
      · dsimp [ws0] at hx
        rw [Finset.mem_toList, Finset.mem_erase] at hx
        exact hx.2
    · intro hx
      by_cases h : x = b
      · exact Or.inl h
      · refine Or.inr ?_
        dsimp [ws0]
        rw [Finset.mem_toList, Finset.mem_erase]
        exact ⟨h,hx⟩
  have wsH : ∀ B ∈ ws, B ∈ L := by
    intro B hB
    exact (Finset.mem_filter.mp (wsF B hB)).1
  have ws3 : ∀ B ∈ ws, 3 ≤ B.card := by
    intro B hB
    exact (Finset.mem_filter.mp (wsF B hB)).2
  have wsize : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M := by
    intro B hB
    have hbig := ws3 B hB
    have hle := hbmax B (wsH B hB) hbig
    omega
  have hsorted : ws.Pairwise r := by
    dsimp [ws]
    exact List.pairwise_insertionSort r ws0
  have wmax : ∀ x ∈ ws, x.card ≤ b.card := by
    intro x hx
    exact hbmax x (wsH x hx) (ws3 x hx)
  have worder : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, ws[k].card ≤ U.card :=
    sorted_order_step hsorted wmax
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have wlinear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k,
      (ws[k] ∩ U).card ≤ 1 := by
    intro k hk U hU
    have mk := List.getElem_mem hk
    rcases List.mem_cons.mp hU with rfl | hU
    · exact hlinear _ (wsH _ mk) _ hbL (fun h => bnot (h ▸ mk))
    · exact hlinear _ (wsH _ mk) _ (wsH _ (List.mem_of_mem_take hU))
        (fun h => not_mem_take wnd k hk (h ▸ hU))
  have base := atomic_chain chkpre row0 hrow0 hrow0empty (by omega) b hbM hM ws hlen wsize worder wlinear
  rwa [wsEq] at base

def eligible {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

def bounded (n : ℕ) (row : TRow) : Bool := row.blocks.all (· < 2^n)


theorem row_colored_groups {n : Nat} (hn : 0 < n) (blocks : List Nat) (groups : List (List Nat))
    (hb : blocks.all (· < 2^n) = true) (hc : colorOK n blocks groups = true) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B, eligible (blocks.toFinset.image (decode n)) A →
      eligible (blocks.toFinset.image (decode n)) B → A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨size,clean⟩,hbl⟩,pairs⟩ := hc
  have bound : ∀ u ∈ blocks, u < 2^n := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hb
  have covered (A : Finset (Fin n)) (hA : eligible (blocks.toFinset.image (decode n)) A) :
      ∃ g ∈ groups, encode A ∈ g := by
    have casted : (groups.any fun g => g.contains (encode A)) = true := by
      rcases hA with big | ⟨hpair,linear⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp big
        have inList := List.mem_toFinset.mp hu
        rw [encode_decode (bound u inList)]
        exact hbl u inList
      · obtain ⟨i,j,lt,eq⟩ := (pair_mask_iff A).mp hpair
        have fit : fits blocks (encode A) = true := by
          simp only [fits,clear_zero_test,List.all_eq_true,decide_eq_true_eq]
          intro u hu
          have member : decode n u ∈ blocks.toFinset.image (decode n) :=
            mem_image_of_mem _ (List.mem_toFinset.mpr hu)
          have cap := linear _ member
          rw [← count_encode, encode_inter, encode_decode (bound u hu)] at cap
          exact cap
        have checked := pairs j.val (List.mem_range.mpr j.isLt) i.val (List.mem_range.mpr lt)
        rw [← eq] at checked
        simp only [Bool.or_eq_true,Bool.not_eq_true'] at checked
        exact checked.resolve_left (by rw [fit]; decide)
    obtain ⟨g,hg,hmem⟩ := List.any_eq_true.mp casted
    exact ⟨g,hg,List.contains_iff_mem.mp hmem⟩
  let c (A : Finset (Fin n)) : Fin n :=
    if h : eligible (blocks.toFinset.image (decode n)) A then
      ⟨groups.idxOf (Classical.choose (covered A h)),
        lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (Classical.choose_spec (covered A h)).1) size⟩
    else ⟨0,hn⟩
  refine ⟨c,?_⟩
  intro A B hA hB ne meet
  simp only [c,dif_pos hA,dif_pos hB]
  intro heq
  have idx : groups.idxOf (Classical.choose (covered A hA)) = groups.idxOf (Classical.choose (covered B hB)) :=
    congrArg Fin.val heq
  have specA := Classical.choose_spec (covered A hA)
  have specB := Classical.choose_spec (covered B hB)
  have same : Classical.choose (covered A hA) = Classical.choose (covered B hB) := by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specA.1),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specB.1)]
    simp only [idx]
  have pair := clean _ specA.1 _ specA.2 _ (same ▸ specB.2)
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at pair
  exact pair.elim (fun h => ne (encode_injective h)) ((inter_nonzero_iff A B).mpr meet)

theorem color_of_reached {n : Nat} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (reached : ∃ (i : ι) (e : Fin n ≃ Fin n),
      states i = (H.filter (fun A => 3 ≤ A.card)).image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨i,e,hi⟩ := reached
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)








theorem pairMask_bit {i j v : ℕ} :
    (((1 <<< i) ||| (1 <<< j)).testBit v = true) ↔ v = i ∨ v = j := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
    Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h; rcases h with h|h <;> omega
  · intro h; rcases h with h|h <;> omega

theorem mod_add_cancel_left {n x y z : ℕ} (hy : y < n) (hz : z < n)
    (h : (x + y) % n = (x + z) % n) : y = z := by
  have hmod : x + y ≡ x + z [MOD n] := h
  have yz : y ≡ z [MOD n] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) hmod
  exact Nat.ModEq.eq_of_lt_of_lt yz hy hz

theorem mod_add_cancel_right {n x y z : ℕ} (hy : y < n) (hz : z < n)
    (h : (y + x) % n = (z + x) % n) : y = z := by
  have hmod : y + x ≡ z + x [MOD n] := h
  have yz : y ≡ z [MOD n] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl x) hmod
  exact Nat.ModEq.eq_of_lt_of_lt yz hy hz

theorem pairMasks_same_or_disjoint_mod {n i j x y : ℕ}
    (hij : i < j) (hjn : j < n) (hxy : x < y) (hyn : y < n)
    (hsum : (i + j) % n = (x + y) % n) :
    (1 <<< i) ||| (1 <<< j) = (1 <<< x) ||| (1 <<< y) ∨
    (((1 <<< i) ||| (1 <<< j)) &&& ((1 <<< x) ||| (1 <<< y))) = 0 := by
  by_cases hdis : (((1 <<< i) ||| (1 <<< j)) &&& ((1 <<< x) ||| (1 <<< y))) = 0
  · exact Or.inr hdis
  · left
    obtain ⟨v,hv⟩ := exists_testBit_of_ne_zero hdis
    rw [Nat.testBit_and, Bool.and_eq_true] at hv
    have hv1 := pairMask_bit.mp hv.1
    have hv2 := pairMask_bit.mp hv.2
    have hin : i < n := by omega
    have hxn : x < n := by omega
    rcases hv1 with hvi | hvj <;> rcases hv2 with hvx | hvy
    · subst v; subst x
      have hyq : j = y := mod_add_cancel_left hjn hyn hsum
      subst y
      rfl
    · subst v; subst y
      have hsum' : (i + j) % n = (i + x) % n := by
        simpa [Nat.add_comm] using hsum
      have hq : j = x := mod_add_cancel_left hjn hxn hsum'
      omega
    · subst v; subst x
      have hsum' : (j + i) % n = (j + y) % n := by
        simpa [Nat.add_comm] using hsum
      have hq : i = y := mod_add_cancel_left hin hyn hsum'
      omega
    · subst v; subst y
      have hq : i = x := mod_add_cancel_right hin hxn hsum
      subst x
      rfl

theorem mod_inverse_endpoint {n c x y : ℕ} (hn : 0 < n) (hc : c < n) (hx : x < n) (hy : y < n)
    (h : (x + y) % n = c) :
    (c + n - x) % n = y := by
  let z := (c + n - x) % n
  have hzlt : z < n := Nat.mod_lt _ hn
  have hzmod : (x + z) % n = c := by
    by_cases hxle : x ≤ c
    · have hzval : z = c - x := by
        dsimp [z]
        have hrw : c + n - x = n + (c - x) := by
          rw [Nat.add_comm c n]
          exact Nat.add_sub_assoc hxle n
        rw [hrw, Nat.add_mod_left, Nat.mod_eq_of_lt]
        omega
      have hsum : x + z = c := by omega
      rw [hsum, Nat.mod_eq_of_lt hc]
    · have hxgt : c < x := by omega
      have hzval : z = c + n - x := by
        dsimp [z]
        apply Nat.mod_eq_of_lt
        omega
      have hsum : x + z = c + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  have hjoin : (x + y) % n = (x + z) % n := by rw [h, hzmod]
  exact (mod_add_cancel_left hy hzlt hjoin).symm

theorem ovLookupMask_mem_nonnone {ov : List (ℕ × ℕ × ℕ)} {e : ℕ × ℕ × ℕ}
    (he : e ∈ ov) : ovLookupMask ov (ovMask e) ≠ none := by
  induction ov with
  | nil => contradiction
  | cons f fs ih =>
    simp only [ovLookupMask]
    rcases List.mem_cons.mp he with rfl | hf
    · simp
    · by_cases hm : ovMask f = ovMask e
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        exact ih hf

theorem zipIdx_mem_inj {α : Type} {xs : List α} {bp bq : α × ℕ}
    (hp : bp ∈ xs.zipIdx) (hq : bq ∈ xs.zipIdx) (h : bp.2 = bq.2) : bp = bq := by
  have hp' := List.mem_zipIdx hp
  have hq' := List.mem_zipIdx hq
  apply Prod.ext
  · rw [hp'.2.2, hq'.2.2]
    simp [h]
  · exact h

theorem mem_largeElems {a c packed : ℕ} {blocks : List ℕ} :
    a ∈ largeElems blocks packed c ↔
      ∃ bp ∈ blocks.zipIdx, bp.1 = a ∧ pos packed bp.2 = c := by
  simp [largeElems, List.mem_filterMap]

theorem mem_ovElems {a c : ℕ} {ov : List (ℕ × ℕ × ℕ)} :
    a ∈ ovElems ov c ↔ ∃ e ∈ ov, ovMask e = a ∧ e.2.2 = c := by
  simp [ovElems, List.mem_filterMap]

theorem mem_pairIndices {i j n : ℕ} :
    (i, j) ∈ pairIndices n ↔ i < j ∧ j < n := by
  simp only [pairIndices, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j',hj,i',hi,h⟩
    cases h
    omega
  · intro h
    exact ⟨j,h.2,i,h.1,rfl⟩

theorem mem_modPairs {p c n : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)} :
    p ∈ modPairs n blocks ov c ↔
      ∃ i j, i < j ∧ j < n ∧ p = (1 <<< i) ||| (1 <<< j) ∧
        fits blocks p = true ∧ ovLookupMask ov p = none ∧ (i + j) % n = c := by
  constructor
  · intro hp
    simp only [modPairs, List.mem_filterMap] at hp
    obtain ⟨ij,hij,hout⟩ := hp
    by_cases hcond : (fits blocks ((1 <<< ij.1) ||| (1 <<< ij.2)) &&
      decide (ovLookupMask ov ((1 <<< ij.1) ||| (1 <<< ij.2)) = none) &&
      decide ((ij.1 + ij.2) % n = c)) = true
    · simp [hcond] at hout
      subst p
      obtain ⟨hijl,hjn⟩ := mem_pairIndices.mp hij
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨ij.1,ij.2,hijl,hjn,rfl,hcond.1.1,hcond.1.2,hcond.2⟩
    · simp [hcond] at hout
  · intro hp
    obtain ⟨i,j,hij,hjn,hp,hfit,hnone,hsum⟩ := hp
    simp only [modPairs, List.mem_filterMap]
    refine ⟨(i,j),mem_pairIndices.mpr ⟨hij,hjn⟩,?_⟩
    subst p
    have hcond : (fits blocks ((1 <<< i) ||| (1 <<< j)) &&
      decide (ovLookupMask ov ((1 <<< i) ||| (1 <<< j)) = none) &&
      decide ((i + j) % n = c)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hfit,hnone⟩,hsum⟩
    simp [hcond]

theorem mem_groupMod {a c n packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)} :
    a ∈ groupMod n blocks packed ov c ↔
      a ∈ largeElems blocks packed c ∨ a ∈ ovElems ov c ∨ a ∈ modPairs n blocks ov c := by
  simp [groupMod, List.mem_append]


theorem largeColorsCert_sound {n packed : ℕ} {blocks : List ℕ}
    (h : largeColorsCert n blocks packed = true) :
    ∀ bp ∈ blocks.zipIdx, pos packed bp.2 < n := by
  simp only [largeColorsCert, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem largeCert_sound {blocks : List ℕ} {packed : ℕ}
    (h : largeCert blocks packed = true) :
    ∀ bp ∈ blocks.zipIdx, ∀ bq ∈ blocks.zipIdx,
      bp.2 = bq.2 ∨ (bp.1 &&& bq.1) = 0 ∨ pos packed bp.2 ≠ pos packed bq.2 := by
  simp only [largeCert, allPairsBool, List.all_eq_true] at h
  intro bp hbp bq hbq
  have z := h bp hbp bq hbq
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at z
  tauto

theorem ovBasicCert_sound {n : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : ovBasicCert n blocks ov = true) :
    ∀ e ∈ ov, e.1 < e.2.1 ∧ e.2.1 < n ∧ e.2.2 < n ∧ fits blocks (ovMask e) = true := by
  simp only [ovBasicCert, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro e he
  have z := h e he
  tauto

theorem ovLargeCert_sound {packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : ovLargeCert blocks packed ov = true) :
    ∀ e ∈ ov, ∀ bp ∈ blocks.zipIdx,
      bp.1.testBit e.1 = true ∨ bp.1.testBit e.2.1 = true →
      pos packed bp.2 ≠ e.2.2 := by
  simp only [ovLargeCert, List.all_eq_true] at h
  intro e he bp hbp hor
  have z := h e he bp hbp
  have hb : (bp.1.testBit e.1 || bp.1.testBit e.2.1) = true := by
    simp only [Bool.or_eq_true]
    exact hor
  simp only [hb, ↓reduceIte, bne_iff_ne] at z
  exact z

theorem ovPairCert_sound {ov : List (ℕ × ℕ × ℕ)}
    (h : ovPairCert ov = true) :
    ∀ e ∈ ov, ∀ f ∈ ov,
      (ovMask e = ovMask f → e.2.2 = f.2.2) ∧
      (ovMask e ≠ ovMask f → ((ovMask e &&& ovMask f) = 0 ∨ e.2.2 ≠ f.2.2)) := by
  simp only [ovPairCert, allPairsBool, List.all_eq_true] at h
  intro e he f hf
  have z := h e he f hf
  by_cases hm : ovMask e = ovMask f
  · simp only [hm, ↓reduceIte, decide_eq_true_eq] at z
    exact ⟨fun _ => z, fun hne => False.elim (hne hm)⟩
  · simp only [hm, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at z
    exact ⟨fun heq => False.elim (hm heq), fun _ => by tauto⟩

theorem large_pair_same_color_disjoint {blocks : List ℕ} {packed c : ℕ}
    (hcert : largeCert blocks packed = true)
    {bp bq : ℕ × ℕ} (hp : bp ∈ blocks.zipIdx) (hq : bq ∈ blocks.zipIdx)
    (hcp : pos packed bp.2 = c) (hcq : pos packed bq.2 = c) :
    bp.1 = bq.1 ∨ (bp.1 &&& bq.1) = 0 := by
  have z := largeCert_sound hcert bp hp bq hq
  rcases z with hi | hd | hc
  · left
    have hpair := zipIdx_mem_inj hp hq hi
    cases hpair
    rfl
  · exact Or.inr hd
  · exfalso
    exact hc (hcp.trans hcq.symm)

theorem ov_pair_same_color_same_or_disjoint {ov : List (ℕ × ℕ × ℕ)} {c : ℕ}
    (hcert : ovPairCert ov = true)
    {e f : ℕ × ℕ × ℕ} (he : e ∈ ov) (hf : f ∈ ov)
    (hec : e.2.2 = c) (hfc : f.2.2 = c) :
    ovMask e = ovMask f ∨ (ovMask e &&& ovMask f) = 0 := by
  obtain ⟨hsame,hdiff⟩ := ovPairCert_sound hcert e he f hf
  by_cases hm : ovMask e = ovMask f
  · exact Or.inl hm
  · obtain hd | hc := hdiff hm
    · exact Or.inr hd
    · exfalso
      exact hc (hec.trans hfc.symm)

theorem large_ov_disjoint {blocks : List ℕ} {packed c : ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hcert : ovLargeCert blocks packed ov = true)
    {bp : ℕ × ℕ} (hp : bp ∈ blocks.zipIdx) (hcp : pos packed bp.2 = c)
    {e : ℕ × ℕ × ℕ} (he : e ∈ ov) (hec : e.2.2 = c) :
    (bp.1 &&& ovMask e) = 0 := by
  by_contra hne
  obtain ⟨v,hv⟩ := exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hv
  have hvov : v = e.1 ∨ v = e.2.1 := by
    have z := pairMask_bit.mp hv.2
    simpa [ovMask] using z
  have hbad := ovLargeCert_sound hcert e he bp hp (by
    rcases hvov with rfl | rfl
    · exact Or.inl hv.1
    · exact Or.inr hv.1)
  exact hbad (hcp.trans hec.symm)


theorem noLargeModCert_sound {n packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : noLargeModCert n blocks packed ov = true) :
    ∀ bp ∈ blocks.zipIdx, ∀ x < n,
      bp.1.testBit x = true →
      (pos packed bp.2 + n - x) % n ≠ x →
      fits blocks ((1 <<< x) ||| (1 <<< ((pos packed bp.2 + n - x) % n))) = true →
      ovLookupMask ov ((1 <<< x) ||| (1 <<< ((pos packed bp.2 + n - x) % n))) ≠ none := by
  simp only [noLargeModCert, List.all_eq_true, List.mem_range] at h
  intro bp hbp x hx hbit hze hfit
  have z := h bp hbp x hx
  simp only [Bool.or_eq_true, Bool.not_eq_true, Bool.eq_false_iff, decide_eq_true_eq] at z
  rcases z with z | ho
  · rcases z with z | hf
    · rcases z with hb | hz
      · simp [hbit] at hb
      · contradiction
    · simp [hfit] at hf
  · exact ho

theorem ovEndpointCert_sound {n c x y : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : ovEndpointCert n blocks ov x y c = true) :
    (c + n - x) % n ≠ x →
    (c + n - x) % n ≠ y →
    fits blocks ((1 <<< x) ||| (1 <<< ((c + n - x) % n))) = true →
    ovLookupMask ov ((1 <<< x) ||| (1 <<< ((c + n - x) % n))) ≠ none := by
  intro hzx hzy hfit
  simp only [ovEndpointCert, Bool.or_eq_true, Bool.not_eq_true, Bool.eq_false_iff,
    decide_eq_true_eq] at h
  rcases h with h | ho
  · rcases h with h | hf
    · rcases h with hz | hz
      · contradiction
      · contradiction
    · simp [hfit] at hf
  · exact ho

theorem noOvModCert_sound {n : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : noOvModCert n blocks ov = true) :
    ∀ e ∈ ov,
      ovEndpointCert n blocks ov e.1 e.2.1 e.2.2 = true ∧
      ovEndpointCert n blocks ov e.2.1 e.1 e.2.2 = true := by
  simp only [noOvModCert, List.all_eq_true, Bool.and_eq_true] at h
  exact h


theorem mod_pair_same_or_disjoint {n c i j x y : ℕ}
    (hij : i < j) (hjn : j < n) (hxy : x < y) (hyn : y < n)
    (hs1 : (i + j) % n = c) (hs2 : (x + y) % n = c) :
    (1 <<< i) ||| (1 <<< j) = (1 <<< x) ||| (1 <<< y) ∨
    (((1 <<< i) ||| (1 <<< j)) &&& ((1 <<< x) ||| (1 <<< y))) = 0 := by
  exact pairMasks_same_or_disjoint_mod hij hjn hxy hyn (hs1.trans hs2.symm)

theorem large_mod_disjoint {n c i j packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hcn : c < n) (hcert : noLargeModCert n blocks packed ov = true)
    {bp : ℕ × ℕ} (hp : bp ∈ blocks.zipIdx) (hcp : pos packed bp.2 = c)
    (hij : i < j) (hjn : j < n)
    (hfit : fits blocks ((1 <<< i) ||| (1 <<< j)) = true)
    (hnone : ovLookupMask ov ((1 <<< i) ||| (1 <<< j)) = none)
    (hsum : (i + j) % n = c) :
    (bp.1 &&& ((1 <<< i) ||| (1 <<< j))) = 0 := by
  have hn : 0 < n := by omega
  have hin : i < n := by omega
  by_contra hne
  obtain ⟨v,hv⟩ := exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hv
  have hvp : v = i ∨ v = j := pairMask_bit.mp hv.2
  rcases hvp with hvi | hvj
  · subst v
    have hz : (c + n - i) % n = j :=
      mod_inverse_endpoint hn hcn hin hjn hsum
    have hneqi : (pos packed bp.2 + n - i) % n ≠ i := by
      rw [hcp, hz]
      omega
    have hfitz : fits blocks ((1 <<< i) ||| (1 <<< ((pos packed bp.2 + n - i) % n))) = true := by
      rw [hcp, hz]
      exact hfit
    have hbad := noLargeModCert_sound hcert bp hp i hin hv.1 hneqi hfitz
    have hnonez : ovLookupMask ov ((1 <<< i) ||| (1 <<< ((pos packed bp.2 + n - i) % n))) = none := by
      rw [hcp, hz]
      exact hnone
    exact hbad hnonez
  · subst v
    have hsum' : (j + i) % n = c := by
      simpa [Nat.add_comm] using hsum
    have hz : (c + n - j) % n = i :=
      mod_inverse_endpoint hn hcn hjn hin hsum'
    have hneqj : (pos packed bp.2 + n - j) % n ≠ j := by
      rw [hcp, hz]
      omega
    have hfitz : fits blocks ((1 <<< j) ||| (1 <<< ((pos packed bp.2 + n - j) % n))) = true := by
      rw [hcp, hz, Nat.or_comm]
      exact hfit
    have hbad := noLargeModCert_sound hcert bp hp j hjn hv.1 hneqj hfitz
    have hnonez : ovLookupMask ov ((1 <<< j) ||| (1 <<< ((pos packed bp.2 + n - j) % n))) = none := by
      rw [hcp, hz, Nat.or_comm]
      exact hnone
    exact hbad hnonez

theorem ov_mod_endpoint_false {n c a b w : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hcn : c < n)
    (hep : ovEndpointCert n blocks ov a b c = true)
    (ha : a < n) (hw : w < n) (haw : a ≠ w)
    (hsum : (a + w) % n = c)
    (hfit : fits blocks ((1 <<< a) ||| (1 <<< w)) = true)
    (hnone : ovLookupMask ov ((1 <<< a) ||| (1 <<< w)) = none)
    (hself : ovLookupMask ov ((1 <<< a) ||| (1 <<< b)) ≠ none) : False := by
  have hn : 0 < n := by omega
  have hz : (c + n - a) % n = w :=
    mod_inverse_endpoint hn hcn ha hw hsum
  have hza : (c + n - a) % n ≠ a := by omega
  have hfitz : fits blocks ((1 <<< a) ||| (1 <<< ((c + n - a) % n))) = true := by
    rw [hz]
    exact hfit
  have hnonez : ovLookupMask ov ((1 <<< a) ||| (1 <<< ((c + n - a) % n))) = none := by
    rw [hz]
    exact hnone
  by_cases hzb : (c + n - a) % n = b
  · subst b
    exact hself hnonez
  · have hbad := ovEndpointCert_sound hep hza hzb hfitz
    exact hbad hnonez

theorem ov_mod_disjoint {n c i j : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hcn : c < n) (hcert : noOvModCert n blocks ov = true)
    {e : ℕ × ℕ × ℕ} (he : e ∈ ov) (hec : e.2.2 = c)
    (hx : e.1 < n) (hy : e.2.1 < n)
    (hij : i < j) (hjn : j < n)
    (hfit : fits blocks ((1 <<< i) ||| (1 <<< j)) = true)
    (hnone : ovLookupMask ov ((1 <<< i) ||| (1 <<< j)) = none)
    (hsum : (i + j) % n = c) :
    (ovMask e &&& ((1 <<< i) ||| (1 <<< j))) = 0 := by
  have hin : i < n := by omega
  obtain ⟨hep1,hep2⟩ := noOvModCert_sound hcert e he
  rw [hec] at hep1 hep2
  have hself0 := ovLookupMask_mem_nonnone he
  have hselfxy : ovLookupMask ov ((1 <<< e.1) ||| (1 <<< e.2.1)) ≠ none := by
    simpa [ovMask] using hself0
  have hselfyx : ovLookupMask ov ((1 <<< e.2.1) ||| (1 <<< e.1)) ≠ none := by
    simpa [Nat.or_comm] using hselfxy
  by_contra hne
  obtain ⟨v,hv⟩ := exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hv
  have hvov : v = e.1 ∨ v = e.2.1 := by
    have z := pairMask_bit.mp hv.1
    simpa [ovMask] using z
  have hvp : v = i ∨ v = j := pairMask_bit.mp hv.2
  rcases hvov with hvx | hvy <;> rcases hvp with hvi | hvj
  · have hxi : e.1 = i := hvx.symm.trans hvi
    have hne : e.1 ≠ j := by rw [hxi]; exact ne_of_lt hij
    have hfit1 : fits blocks ((1 <<< e.1) ||| (1 <<< j)) = true := by
      rw [← hxi] at hfit
      exact hfit
    have hnone1 : ovLookupMask ov ((1 <<< e.1) ||| (1 <<< j)) = none := by
      rw [← hxi] at hnone
      exact hnone
    have hsum1 : (e.1 + j) % n = c := by
      rw [← hxi] at hsum
      exact hsum
    exact ov_mod_endpoint_false hcn hep1 hx hjn hne hsum1 hfit1 hnone1 hselfxy
  · have hxj : e.1 = j := hvx.symm.trans hvj
    have hne : e.1 ≠ i := by rw [hxj]; exact (ne_of_lt hij).symm
    have hfitj : fits blocks ((1 <<< i) ||| (1 <<< e.1)) = true := by
      rw [← hxj] at hfit
      exact hfit
    have hnonej : ovLookupMask ov ((1 <<< i) ||| (1 <<< e.1)) = none := by
      rw [← hxj] at hnone
      exact hnone
    have hsumj : (i + e.1) % n = c := by
      rw [← hxj] at hsum
      exact hsum
    have hfit1 : fits blocks ((1 <<< e.1) ||| (1 <<< i)) = true := by
      simpa [Nat.or_comm] using hfitj
    have hnone1 : ovLookupMask ov ((1 <<< e.1) ||| (1 <<< i)) = none := by
      simpa [Nat.or_comm] using hnonej
    have hsum1 : (e.1 + i) % n = c := by
      simpa [Nat.add_comm] using hsumj
    exact ov_mod_endpoint_false hcn hep1 hx hin hne hsum1 hfit1 hnone1 hselfxy
  · have hyi : e.2.1 = i := hvy.symm.trans hvi
    have hne : e.2.1 ≠ j := by rw [hyi]; exact ne_of_lt hij
    have hfit1 : fits blocks ((1 <<< e.2.1) ||| (1 <<< j)) = true := by
      rw [← hyi] at hfit
      exact hfit
    have hnone1 : ovLookupMask ov ((1 <<< e.2.1) ||| (1 <<< j)) = none := by
      rw [← hyi] at hnone
      exact hnone
    have hsum1 : (e.2.1 + j) % n = c := by
      rw [← hyi] at hsum
      exact hsum
    exact ov_mod_endpoint_false hcn hep2 hy hjn hne hsum1 hfit1 hnone1 hselfyx
  · have hyj : e.2.1 = j := hvy.symm.trans hvj
    have hne : e.2.1 ≠ i := by rw [hyj]; exact (ne_of_lt hij).symm
    have hfitj : fits blocks ((1 <<< i) ||| (1 <<< e.2.1)) = true := by
      rw [← hyj] at hfit
      exact hfit
    have hnonej : ovLookupMask ov ((1 <<< i) ||| (1 <<< e.2.1)) = none := by
      rw [← hyj] at hnone
      exact hnone
    have hsumj : (i + e.2.1) % n = c := by
      rw [← hyj] at hsum
      exact hsum
    have hfit1 : fits blocks ((1 <<< e.2.1) ||| (1 <<< i)) = true := by
      simpa [Nat.or_comm] using hfitj
    have hnone1 : ovLookupMask ov ((1 <<< e.2.1) ||| (1 <<< i)) = none := by
      simpa [Nat.or_comm] using hnonej
    have hsum1 : (e.2.1 + i) % n = c := by
      simpa [Nat.add_comm] using hsumj
    exact ov_mod_endpoint_false hcn hep2 hy hin hne hsum1 hfit1 hnone1 hselfyx


theorem mem_groupsMod {g : List ℕ} {n packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)} :
    g ∈ groupsMod n blocks packed ov ↔
      ∃ c < n, g = groupMod n blocks packed ov c := by
  simp [groupsMod, List.mem_map, List.mem_range, eq_comm]

theorem mem_of_ovLookupMask_nonnone {ov : List (ℕ × ℕ × ℕ)} {m : ℕ}
    (h : ovLookupMask ov m ≠ none) :
    ∃ e ∈ ov, ovMask e = m := by
  induction ov with
  | nil => contradiction
  | cons f fs ih =>
    simp only [ovLookupMask] at h
    by_cases hm : ovMask f = m
    · exact ⟨f, List.mem_cons_self, hm⟩
    · simp only [hm, ↓reduceIte] at h
      obtain ⟨e,he,hm2⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem f he, hm2⟩

theorem mem_zipIdx_of_mem {α : Type} {xs : List α} {x : α} (h : x ∈ xs) :
    ∃ bp ∈ xs.zipIdx, bp.1 = x := by
  rw [List.exists_mem_zipIdx']
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,hi,rfl⟩

theorem assigned_of_mem_group {a c n packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hc : c < n) (hmem : a ∈ groupMod n blocks packed ov c) :
    (groupsMod n blocks packed ov).any (fun g => g.contains a) = true := by
  rw [List.any_eq_true]
  refine ⟨groupMod n blocks packed ov c, ?_, List.contains_iff_mem.mpr hmem⟩
  exact mem_groupsMod.mpr ⟨c,hc,rfl⟩

theorem powPair_eq_shift (i j : ℕ) :
    (2^i ||| 2^j) = ((1 <<< i) ||| (1 <<< j)) := by
  simp [Nat.shiftLeft_eq]

theorem groupMod_pairwise_clean {n c packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hlargecert : largeCert blocks packed = true)
    (hovbasic : ovBasicCert n blocks ov = true)
    (hovlarge : ovLargeCert blocks packed ov = true)
    (hovpair : ovPairCert ov = true)
    (hnolm : noLargeModCert n blocks packed ov = true)
    (hnoovm : noOvModCert n blocks ov = true)
    (hcn : c < n) {a b : ℕ}
    (ha : a ∈ groupMod n blocks packed ov c)
    (hb : b ∈ groupMod n blocks packed ov c) :
    a = b ∨ (a &&& b) = 0 := by
  rw [mem_groupMod] at ha hb
  rcases ha with haL | haO | haM <;> rcases hb with hbL | hbO | hbM
  · obtain ⟨bp,hp,hae,hcp⟩ := mem_largeElems.mp haL
    obtain ⟨bq,hq,hbe,hcq⟩ := mem_largeElems.mp hbL
    subst a
    subst b
    exact large_pair_same_color_disjoint hlargecert hp hq hcp hcq
  · obtain ⟨bp,hp,hae,hcp⟩ := mem_largeElems.mp haL
    obtain ⟨e,he,hbe,hec⟩ := mem_ovElems.mp hbO
    subst a
    subst b
    exact Or.inr (large_ov_disjoint hovlarge hp hcp he hec)
  · obtain ⟨bp,hp,hae,hcp⟩ := mem_largeElems.mp haL
    obtain ⟨i,j,hij,hjn,hbe,hfit,hnone,hsum⟩ := mem_modPairs.mp hbM
    subst a
    subst b
    exact Or.inr (large_mod_disjoint hcn hnolm hp hcp hij hjn hfit hnone hsum)
  · obtain ⟨e,he,hae,hec⟩ := mem_ovElems.mp haO
    obtain ⟨bp,hp,hbe,hcp⟩ := mem_largeElems.mp hbL
    subst a
    subst b
    right
    rw [Nat.and_comm]
    exact large_ov_disjoint hovlarge hp hcp he hec
  · obtain ⟨e,he,hae,hec⟩ := mem_ovElems.mp haO
    obtain ⟨f,hf,hbe,hfc⟩ := mem_ovElems.mp hbO
    subst a
    subst b
    exact ov_pair_same_color_same_or_disjoint hovpair he hf hec hfc
  · obtain ⟨e,he,hae,hec⟩ := mem_ovElems.mp haO
    obtain ⟨i,j,hij,hjn,hbe,hfit,hnone,hsum⟩ := mem_modPairs.mp hbM
    subst a
    subst b
    have hbasic := ovBasicCert_sound hovbasic e he
    exact Or.inr (ov_mod_disjoint hcn hnoovm he hec (lt_trans hbasic.1 hbasic.2.1) hbasic.2.1 hij hjn hfit hnone hsum)
  · obtain ⟨i,j,hij,hjn,hae,hfit,hnone,hsum⟩ := mem_modPairs.mp haM
    obtain ⟨bp,hp,hbe,hcp⟩ := mem_largeElems.mp hbL
    subst a
    subst b
    right
    rw [Nat.and_comm]
    exact large_mod_disjoint hcn hnolm hp hcp hij hjn hfit hnone hsum
  · obtain ⟨i,j,hij,hjn,hae,hfit,hnone,hsum⟩ := mem_modPairs.mp haM
    obtain ⟨e,he,hbe,hec⟩ := mem_ovElems.mp hbO
    subst a
    subst b
    have hbasic := ovBasicCert_sound hovbasic e he
    right
    rw [Nat.and_comm]
    exact ov_mod_disjoint hcn hnoovm he hec (lt_trans hbasic.1 hbasic.2.1) hbasic.2.1 hij hjn hfit hnone hsum
  · obtain ⟨i,j,hij,hjn,hae,hfit,hnone,hsum⟩ := mem_modPairs.mp haM
    obtain ⟨x,y,hxy,hyn,hbe,hfit2,hnone2,hsum2⟩ := mem_modPairs.mp hbM
    subst a
    subst b
    exact mod_pair_same_or_disjoint hij hjn hxy hyn hsum hsum2


theorem list_all_cons {α : Type} (p : α → Bool) {x : α} {xs : List α}
    (hx : p x = true) (hxs : xs.all p = true) : (x :: xs).all p = true := by
  simp [hx, hxs]

theorem list_all_append {α : Type} (p : α → Bool) {xs ys : List α}
    (hx : xs.all p = true) (hy : ys.all p = true) : (xs ++ ys).all p = true := by
  simp [List.all_append, hx, hy]

theorem list_all_flatten {α : Type} (p : α → Bool) {xss : List (List α)}
    (h : xss.all (fun xs => xs.all p) = true) : xss.flatten.all p = true := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    simp [List.flatten, List.all_append, h.1, ih h.2]

theorem modCert_colorOK {n packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : modCertOK n blocks packed ov = true) :
    colorOK n blocks (groupsMod n blocks packed ov) = true := by
  simp only [modCertOK, Bool.and_eq_true] at h
  have hcol : largeColorsCert n blocks packed = true := by tauto
  have hlarge : largeCert blocks packed = true := by tauto
  have hbasic : ovBasicCert n blocks ov = true := by tauto
  have hovlarge : ovLargeCert blocks packed ov = true := by tauto
  have hovpair : ovPairCert ov = true := by tauto
  have hnolm : noLargeModCert n blocks packed ov = true := by tauto
  have hnoovm : noOvModCert n blocks ov = true := by tauto
  simp only [colorOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · simp [groupsMod]
  · intro g hg a ha b hb
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    obtain ⟨c,hc,rfl⟩ := mem_groupsMod.mp hg
    exact groupMod_pairwise_clean hlarge hbasic hovlarge hovpair hnolm hnoovm hc ha hb
  · intro u hu
    obtain ⟨bp,hbp,hbu⟩ := mem_zipIdx_of_mem hu
    have hc : pos packed bp.2 < n := largeColorsCert_sound hcol bp hbp
    have hmemlarge : u ∈ largeElems blocks packed (pos packed bp.2) :=
      mem_largeElems.mpr ⟨bp,hbp,hbu,rfl⟩
    have hmemg : u ∈ groupMod n blocks packed ov (pos packed bp.2) :=
      mem_groupMod.mpr (Or.inl hmemlarge)
    exact assigned_of_mem_group hc hmemg
  · intro j hj i hi
    have hjn : j < n := List.mem_range.mp hj
    have hij : i < j := List.mem_range.mp hi
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hfitpow : fits blocks (2^i ||| 2^j) = true
    · right
      have hfit : fits blocks ((1 <<< i) ||| (1 <<< j)) = true := by
        rwa [powPair_eq_shift i j] at hfitpow
      by_cases hnone : ovLookupMask ov ((1 <<< i) ||| (1 <<< j)) = none
      · have hc : (i + j) % n < n := Nat.mod_lt _ (by omega)
        have hmemmod : ((1 <<< i) ||| (1 <<< j)) ∈ modPairs n blocks ov ((i + j) % n) :=
          mem_modPairs.mpr ⟨i,j,hij,hjn,rfl,hfit,hnone,rfl⟩
        have hmemg : ((1 <<< i) ||| (1 <<< j)) ∈ groupMod n blocks packed ov ((i + j) % n) :=
          mem_groupMod.mpr (Or.inr (Or.inr hmemmod))
        have hassigned := assigned_of_mem_group hc hmemg
        rw [powPair_eq_shift i j]
        exact hassigned
      · have hnonnone : ovLookupMask ov ((1 <<< i) ||| (1 <<< j)) ≠ none := hnone
        obtain ⟨e,he,hmask⟩ := mem_of_ovLookupMask_nonnone hnonnone
        have hbasic_e := ovBasicCert_sound hbasic e he
        have hc : e.2.2 < n := hbasic_e.2.2.1
        have hmemov0 : ovMask e ∈ ovElems ov e.2.2 :=
          mem_ovElems.mpr ⟨e,he,rfl,rfl⟩
        have hmemov : ((1 <<< i) ||| (1 <<< j)) ∈ ovElems ov e.2.2 := by
          rw [← hmask]
          exact hmemov0
        have hmemg : ((1 <<< i) ||| (1 <<< j)) ∈ groupMod n blocks packed ov e.2.2 :=
          mem_groupMod.mpr (Or.inr (Or.inl hmemov))
        have hassigned := assigned_of_mem_group hc hmemg
        rw [powPair_eq_shift i j]
        exact hassigned
    · left
      simp [hfitpow]

def mr (n : ℕ) (blocks : List ℕ) (packed : ℕ) (ov : List (ℕ × ℕ × ℕ)) : TRow :=
  ⟨blocks, [], ov, packed⟩

def tl : Tree := Tree.leaf
def tn (l : Tree) (v : TRow) (r : Tree) : Tree := Tree.node l v r


def rowT (n : ℕ) (row : TRow) : Bool :=
  row.blocks.all (· < (1 <<< n)) && decide (n ≤ 32) && modCertOK n row.blocks row.packed row.extensions

theorem coloredT {n : ℕ} (hn : 0 < n) {T : Tree}
    (hall : T.all (rowT n) = true) (i : InTree T) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (tstate n i.val) A → eligible (tstate n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowT, Bool.and_eq_true] at q
  obtain ⟨⟨hb,hn32⟩,hc⟩ := q
  have hb2 : row.blocks.all (· < 2^n) = true := by
    simpa [bounded, Nat.shiftLeft_eq] using hb
  exact row_colored_groups hn row.blocks (groupsMod n row.blocks row.packed row.extensions) hb2
    (modCert_colorOK hc)

theorem atomic_color_exact4 {n M : ℕ} (pre : List ARow) (T : Tree)
    (row0 : ARow) (hrow0 : row0 ∈ pre) (hrow0empty : row0.blocks = [])
    (hn : 0 < n) (hM : 3 ≤ M)
    (chkpre : pre.all (atomicRowQ n M 3 pre T) = true)
    (chkT : T.all (rowT n) = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlinear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hlarge : (L.filter fun a => 3 ≤ a.card).card = 4)
    (hbL : b ∈ L) (hbM : b.card = M)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have reached := atomic_reach_exact4 pre T row0 hrow0 hrow0empty hM chkpre L b hlinear hlarge hbL hbM hbmax
  exact color_of_reached (fun d : InTree T => tstate n d.val)
    (coloredT hn chkT) L hsize hlinear reached

theorem atomic_color_exactK {n M : ℕ} (K : ℕ) (pre : List ARow) (T : Tree)
    (row0 : ARow) (hrow0 : row0 ∈ pre) (hrow0empty : row0.blocks = [])
    (hn : 0 < n) (hK : 2 ≤ K) (hM : 3 ≤ M)
    (chkpre : pre.all (atomicRowQ n M (K - 1) pre T) = true)
    (chkT : T.all (rowT n) = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlinear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hlarge : (L.filter fun a => 3 ≤ a.card).card = K)
    (hbL : b ∈ L) (hbM : b.card = M)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have reached := atomic_reach_exactK K pre T row0 hrow0 hrow0empty hK hM chkpre L b hlinear hlarge hbL hbM hbmax
  exact color_of_reached (fun d : InTree T => tstate n d.val)
    (coloredT hn chkT) L hsize hlinear reached

end E19AtomicMask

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

/-! inlined from E19m.SplitBridge -/


/-!
Soundness bridge for packed colour-certificate rows.  The Hindman permutation and
split inequalities are search devices only: once a complete list of block masks and
its thirteen colour classes are kernel-checked, the resulting proper colouring is
valid independently of how it was found.
-/

open Finset E19Atomic E19AtomicMask

namespace E19Split

theorem mem_colorGroups_of_mem {blocks : List Nat} {packed a : Nat}
    (ha : a ∈ blocks) (hc : ∀ bp ∈ blocks.zipIdx, colorAt packed bp.2 < 13) :
    ∃ g ∈ colorGroups blocks packed, a ∈ g := by
  obtain ⟨bp,hbp,hbe⟩ := mem_zipIdx_of_mem ha
  subst a
  let c := colorAt packed bp.2
  have hc13 : c < 13 := hc bp hbp
  have hm : bp.1 ∈ (blocks.zipIdx.filterMap fun bq =>
      if colorAt packed bq.2 = c then some bq.1 else none) := by
    rw [List.mem_filterMap]
    refine ⟨bp,hbp,?_⟩
    simp [c]
  refine ⟨blocks.zipIdx.filterMap (fun bq =>
      if colorAt packed bq.2 = c then some bq.1 else none), ?_, hm⟩
  rw [colorGroups,List.mem_map]
  exact ⟨c,List.mem_range.mpr hc13,rfl⟩

/-- A packed thirteen-colour certificate yields a proper colouring of the decoded
block family.  No pair-completion or split positional condition is needed here:
the certificate already contains every line whose colouring is being certified. -/
theorem colorCertificate_sound {blocks : List Nat} {packed : Nat}
    (hrow : colorCertificateOK 13 blocks packed = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ blocks.toFinset.image (decode 13) →
      B ∈ blocks.toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorCertificateOK,blocksBoundOK,colorBoundOK,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq] at hrow
  obtain ⟨⟨hbnd,hdisj0⟩,hcolor⟩ := hrow
  simp only [disjointGroupsOK,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hdisj0
  let groups := colorGroups blocks packed
  have hdisj : ∀ g ∈ groups, ∀ a ∈ g, ∀ b ∈ g, a = b ∨ (a &&& b) = 0 := by
    simpa [groups] using hdisj0
  have covered (A : Finset (Fin 13))
      (hA : A ∈ blocks.toFinset.image (decode 13)) :
      ∃ g ∈ groups, encode A ∈ g := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hA
    have huL : u ∈ blocks := List.mem_toFinset.mp hu
    have huB : u < 2^13 := hbnd u huL
    obtain ⟨g,hg,hmem⟩ := mem_colorGroups_of_mem huL hcolor
    rw [encode_decode huB]
    exact ⟨g,hg,hmem⟩
  let c (A : Finset (Fin 13)) : Fin 13 :=
    if h : A ∈ blocks.toFinset.image (decode 13) then
      ⟨groups.idxOf (Classical.choose (covered A h)),
        by
          have spec := Classical.choose_spec (covered A h)
          have hi := List.idxOf_lt_length_iff.mpr spec.1
          simpa [groups,colorGroups] using hi⟩
    else ⟨0,by omega⟩
  refine ⟨c,?_⟩
  intro A B hA hB hne hmeet
  simp only [c,dif_pos hA,dif_pos hB]
  intro heq
  have idx : groups.idxOf (Classical.choose (covered A hA)) =
      groups.idxOf (Classical.choose (covered B hB)) := congrArg Fin.val heq
  have specA := Classical.choose_spec (covered A hA)
  have specB := Classical.choose_spec (covered B hB)
  have same : Classical.choose (covered A hA) = Classical.choose (covered B hB) := by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specA.1),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specB.1)]
    simp only [idx]
  have z := hdisj _ specA.1 _ specA.2 _ (same ▸ specB.2)
  exact z.elim (fun hbit => hne (encode_injective hbit))
    (fun hdij => (inter_nonzero_iff A B).mpr hmeet hdij)

end E19Split


namespace E19Split

/-- Transport a checked canonical-row colouring to an actual large-block family.
`F` is the family of large lines; the canonical row stores only its large masks,
while the certificate colours their pair completion. -/
theorem color_of_certificate_transport {large : List Nat} {packed : Nat}
    (e : Fin 13 ≃ Fin 13) (F : Finset (Finset (Fin 13)))
    (hrow : colorCertificateOK 13 (completeBlocks 13 large) packed = true)
    (htrans : F = (large.toFinset.image (decode 13)).image
      (Finset.map e.toEmbedding)) :
    ∃ cl : F → Fin 13, ∀ A B : F, A ≠ B →
      (A.val ∩ B.val).Nonempty → cl A ≠ cl B := by
  classical
  obtain ⟨c0,hproper⟩ := colorCertificate_sound hrow
  have pre_mem {A : Finset (Fin 13)} (hA : A ∈ F) :
      A.map e.symm.toEmbedding ∈
        (completeBlocks 13 large).toFinset.image (decode 13) := by
    have him : A ∈ (large.toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := by
      rwa [htrans] at hA
    obtain ⟨a0,ha0,rfl⟩ := mem_image.mp him
    have hback : (a0.map e.toEmbedding).map e.symm.toEmbedding = a0 := by
      ext x
      simp [Finset.mem_map]
    rw [hback]
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha0
    refine mem_image_of_mem _ ?_
    exact List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp hu))
  refine ⟨fun A => c0 (A.val.map e.symm.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hmeetpre : ((A.val.map e.symm.toEmbedding) ∩
      (B.val.map e.symm.toEmbedding)).Nonempty := by
    rw [← Finset.map_inter]
    exact hmeet.map
  exact hproper _ _ (pre_mem A.property) (pre_mem B.property)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h))) hmeetpre

end E19Split


namespace E19Split

/-- Transport a checked colouring certificate when the certificate's whole decoded
block family is exactly the target family up to a vertex permutation. -/
theorem color_of_certificate_blocks_transport {blocks : List Nat} {packed : Nat}
    (e : Fin 13 ≃ Fin 13) (F : Finset (Finset (Fin 13)))
    (hrow : colorCertificateOK 13 blocks packed = true)
    (htrans : F = (blocks.toFinset.image (decode 13)).image
      (Finset.map e.toEmbedding)) :
    ∃ cl : F → Fin 13, ∀ A B : F, A ≠ B →
      (A.val ∩ B.val).Nonempty → cl A ≠ cl B := by
  classical
  obtain ⟨c0,hproper⟩ := colorCertificate_sound hrow
  have pre_mem {A : Finset (Fin 13)} (hA : A ∈ F) :
      A.map e.symm.toEmbedding ∈ blocks.toFinset.image (decode 13) := by
    have him : A ∈ (blocks.toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := by
      rwa [htrans] at hA
    obtain ⟨a0,ha0,rfl⟩ := mem_image.mp him
    have hback : (a0.map e.toEmbedding).map e.symm.toEmbedding = a0 := by
      ext x
      simp
    rwa [hback]
  refine ⟨fun A => c0 (A.val.map e.symm.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hmeetpre : ((A.val.map e.symm.toEmbedding) ∩
      (B.val.map e.symm.toEmbedding)).Nonempty := by
    rw [← Finset.map_inter]
    exact hmeet.map
  exact hproper _ _ (pre_mem A.property) (pre_mem B.property)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h))) hmeetpre

end E19Split

/-! inlined from E19m.SplitUnionBridge -/


namespace E19Split

open E19AtomicMask

theorem high_testBit_false {x n i : Nat} (h : x < 2^n) (hi : n ≤ i) :
    x.testBit i = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

theorem shift_segment_testBit {b c d v : Nat} (hb : b < 8192) (hd : d < 13) (hv : v < 13) :
    ((b <<< (13*c)).testBit (13*d+v)) = decide (d = c ∧ b.testBit v) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hdc : d = c
  · subst d
    have hge : 13 * c + v ≥ 13 * c := by omega
    have hsub : 13 * c + v - 13 * c = v := by omega
    simp [hge,hsub]
  · have hb13 : b < 2^13 := hb
    by_cases hge : 13*d+v ≥ 13*c
    · have hk : 13 ≤ 13*d+v - 13*c := by omega
      have hbit : b.testBit (13*d+v - 13*c) = false :=
        high_testBit_false hb13 hk
      simp [hge,hbit,hdc]
    · simp [hge,hdc]

theorem segment_testBit (state c v : Nat) (hv : v < 13) :
    (((state >>> (13*c)) &&& 8191).testBit v) = state.testBit (13*c+v) := by
  rw [Nat.testBit_land, Nat.testBit_shiftRight]
  have hmask : (8191 : Nat).testBit v = true := by
    change ((2^13 : Nat) - 1).testBit v = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hv
  rw [hmask]
  simp [Nat.add_comm]

theorem exists_shared_bit_of_land_ne_zero {a b : Nat} (h : (a &&& b) ≠ 0) :
    ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  obtain ⟨i,hi,_⟩ := Nat.exists_most_significant_bit h
  rw [Nat.testBit_land, Bool.and_eq_true] at hi
  exact ⟨i,hi.1,hi.2⟩

theorem exists_shared13_of_land_ne_zero {a b : Nat} (ha : a < 8192) (h : (a &&& b) ≠ 0) :
    ∃ i, i < 13 ∧ a.testBit i = true ∧ b.testBit i = true := by
  obtain ⟨i,hae,hbe⟩ := exists_shared_bit_of_land_ne_zero h
  have hi : i < 13 := by
    by_contra hlt
    have h13 : 13 ≤ i := by omega
    have ha13 : a < 2^13 := ha
    rw [high_testBit_false ha13 h13] at hae
    contradiction
  exact ⟨i,hi,hae,hbe⟩

theorem error_bit_or_false_left {state x : Nat}
    (h : (state ||| x).testBit 169 = false) : state.testBit 169 = false := by
  rw [Nat.testBit_lor] at h
  simp at h
  exact h.1

def occupiedB (l : List (Nat × Nat)) (packed c v : Nat) : Bool :=
  l.any fun bp => decide (colorAt packed bp.2 = c) && bp.1.testBit v

def indexedDisjoint (l : List (Nat × Nat)) (packed : Nat) : Prop :=
  ∀ bp ∈ l, ∀ bq ∈ l, bp.2 ≠ bq.2 →
    colorAt packed bp.2 = colorAt packed bq.2 → (bp.1 &&& bq.1) = 0

def unionInv (l : List (Nat × Nat)) (state packed : Nat) : Prop :=
  state.testBit 169 = false →
    indexedDisjoint l packed ∧
    ∀ c v, c < 13 → v < 13 →
      state.testBit (13*c+v) = occupiedB l packed c v

theorem unionInv_nil : unionInv [] 0 packed := by
  intro _
  constructor
  · intro bp h
    cases h
  · intro c v hc hv
    simp [occupiedB]

theorem colorUnionStep_no_error_spec {state b i packed : Nat}
    (hc : colorAt packed i < 13)
    (hnoerr : (colorUnionStep state b i packed).testBit 169 = false) :
    state.testBit 169 = false ∧
      (b &&& ((state >>> (13 * colorAt packed i)) &&& 8191)) = 0 ∧
      colorUnionStep state b i packed =
        state ||| (b <<< (13 * colorAt packed i)) := by
  unfold colorUnionStep at hnoerr ⊢
  rw [if_pos hc] at hnoerr ⊢
  by_cases hover : (b &&& ((state >>> (13 * colorAt packed i)) &&& 8191)) = 0
  · rw [if_pos hover] at hnoerr ⊢
    exact ⟨error_bit_or_false_left hnoerr, hover, rfl⟩
  · rw [if_neg hover] at hnoerr
    rw [Nat.testBit_lor] at hnoerr
    have hbit : (1 <<< 169).testBit 169 = true := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      simp
    rw [hbit] at hnoerr
    simp at hnoerr

theorem updated_segment_testBit {pre : List (Nat × Nat)} {state b i packed d v : Nat}
    (hb : b < 8192) (hd : d < 13) (hv : v < 13)
    (hold : ∀ c, c < 13 → state.testBit (13*c+v) = occupiedB pre packed c v) :
    (state ||| (b <<< (13 * colorAt packed i))).testBit (13*d+v) =
      occupiedB (pre ++ [(b,i)]) packed d v := by
  rw [Nat.testBit_lor, shift_segment_testBit hb hd hv, hold d hd]
  have hsplit : occupiedB (pre ++ [(b,i)]) packed d v =
      (occupiedB pre packed d v ||
        (decide (colorAt packed i = d) && b.testBit v)) := by
    simp [occupiedB, List.any_append]
  rw [hsplit]
  by_cases hdc : d = colorAt packed i
  · subst d
    simp
  · have hdc' : colorAt packed i ≠ d := fun h => hdc h.symm
    simp [hdc, hdc']

theorem disjoint_current_of_no_overlap {pre : List (Nat × Nat)} {state b i packed : Nat}
    (hb : b < 8192)
    (hbits : ∀ v, v < 13 →
      state.testBit (13 * colorAt packed i + v) = occupiedB pre packed (colorAt packed i) v)
    (hover : (b &&& ((state >>> (13 * colorAt packed i)) &&& 8191)) = 0)
    {q : Nat × Nat} (hqmem : q ∈ pre)
    (hqcolor : colorAt packed q.2 = colorAt packed i) :
    (b &&& q.1) = 0 := by
  by_contra hne
  obtain ⟨v,hv,hbitb,hbitq⟩ := exists_shared13_of_land_ne_zero hb hne
  have hocc : occupiedB pre packed (colorAt packed i) v = true := by
    rw [occupiedB, List.any_eq_true]
    refine ⟨q,hqmem,?_⟩
    simp [hqcolor, hbitq]
  have hstate : state.testBit (13 * colorAt packed i + v) = true := by
    rw [hbits v hv]
    exact hocc
  have hu : ((state >>> (13 * colorAt packed i)) &&& 8191).testBit v = true := by
    rw [segment_testBit _ _ _ hv]
    exact hstate
  have hboth : (b &&& ((state >>> (13 * colorAt packed i)) &&& 8191)).testBit v = true := by
    rw [Nat.testBit_land, hbitb, hu]
    rfl
  rw [hover] at hboth
  simp at hboth

theorem indexedDisjoint_append_single {pre : List (Nat × Nat)} {x : Nat × Nat} {packed : Nat}
    (hprev : indexedDisjoint pre packed)
    (hnew : ∀ q ∈ pre, colorAt packed q.2 = colorAt packed x.2 →
      (x.1 &&& q.1) = 0) :
    indexedDisjoint (pre ++ [x]) packed := by
  intro bp hbp bq hbq hnei hcolor
  rw [List.mem_append] at hbp hbq
  rcases hbp with hbp | hbp
  · rcases hbq with hbq | hbq
    · exact hprev bp hbp bq hbq hnei hcolor
    · have hqeq : bq = x := by simpa using hbq
      subst bq
      have hx := hnew bp hbp hcolor
      rw [Nat.land_comm]
      exact hx
  · have hpeq : bp = x := by simpa using hbp
    subst bp
    rcases hbq with hbq | hbq
    · exact hnew bq hbq hcolor.symm
    · have hqeq : bq = x := by simpa using hbq
      subst bq
      exact absurd rfl hnei

theorem unionStep_preserves_inv {pre : List (Nat × Nat)} {state b i packed : Nat}
    (hb : b < 8192) (hc : colorAt packed i < 13)
    (hinv : unionInv pre state packed)
    (hnoerr : (colorUnionStep state b i packed).testBit 169 = false) :
    unionInv (pre ++ [(b,i)]) (colorUnionStep state b i packed) packed := by
  obtain ⟨holderr,hover,heq⟩ := colorUnionStep_no_error_spec hc hnoerr
  obtain ⟨hdisj,hbits⟩ := hinv holderr
  intro _
  constructor
  · refine indexedDisjoint_append_single hdisj ?_
    intro q hqmem hqcolor
    exact disjoint_current_of_no_overlap hb (fun v hv => hbits (colorAt packed i) v hc hv)
      hover hqmem hqcolor
  · intro d v hd hv
    rw [heq]
    exact updated_segment_testBit hb hd hv (fun c hc => hbits c v hc hv)

theorem unionStep_preserves_inv_any {pre : List (Nat × Nat)} {state b i packed : Nat}
    (hb : b < 8192)
    (hinv : unionInv pre state packed) :
    unionInv (pre ++ [(b,i)]) (colorUnionStep state b i packed) packed := by
  intro hnoerr
  by_cases hc : colorAt packed i < 13
  · exact unionStep_preserves_inv hb hc hinv hnoerr hnoerr
  · unfold colorUnionStep at hnoerr
    rw [if_neg hc] at hnoerr
    rw [Nat.testBit_lor] at hnoerr
    have hbit : (1 <<< 169).testBit 169 = true := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      simp
    rw [hbit] at hnoerr
    simp at hnoerr

theorem colorUnionGo_preserves_inv
    (pre rest : List (Nat × Nat)) (state packed : Nat)
    (hbounds : ∀ bp ∈ rest, bp.1 < 8192)
    (hinv : unionInv pre state packed) :
    unionInv (pre ++ rest) (colorUnionStateGo rest state packed) packed := by
  induction rest generalizing pre state with
  | nil =>
    simpa [List.append_nil, colorUnionStateGo] using hinv
  | cons bp rest ih =>
    simp only [colorUnionStateGo]
    have hnext := ih (pre ++ [bp]) (colorUnionStep state bp.1 bp.2 packed) ?_ ?_
    · have hcast : (pre ++ [bp]) ++ rest = pre ++ bp :: rest := by
        rw [List.append_assoc]
        rfl
      rw [← hcast]
      exact hnext
    · intro bq hq
      exact hbounds bq (List.mem_cons_of_mem bp hq)
    · exact unionStep_preserves_inv_any (hbounds bp (by simp)) hinv

theorem zipIdx_fst_mem {α : Type} {l : List α} {x : α × Nat}
    (h : x ∈ l.zipIdx) : x.1 ∈ l := by
  obtain ⟨_, hi, hx⟩ := List.mem_zipIdx h
  rw [hx]
  exact List.getElem_mem (by simpa using hi)

theorem zipIdx_fst_eq_of_snd_eq {α : Type} {l : List α} {x y : α × Nat}
    (hx : x ∈ l.zipIdx) (hy : y ∈ l.zipIdx) (h : x.2 = y.2) : x.1 = y.1 := by
  rcases x with ⟨xv, xi⟩
  rcases y with ⟨yv, yi⟩
  simp only at h
  cases h
  obtain ⟨_, hxi, hxv⟩ := List.mem_zipIdx hx
  obtain ⟨_, hyi, hyv⟩ := List.mem_zipIdx hy
  exact hxv.trans hyv.symm

theorem indexedDisjoint_of_unionColorCertificateOK {blocks : List Nat} {packed : Nat}
    (hrow : unionColorCertificateOK 13 blocks packed = true) :
    indexedDisjoint blocks.zipIdx packed := by
  simp only [unionColorCertificateOK, blocksBoundOK, colorBoundOK, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨hbnd,_hcolor⟩,herr⟩ := hrow
  have hbounds : ∀ bp ∈ blocks.zipIdx, bp.1 < 8192 := by
    intro bp hp
    exact hbnd bp.1 (zipIdx_fst_mem hp)
  have hinv := colorUnionGo_preserves_inv [] blocks.zipIdx 0 packed hbounds unionInv_nil
  have herr169 : (colorUnionStateGo blocks.zipIdx 0 packed).testBit 169 = false := by
    change (colorUnionState blocks packed).testBit 169 = false at herr
    exact herr
  have hout := hinv herr169
  simpa using hout.1

theorem disjointGroupsOK_of_indexedDisjoint {blocks : List Nat} {packed : Nat}
    (hd : indexedDisjoint blocks.zipIdx packed) :
    disjointGroupsOK (colorGroups blocks packed) = true := by
  rw [disjointGroupsOK]
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  intro g hg a ha b hb
  by_cases hab : a = b
  · exact Or.inl hab
  · right
    rw [colorGroups, List.mem_map] at hg
    obtain ⟨c, _hc, rfl⟩ := hg
    rw [List.mem_filterMap] at ha hb
    obtain ⟨bp,hbp,hae⟩ := ha
    obtain ⟨bq,hbq,hbe⟩ := hb
    have hacolor : colorAt packed bp.2 = c := by
      by_cases h : colorAt packed bp.2 = c
      · exact h
      · simp [h] at hae
    have ham : bp.1 = a := by
      by_cases h : colorAt packed bp.2 = c
      · simp [h] at hae
        exact hae
      · simp [h] at hae
    have hbcolor : colorAt packed bq.2 = c := by
      by_cases h : colorAt packed bq.2 = c
      · exact h
      · simp [h] at hbe
    have hbm : bq.1 = b := by
      by_cases h : colorAt packed bq.2 = c
      · simp [h] at hbe
        exact hbe
      · simp [h] at hbe
    have hneidx : bp.2 ≠ bq.2 := by
      intro hsame
      have hfst : bp.1 = bq.1 := zipIdx_fst_eq_of_snd_eq hbp hbq hsame
      exact hab (ham.symm.trans (hfst.trans hbm))
    have hcolors : colorAt packed bp.2 = colorAt packed bq.2 :=
      hacolor.trans hbcolor.symm
    have hz := hd bp hbp bq hbq hneidx hcolors
    rw [ham,hbm] at hz
    exact hz

theorem unionColorCertificate_imp_colorCertificate {blocks : List Nat} {packed : Nat}
    (hrow : unionColorCertificateOK 13 blocks packed = true) :
    colorCertificateOK 13 blocks packed = true := by
  have hrow0 := hrow
  simp only [unionColorCertificateOK, Bool.and_eq_true] at hrow
  obtain ⟨⟨hbnd,hcolor⟩,_herr⟩ := hrow
  have hd := indexedDisjoint_of_unionColorCertificateOK hrow0
  rw [colorCertificateOK]
  simp only [Bool.and_eq_true]
  exact ⟨⟨hbnd, disjointGroupsOK_of_indexedDisjoint hd⟩, hcolor⟩

theorem proper_coloring_of_unionColorCertificateOK {blocks : List Nat} {packed : Nat}
    (hrow : unionColorCertificateOK 13 blocks packed = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ blocks.toFinset.image (decode 13) →
      B ∈ blocks.toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  colorCertificate_sound (unionColorCertificate_imp_colorCertificate hrow)

theorem proper_coloring_completeBlocks_of_unionCertificateOK {large : List Nat} {packed : Nat}
    (hrow : unionColorCertificateOK 13 (completeBlocks 13 large) packed = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_of_unionColorCertificateOK hrow


end E19Split

/-! inlined from E19m.FixedSlotColoringBridge -/


/-!
Fixed-slot coloring certificates.

Unlike `completeBlocks`, the fixed-slot layout reserves every possible object position:
up to 11 large-line slots followed by all 78 pair slots.  Inactive large slots are
zero masks.  This layout is less efficient for scalar validation but is the natural
input layout for lane-parallel/bitplane validation.
-/

namespace E19Split

open E19AtomicMask

def padLargeSlots (large : List Nat) : List Nat :=
  large ++ List.replicate (11 - large.length) 0

def allPairMasks (n : Nat) : List Nat :=
  (pairIndicesX n).map pairMask

def fixedPairSlots (blocks : List Nat) : List Nat :=
  (pairIndicesX 13).map fun ij =>
    let p := pairMask ij
    if coverCount blocks p = 0 then p else 0

def fixedCompletionSlots (large : List Nat) : List Nat :=
  padLargeSlots large ++ fixedPairSlots large

def fixedSlotCertificateOK (large : List Nat) (packed : Nat) : Bool :=
  decide (large.length ≤ 11) &&
    unionColorCertificateOK 13 (fixedCompletionSlots large) packed

theorem mem_implicitPairBlocks_mem_allPairMasks {n : Nat} {blocks : List Nat} {p : Nat}
    (h : p ∈ implicitPairBlocks n blocks) :
    p ∈ allPairMasks n := by
  rw [implicitPairBlocks, List.mem_filterMap] at h
  obtain ⟨ij, hij, hout⟩ := h
  by_cases hcov : coverCount blocks (pairMask ij) = 0
  · simp [hcov] at hout
    subst p
    exact List.mem_map.mpr ⟨ij, hij, rfl⟩
  · simp [hcov] at hout

theorem mem_implicitPairBlocks_mem_fixedPairSlots {blocks : List Nat} {p : Nat}
    (h : p ∈ implicitPairBlocks 13 blocks) :
    p ∈ fixedPairSlots blocks := by
  rw [implicitPairBlocks, List.mem_filterMap] at h
  obtain ⟨ij, hij, hout⟩ := h
  by_cases hcov : coverCount blocks (pairMask ij) = 0
  · simp [hcov] at hout
    subst p
    rw [fixedPairSlots]
    refine List.mem_map.mpr ⟨ij, hij, ?_⟩
    simp [hcov]
  · simp [hcov] at hout

theorem mem_fixedCompletionSlots_of_mem_completeBlocks {large : List Nat} {p : Nat}
    (h : p ∈ completeBlocks 13 large) :
    p ∈ fixedCompletionSlots large := by
  rw [completeBlocks, List.mem_append] at h
  rw [fixedCompletionSlots, List.mem_append]
  rcases h with hl | hi
  · exact Or.inl (List.mem_append_left _ hl)
  · exact Or.inr (mem_implicitPairBlocks_mem_fixedPairSlots hi)

theorem proper_coloring_completeBlocks_of_fixedSlotCertificateOK
    {large : List Nat} {packed : Nat}
    (hrow : fixedSlotCertificateOK large packed = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  simp only [fixedSlotCertificateOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hlen, hfixed⟩ := hrow
  obtain ⟨c, hc⟩ := proper_coloring_of_unionColorCertificateOK (blocks := fixedCompletionSlots large) hfixed
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet
  apply hc A B ?_ ?_ hne hmeet
  · rw [Finset.mem_image]
    rw [Finset.mem_image] at hA
    obtain ⟨u, hu, rfl⟩ := hA
    exact ⟨u, List.mem_toFinset.mpr (mem_fixedCompletionSlots_of_mem_completeBlocks (List.mem_toFinset.mp hu)), rfl⟩
  · rw [Finset.mem_image]
    rw [Finset.mem_image] at hB
    obtain ⟨u, hu, rfl⟩ := hB
    exact ⟨u, List.mem_toFinset.mpr (mem_fixedCompletionSlots_of_mem_completeBlocks (List.mem_toFinset.mp hu)), rfl⟩


end E19Split

/-! inlined from BitplaneFixedColoringReflection -/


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


theorem indexedDisjoint_of_bitplane_fixed_zero
    {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat)) (fixedBlocks : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : objs.length = fixedBlocks.length)
    (hclen : colors.length = fixedBlocks.length)
    (hmask : ∀ i, i < fixedBlocks.length →
      encode (laneLineC (objs.getD i []) lane) = fixedBlocks.getD i 0)
    (hcolor : ∀ i, i < fixedBlocks.length →
      laneColorCB (colors.getD i []) lane = colorAt packed i) :
    indexedDisjoint fixedBlocks.zipIdx packed := by
  intro bp hbp bq hbq hne hceq
  rcases bp with ⟨bm, bi⟩
  rcases bq with ⟨bn, bj⟩
  obtain ⟨_, hi, hbpi⟩ := List.mem_zipIdx hbp
  obtain ⟨_, hj, hbqj⟩ := List.mem_zipIdx hbq
  simp at hbpi hbqj hi hj
  simp only at hne hceq
  have ordered_disjoint : ∀ {a b : Nat}, a < b → b < fixedBlocks.length →
      colorAt packed a = colorAt packed b →
      (fixedBlocks.getD a 0 &&& fixedBlocks.getD b 0) = 0 := by
    intro a b hab hbL hceqab
    have haO : a < objs.length := by omega
    have hbO : b < objs.length := by omega
    have hfalse := pairCollision_false_of_zero hl objs colors hcoll hab hbO
    have hca : laneColorCB (colors.getD a []) lane = colorAt packed a := hcolor a (by omega)
    have hcb : laneColorCB (colors.getD b []) lane = colorAt packed b := hcolor b hbL
    have hclane : laneColorCB (colors.getD a []) lane = laneColorCB (colors.getD b []) lane := by
      rw [hca, hcb, hceqab]
    have hempty := inter_empty_of_pairCollision_false hl
      (objs.getD a []) (colors.getD a []) (objs.getD b []) (colors.getD b []) hfalse hclane
    have hma : encode (laneLineC (objs.getD a []) lane) = fixedBlocks.getD a 0 := hmask a (by omega)
    have hmb : encode (laneLineC (objs.getD b []) lane) = fixedBlocks.getD b 0 := hmask b hbL
    calc
      fixedBlocks.getD a 0 &&& fixedBlocks.getD b 0
          = encode (laneLineC (objs.getD a []) lane) &&& encode (laneLineC (objs.getD b []) lane) := by
            rw [hma, hmb]
      _ = encode ((laneLineC (objs.getD a []) lane) ∩ (laneLineC (objs.getD b []) lane)) := by
            rw [encode_inter]
      _ = encode (∅ : Finset (Fin 13)) := by rw [hempty]
      _ = 0 := rfl
  have hdai : fixedBlocks.getD bi 0 = fixedBlocks[bi] := List.getD_eq_getElem fixedBlocks 0 hi
  have hdbj : fixedBlocks.getD bj 0 = fixedBlocks[bj] := List.getD_eq_getElem fixedBlocks 0 hj
  rw [hbpi, hbqj, ← hdai, ← hdbj]
  by_cases hij : bi < bj
  · exact ordered_disjoint hij hj hceq
  · have hji : bj < bi := by omega
    have hz := ordered_disjoint hji hi hceq.symm
    rw [Nat.land_comm] at hz
    exact hz


theorem colorCertificateOK_of_bitplane_fixed_zero
    {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat)) (fixedBlocks : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : objs.length = fixedBlocks.length)
    (hclen : colors.length = fixedBlocks.length)
    (hmask : ∀ i, i < fixedBlocks.length →
      encode (laneLineC (objs.getD i []) lane) = fixedBlocks.getD i 0)
    (hcolor : ∀ i, i < fixedBlocks.length →
      laneColorCB (colors.getD i []) lane = colorAt packed i) :
    colorCertificateOK 13 fixedBlocks packed = true := by
  have hd : indexedDisjoint fixedBlocks.zipIdx packed :=
    indexedDisjoint_of_bitplane_fixed_zero hl objs colors fixedBlocks packed
      hcoll hbad hobjlen hclen hmask hcolor
  rw [colorCertificateOK]
  simp only [Bool.and_eq_true]
  constructor
  · constructor
    · rw [blocksBoundOK]
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro b hb
      rw [List.mem_iff_getElem] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      have hm := hmask i hi
      have hdget : fixedBlocks.getD i 0 = fixedBlocks[i] := List.getD_eq_getElem fixedBlocks 0 hi
      rw [← hdget, ← hm]
      exact encode_lt _
    · exact disjointGroupsOK_of_indexedDisjoint hd
  · rw [colorBoundOK]
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro bp hbp
    rcases bp with ⟨bm, bi⟩
    obtain ⟨_, hi, _⟩ := List.mem_zipIdx hbp
    simp at hi
    have hiC : bi < colors.length := by omega
    have hlt := invalidColor_lt13_of_zero hl colors hbad hiC
    have hc := hcolor bi hi
    rw [hc] at hlt
    exact hlt


theorem proper_coloring_of_bitplane_fixed_zero
    {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat)) (fixedBlocks : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : objs.length = fixedBlocks.length)
    (hclen : colors.length = fixedBlocks.length)
    (hmask : ∀ i, i < fixedBlocks.length →
      encode (laneLineC (objs.getD i []) lane) = fixedBlocks.getD i 0)
    (hcolor : ∀ i, i < fixedBlocks.length →
      laneColorCB (colors.getD i []) lane = colorAt packed i) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ fixedBlocks.toFinset.image (decode 13) →
      B ∈ fixedBlocks.toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  colorCertificate_sound (colorCertificateOK_of_bitplane_fixed_zero
    hl objs colors fixedBlocks packed hcoll hbad hobjlen hclen hmask hcolor)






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

theorem fixedPairPlanes_laneMasks
    {width lane : Nat} {bigSlots : List (List Nat)} {pairs : List (Nat × Nat)}
    (hlane : lane < width)
    (hpairs : ∀ ij ∈ pairs, ij.1 < 13 ∧ ij.2 < 13) :
    (fixedPairPlanesGo (fullMask width) bigSlots pairs).map
        (fun pl => encode (laneLineC pl lane)) =
      pairs.map fun ij =>
        if coverCount (laneMasksOfPlanes bigSlots lane) (pairMask ij) = 0 then
          pairMask ij
        else 0 := by
  induction pairs with
  | nil => simp [fixedPairPlanesGo]
  | cons ij rest ih =>
      simp [fixedPairPlanesGo]
      constructor
      · have hb := hpairs ij (by simp)
        rw [encode_laneLineC_pairSlotPlanes hb.1 hb.2]
        have hcond := pairSlot_active_iff_coverCount_zero (bigSlots := bigSlots) hlane hb.1 hb.2
        by_cases hz : coverCount (laneMasksOfPlanes bigSlots lane) (pairMask ij) = 0
        · have ht := hcond.mpr hz
          simp [hz, ht]
        · have hf : laneBit (bvNot (fullMask width) (coverPairGo ij.1 ij.2 bigSlots)) lane = false := by
            cases hbv : laneBit (bvNot (fullMask width) (coverPairGo ij.1 ij.2 bigSlots)) lane
            · rfl
            · have hz' := hcond.mp hbv
              exact False.elim (hz hz')
          simp [hz, hf]
      · exact ih (fun x hx => hpairs x (by simp [hx]))


@[simp]
theorem covers_zero_pairMask (i j : Nat) :
    covers 0 (pairMask (i, j)) = false := by
  have hpne : pairMask (i, j) ≠ 0 := by
    intro hz
    have hp : (((1 <<< i) ||| (1 <<< j)).testBit i = true) := by
      rw [pairMask_bit]
      exact Or.inl rfl
    have hb : (pairMask (i, j)).testBit i = true := by
      simpa [pairMask, bit] using hp
    rw [hz] at hb
    simp at hb
  rw [covers]
  simp only [decide_eq_false_iff_not]
  intro h
  rw [Nat.and_zero] at h
  exact hpne h.symm

theorem coverCount_padLargeSlots_eq (large : List Nat) (ij : Nat × Nat) :
    coverCount (padLargeSlots large) (pairMask ij) =
      coverCount large (pairMask ij) := by
  rw [padLargeSlots, coverCount, coverCount, List.filter_append]
  have hz : (List.replicate (11 - large.length) 0).filter
      (fun b => covers b (pairMask ij)) = [] := by
    rw [List.filter_replicate]
    rw [covers_zero_pairMask ij.1 ij.2]
    simp
  rw [hz]
  simp

theorem fixedPairSlots_padLargeSlots_eq (large : List Nat) :
    fixedPairSlots (padLargeSlots large) = fixedPairSlots large := by
  simp [fixedPairSlots, coverCount_padLargeSlots_eq]

theorem pairIndicesB13_bounds :
    ∀ ij ∈ pairIndicesB 13, ij.1 < 13 ∧ ij.2 < 13 := by
  decide


theorem fixedPairSlots_eq_pairIndicesB_map (large : List Nat) :
    fixedPairSlots large =
      (pairIndicesB 13).map fun ij =>
        if coverCount large (pairMask ij) = 0 then pairMask ij else 0 := rfl

theorem laneMasks_fixedObjectPlanes_eq_fixedCompletionSlots
    {width lane : Nat} {bigSlots : List (List Nat)} {large : List Nat}
    (hlane : lane < width)
    (hbig : laneMasksOfPlanes bigSlots lane = padLargeSlots large) :
    (fixedObjectPlanes (fullMask width) bigSlots).map
        (fun pl => encode (laneLineC pl lane)) =
      fixedCompletionSlots large := by
  have htail := fixedPairPlanes_laneMasks
    (width := width) (lane := lane) (bigSlots := bigSlots)
    (pairs := pairIndicesB 13) hlane pairIndicesB13_bounds
  rw [hbig] at htail
  calc
    (fixedObjectPlanes (fullMask width) bigSlots).map
        (fun pl => encode (laneLineC pl lane))
        = laneMasksOfPlanes bigSlots lane ++
          ((fixedPairPlanesGo (fullMask width) bigSlots (pairIndicesB 13)).map
            (fun pl => encode (laneLineC pl lane))) := by
          simp [fixedObjectPlanes, laneMasksOfPlanes, List.map_append]
    _ = padLargeSlots large ++ fixedPairSlots large := by
          rw [hbig, htail, fixedPairSlots_eq_pairIndicesB_map]
          simp [coverCount_padLargeSlots_eq]
    _ = fixedCompletionSlots large := rfl





def scatterBitPlane (vals : List Nat) (bit : Nat) : Nat :=
  foldOrB ((List.range vals.length).map fun lane =>
    if ((vals[lane]?).getD 0).testBit bit then 1 <<< lane else 0)

theorem laneBit_one_shiftLeft (lane k : Nat) :
    laneBit (1 <<< k) lane = decide (k = lane) := by
  rw [Nat.one_shiftLeft]
  exact Nat.testBit_two_pow

theorem laneBit_scatterBitPlane {vals : List Nat} {lane bit : Nat}
    (hl : lane < vals.length) :
    laneBit (scatterBitPlane vals bit) lane = ((vals[lane]?).getD 0).testBit bit := by
  unfold scatterBitPlane
  rw [laneBit_foldOrB, List.any_map]
  cases hb : ((vals[lane]?).getD 0).testBit bit
  · cases hany : ((List.range vals.length).any
      ((fun x => laneBit x lane) ∘ fun lane => if ((vals[lane]?).getD 0).testBit bit = true then 1 <<< lane else 0))
    · rfl
    · rw [List.any_eq_true] at hany
      obtain ⟨k, hk, hbit⟩ := hany
      rw [List.mem_range] at hk
      by_cases hkl : k = lane
      · subst k
        simp [hb] at hbit
        simp [laneBit] at hbit
      · have hpow : laneBit (1 <<< k) lane = false := by
          rw [laneBit_one_shiftLeft]
          simp [hkl]
        cases hv : ((vals[k]?).getD 0).testBit bit
        · simp [hv] at hbit
          simp [laneBit] at hbit
        · simp [hv] at hbit
          rw [hpow] at hbit
          cases hbit
  · rw [List.any_eq_true]
    refine ⟨lane, List.mem_range.mpr hl, ?_⟩
    simp [hb, laneBit_one_shiftLeft]



def scatterMaskPlanes (vals : List Nat) : List Nat :=
  [scatterBitPlane vals 0,
   scatterBitPlane vals 1,
   scatterBitPlane vals 2,
   scatterBitPlane vals 3,
   scatterBitPlane vals 4,
   scatterBitPlane vals 5,
   scatterBitPlane vals 6,
   scatterBitPlane vals 7,
   scatterBitPlane vals 8,
   scatterBitPlane vals 9,
   scatterBitPlane vals 10,
   scatterBitPlane vals 11,
   scatterBitPlane vals 12]

def scatterColorPlanes (vals : List Nat) : List Nat :=
  [scatterBitPlane vals 0,
   scatterBitPlane vals 1,
   scatterBitPlane vals 2,
   scatterBitPlane vals 3]

theorem laneLineC_scatterMaskPlanes {vals : List Nat} {lane : Nat}
    (hl : lane < vals.length) :
    laneLineC (scatterMaskPlanes vals) lane = decode 13 ((vals[lane]?).getD 0) := by
  ext v
  rw [mem_laneLineC]
  fin_cases v <;>
    simp [decode, scatterMaskPlanes, getN, laneBit_scatterBitPlane (vals := vals) (lane := lane) hl]

theorem encode_laneLineC_scatterMaskPlanes {vals : List Nat} {lane : Nat}
    (hl : lane < vals.length)
    (hmask : ((vals[lane]?).getD 0) < 8192) :
    encode (laneLineC (scatterMaskPlanes vals) lane) = ((vals[lane]?).getD 0) := by
  rw [laneLineC_scatterMaskPlanes hl]
  exact encode_decode hmask

theorem laneColorCB_scatterColorPlanes {vals : List Nat} {lane c : Nat}
    (hl : lane < vals.length)
    (hc : c < 16)
    (hv : ((vals[lane]?).getD 0) = c) :
    laneColorCB (scatterColorPlanes vals) lane = c := by
  unfold laneColorCB scatterColorPlanes
  simp only [getN]
  rw [laneBit_scatterBitPlane (vals := vals) (lane := lane) (bit := 0) hl]
  rw [laneBit_scatterBitPlane (vals := vals) (lane := lane) (bit := 1) hl]
  rw [laneBit_scatterBitPlane (vals := vals) (lane := lane) (bit := 2) hl]
  rw [laneBit_scatterBitPlane (vals := vals) (lane := lane) (bit := 3) hl]
  rw [hv]
  interval_cases c <;> simp [Nat.testBit, bval]



def batchMaskObjectPlanes (objectMasks : List (List Nat)) : List (List Nat) :=
  objectMasks.map scatterMaskPlanes

def batchScatterColorPlanes (colorVals : List (List Nat)) : List (List Nat) :=
  colorVals.map scatterColorPlanes

theorem batchMask_constructed_alignment
    (objectMasks : List (List Nat)) {lane : Nat}
    (hlens : ∀ i, i < objectMasks.length → lane < (objectMasks.getD i []).length)
    (hbound : ∀ i, i < objectMasks.length →
      ((objectMasks.getD i []).getD lane 0) < 8192) :
    ∀ i, i < objectMasks.length →
      encode (laneLineC ((batchMaskObjectPlanes objectMasks).getD i []) lane) =
        (objectMasks.getD i []).getD lane 0 := by
  intro i hi
  have hlen : i < (batchMaskObjectPlanes objectMasks).length := by
    simp [batchMaskObjectPlanes, hi]
  rw [List.getD_eq_getElem _ [] hlen]
  have hmap : (batchMaskObjectPlanes objectMasks)[i] = scatterMaskPlanes objectMasks[i] := by
    simp [batchMaskObjectPlanes]
  rw [hmap]
  have hd : objectMasks.getD i [] = objectMasks[i] := List.getD_eq_getElem objectMasks [] hi
  rw [← hd]
  exact encode_laneLineC_scatterMaskPlanes (hlens i hi) (hbound i hi)

theorem batchColor_constructed_alignment
    (colorVals : List (List Nat)) {lane : Nat}
    (hlens : ∀ i, i < colorVals.length → lane < (colorVals.getD i []).length)
    (hbound : ∀ i, i < colorVals.length →
      ((colorVals.getD i []).getD lane 0) < 16) :
    ∀ i, i < colorVals.length →
      laneColorCB ((batchScatterColorPlanes colorVals).getD i []) lane =
        (colorVals.getD i []).getD lane 0 := by
  intro i hi
  have hlen : i < (batchScatterColorPlanes colorVals).length := by
    simp [batchScatterColorPlanes, hi]
  rw [List.getD_eq_getElem _ [] hlen]
  have hmap : (batchScatterColorPlanes colorVals)[i] = scatterColorPlanes colorVals[i] := by
    simp [batchScatterColorPlanes]
  rw [hmap]
  have hd : colorVals.getD i [] = colorVals[i] := List.getD_eq_getElem colorVals [] hi
  rw [← hd]
  exact laneColorCB_scatterColorPlanes (hlens i hi) (hbound i hi) rfl


def maskPlanes (width mask : Nat) : List Nat :=
  [if mask.testBit 0 then fullMask width else 0,
   if mask.testBit 1 then fullMask width else 0,
   if mask.testBit 2 then fullMask width else 0,
   if mask.testBit 3 then fullMask width else 0,
   if mask.testBit 4 then fullMask width else 0,
   if mask.testBit 5 then fullMask width else 0,
   if mask.testBit 6 then fullMask width else 0,
   if mask.testBit 7 then fullMask width else 0,
   if mask.testBit 8 then fullMask width else 0,
   if mask.testBit 9 then fullMask width else 0,
   if mask.testBit 10 then fullMask width else 0,
   if mask.testBit 11 then fullMask width else 0,
   if mask.testBit 12 then fullMask width else 0]

def colorPlanesOf (width c : Nat) : List Nat :=
  [if c.testBit 0 then fullMask width else 0,
   if c.testBit 1 then fullMask width else 0,
   if c.testBit 2 then fullMask width else 0,
   if c.testBit 3 then fullMask width else 0]

theorem testBit_constPlane {width lane : Nat} (hl : lane < width) (b : Bool) :
    (if b then fullMask width else 0).testBit lane = b := by
  cases b
  · simp
  · simp only [if_true]
    exact laneBit_fullMask hl

theorem laneLineC_maskPlanes {width lane mask : Nat} (hl : lane < width) :
    laneLineC (maskPlanes width mask) lane = decode 13 mask := by
  ext v
  rw [mem_laneLineC]
  have hf : (fullMask width).testBit lane = true := laneBit_fullMask hl
  cases hb : mask.testBit v.val <;>
    fin_cases v <;> simp [hb, hf, decode, maskPlanes, getN, laneBit]

theorem encode_laneLineC_maskPlanes {width lane mask : Nat} (hl : lane < width)
    (hmask : mask < 8192) :
    encode (laneLineC (maskPlanes width mask) lane) = mask := by
  rw [laneLineC_maskPlanes hl]
  exact encode_decode hmask

theorem laneColorCB_colorPlanesOf {width lane c : Nat} (hl : lane < width)
    (hc : c < 16) :
    laneColorCB (colorPlanesOf width c) lane = c := by
  have hf : (fullMask width).testBit lane = true := laneBit_fullMask hl
  have hf' : (fullMask width >>> lane) % 2 = 1 := by
    simpa [Nat.testBit] using hf
  interval_cases c <;> simp [hf', laneColorCB, colorPlanesOf, getN, laneBit, bval, Nat.testBit]



def objectPlanesOfMasks (width : Nat) (masks : List Nat) : List (List Nat) :=
  masks.map fun mask => maskPlanes width mask

def colorPlanesOfPacked (width count packed : Nat) : List (List Nat) :=
  (List.range count).map fun i => colorPlanesOf width (colorAt packed i)

theorem colorAt_lt_16 (packed i : Nat) : colorAt packed i < 16 := by
  rw [colorAt]
  exact Nat.and_lt_two_pow _ (by decide : 15 < 2^4)

theorem maskPlanes_constructed_alignment {width lane : Nat} (hl : lane < width)
    (masks : List Nat)
    (hbound : ∀ i, i < masks.length → masks.getD i 0 < 8192) :
    ∀ i, i < masks.length →
      encode (laneLineC ((objectPlanesOfMasks width masks).getD i []) lane) =
        masks.getD i 0 := by
  intro i hi
  have hlen : i < (objectPlanesOfMasks width masks).length := by
    simp [objectPlanesOfMasks, hi]
  rw [List.getD_eq_getElem _ [] hlen]
  have hmap : (objectPlanesOfMasks width masks)[i] = maskPlanes width masks[i] := by
    simp [objectPlanesOfMasks]
  rw [hmap]
  have hd : masks.getD i 0 = masks[i] := List.getD_eq_getElem masks 0 hi
  rw [← hd]
  exact encode_laneLineC_maskPlanes hl (hbound i hi)


theorem laneMasks_objectPlanesOfMasks_eq
    {width lane : Nat} (hl : lane < width) (masks : List Nat)
    (hbound : ∀ i, i < masks.length → masks.getD i 0 < 8192) :
    laneMasksOfPlanes (objectPlanesOfMasks width masks) lane = masks := by
  apply List.ext_getElem
  · simp [laneMasksOfPlanes, objectPlanesOfMasks]
  · intro i ha hb
    have hbnd : masks[i] < 8192 := by
      have hd : masks.getD i 0 = masks[i] := List.getD_eq_getElem masks 0 hb
      rw [← hd]
      exact hbound i hb
    simp [laneMasksOfPlanes, objectPlanesOfMasks]
    exact encode_laneLineC_maskPlanes hl hbnd


theorem colorPlanes_constructed_alignment {width lane count packed : Nat}
    (hl : lane < width) :
    ∀ i, i < count →
      laneColorCB ((colorPlanesOfPacked width count packed).getD i []) lane =
        colorAt packed i := by
  intro i hi
  have hlen : i < (colorPlanesOfPacked width count packed).length := by
    simp [colorPlanesOfPacked, hi]
  rw [List.getD_eq_getElem _ [] hlen]
  have hmap : (colorPlanesOfPacked width count packed)[i] = colorPlanesOf width (colorAt packed i) := by
    simp [colorPlanesOfPacked]
  rw [hmap]
  exact laneColorCB_colorPlanesOf hl (colorAt_lt_16 packed i)


def maskLaneAlignmentOK (objs : List (List Nat)) (fixedBlocks : List Nat) (lane : Nat) : Bool :=
  (List.range fixedBlocks.length).all fun i =>
    decide (encode (laneLineC (objs.getD i []) lane) = fixedBlocks.getD i 0)


theorem map_getD_of_lt {α : Type} (l : List α) (d : α) (f : α → Nat) {i : Nat}
    (hi : i < l.length) :
    (l.map f).getD i 0 = f (l.getD i d) := by
  have hm : i < (l.map f).length := by simpa using hi
  rw [List.getD_eq_getElem _ 0 hm]
  rw [List.getD_eq_getElem _ d hi]
  simp

theorem maskLaneAlignmentOK_of_extract_eq
    {objs : List (List Nat)} {fixedBlocks : List Nat} {lane : Nat}
    (hobjlen : objs.length = fixedBlocks.length)
    (hextract : laneMasksOfPlanes objs lane = fixedBlocks) :
    maskLaneAlignmentOK objs fixedBlocks lane = true := by
  rw [maskLaneAlignmentOK, List.all_eq_true]
  intro i hiMem
  apply decide_eq_true
  have hi : i < fixedBlocks.length := List.mem_range.mp hiMem
  have hio : i < objs.length := by
    rw [hobjlen]
    exact hi
  have hc := congrArg (fun l => l.getD i 0) hextract
  rw [laneMasksOfPlanes] at hc
  rw [map_getD_of_lt objs [] (fun pl => encode (laneLineC pl lane)) hio] at hc
  exact hc


def colorLaneAlignmentOK (colors : List (List Nat)) (packed : Nat) (count lane : Nat) : Bool :=
  (List.range count).all fun i =>
    decide (laneColorCB (colors.getD i []) lane = colorAt packed i)

theorem maskLaneAlignment_of_OK {objs : List (List Nat)} {fixedBlocks : List Nat} {lane : Nat}
    (h : maskLaneAlignmentOK objs fixedBlocks lane = true) :
    ∀ i, i < fixedBlocks.length →
      encode (laneLineC (objs.getD i []) lane) = fixedBlocks.getD i 0 := by
  rw [maskLaneAlignmentOK, List.all_eq_true] at h
  intro i hi
  exact of_decide_eq_true (h i (List.mem_range.mpr hi))

theorem colorLaneAlignment_of_OK {colors : List (List Nat)} {packed count lane : Nat}
    (h : colorLaneAlignmentOK colors packed count lane = true) :
    ∀ i, i < count →
      laneColorCB (colors.getD i []) lane = colorAt packed i := by
  rw [colorLaneAlignmentOK, List.all_eq_true] at h
  intro i hi
  exact of_decide_eq_true (h i (List.mem_range.mpr hi))

theorem proper_coloring_completeBlocks_of_bitplane_fixed_zero
    {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat)) (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : objs.length = (fixedCompletionSlots large).length)
    (hclen : colors.length = (fixedCompletionSlots large).length)
    (hmask : maskLaneAlignmentOK objs (fixedCompletionSlots large) lane = true)
    (hcolor : colorLaneAlignmentOK colors packed (fixedCompletionSlots large).length lane = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨c, hc⟩ := proper_coloring_of_bitplane_fixed_zero
    hl objs colors (fixedCompletionSlots large) packed
    hcoll hbad hobjlen hclen
    (maskLaneAlignment_of_OK hmask) (colorLaneAlignment_of_OK hcolor)
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet
  apply hc A B ?_ ?_ hne hmeet
  · rw [Finset.mem_image]
    rw [Finset.mem_image] at hA
    obtain ⟨u, hu, rfl⟩ := hA
    exact ⟨u, List.mem_toFinset.mpr
      (mem_fixedCompletionSlots_of_mem_completeBlocks (List.mem_toFinset.mp hu)), rfl⟩
  · rw [Finset.mem_image]
    rw [Finset.mem_image] at hB
    obtain ⟨u, hu, rfl⟩ := hB
    exact ⟨u, List.mem_toFinset.mpr
      (mem_fixedCompletionSlots_of_mem_completeBlocks (List.mem_toFinset.mp hu)), rfl⟩



theorem proper_coloring_completeBlocks_of_bitplane_fixed_zero_extract
    {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat)) (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : objs.length = (fixedCompletionSlots large).length)
    (hclen : colors.length = (fixedCompletionSlots large).length)
    (hextract : laneMasksOfPlanes objs lane = fixedCompletionSlots large)
    (hcolor : colorLaneAlignmentOK colors packed (fixedCompletionSlots large).length lane = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    hl objs colors large packed hcoll hbad hobjlen hclen
    (maskLaneAlignmentOK_of_extract_eq hobjlen hextract) hcolor

theorem proper_coloring_completeBlocks_of_fixed_derived_planes
    {width lane : Nat} (hl : lane < width)
    (bigSlots colors : List (List Nat)) (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width)
      (fixedObjectPlanes (fullMask width) bigSlots) colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : (fixedObjectPlanes (fullMask width) bigSlots).length =
      (fixedCompletionSlots large).length)
    (hclen : colors.length = (fixedCompletionSlots large).length)
    (hbig : laneMasksOfPlanes bigSlots lane = padLargeSlots large)
    (hcolor : colorLaneAlignmentOK colors packed (fixedCompletionSlots large).length lane = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  exact proper_coloring_completeBlocks_of_bitplane_fixed_zero_extract
    hl (fixedObjectPlanes (fullMask width) bigSlots) colors large packed
    hcoll hbad hobjlen hclen
    (laneMasks_fixedObjectPlanes_eq_fixedCompletionSlots hl hbig) hcolor


theorem proper_coloring_completeBlocks_of_constructed_planes
    {width lane : Nat} (hl : lane < width)
    (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width)
      (objectPlanesOfMasks width (fixedCompletionSlots large))
      (colorPlanesOfPacked width (fixedCompletionSlots large).length packed) = 0)
    (hbad : invalidColorsPlane (fullMask width)
      (colorPlanesOfPacked width (fixedCompletionSlots large).length packed) = 0)
    (hbound : (fixedCompletionSlots large).all (fun m => decide (m < 8192)) = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let masks := fixedCompletionSlots large
  have hboundq : ∀ i, i < masks.length → masks.getD i 0 < 8192 := by
    intro i hi
    rw [List.all_eq_true] at hbound
    have hm : masks.getD i 0 ∈ masks := by
      rw [List.getD_eq_getElem masks 0 hi]
      exact List.getElem_mem hi
    exact of_decide_eq_true (hbound _ hm)
  have hobjlen : (objectPlanesOfMasks width masks).length = masks.length := by
    simp [objectPlanesOfMasks]
  have hclen : (colorPlanesOfPacked width masks.length packed).length = masks.length := by
    simp [colorPlanesOfPacked]
  have hmaskq := maskPlanes_constructed_alignment hl masks hboundq
  have hcolorq := colorPlanes_constructed_alignment (width := width) (count := masks.length) (packed := packed) hl
  have hmaskb : maskLaneAlignmentOK (objectPlanesOfMasks width masks) masks lane = true := by
    rw [maskLaneAlignmentOK, List.all_eq_true]
    intro i hi
    exact decide_eq_true (hmaskq i (List.mem_range.mp hi))
  have hcolorb : colorLaneAlignmentOK (colorPlanesOfPacked width masks.length packed) packed masks.length lane = true := by
    rw [colorLaneAlignmentOK, List.all_eq_true]
    intro i hi
    exact decide_eq_true (hcolorq i (List.mem_range.mp hi))
  exact proper_coloring_completeBlocks_of_bitplane_fixed_zero
    hl (objectPlanesOfMasks width masks) (colorPlanesOfPacked width masks.length packed) large packed
    hcoll hbad hobjlen hclen hmaskb hcolorb


theorem proper_coloring_completeBlocks_of_batch_scatter_planes
    {width lane : Nat} (hl : lane < width)
    (objectMasks colorVals : List (List Nat)) (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width)
      (batchMaskObjectPlanes objectMasks) (batchScatterColorPlanes colorVals) = 0)
    (hbad : invalidColorsPlane (fullMask width)
      (batchScatterColorPlanes colorVals) = 0)
    (hobjlen : objectMasks.length = (fixedCompletionSlots large).length)
    (hclen : colorVals.length = (fixedCompletionSlots large).length)
    (hobjlanes : ∀ i, i < objectMasks.length → lane < (objectMasks.getD i []).length)
    (hcolorlanes : ∀ i, i < colorVals.length → lane < (colorVals.getD i []).length)
    (hobjbound : ∀ i, i < objectMasks.length →
      ((objectMasks.getD i []).getD lane 0) < 8192)
    (hcolorbound : ∀ i, i < colorVals.length →
      ((colorVals.getD i []).getD lane 0) < 16)
    (hobjdata : ∀ i, i < objectMasks.length →
      (objectMasks.getD i []).getD lane 0 = (fixedCompletionSlots large).getD i 0)
    (hcolordata : ∀ i, i < colorVals.length →
      (colorVals.getD i []).getD lane 0 = colorAt packed i) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let objs := batchMaskObjectPlanes objectMasks
  let colors := batchScatterColorPlanes colorVals
  have hm0 := batchMask_constructed_alignment objectMasks hobjlanes hobjbound
  have hc0 := batchColor_constructed_alignment colorVals hcolorlanes hcolorbound
  have hmq : ∀ i, i < (fixedCompletionSlots large).length →
      encode (laneLineC (objs.getD i []) lane) = (fixedCompletionSlots large).getD i 0 := by
    intro i hi
    have hi0 : i < objectMasks.length := by omega
    have hl0 : objs.length = objectMasks.length := by simp [objs, batchMaskObjectPlanes]
    have hm := hm0 i hi0
    have hd := hobjdata i hi0
    rw [← hd]
    exact hm
  have hcq : ∀ i, i < (fixedCompletionSlots large).length →
      laneColorCB (colors.getD i []) lane = colorAt packed i := by
    intro i hi
    have hi0 : i < colorVals.length := by omega
    have hc := hc0 i hi0
    have hd := hcolordata i hi0
    rw [← hd]
    exact hc
  have hobjlen2 : objs.length = (fixedCompletionSlots large).length := by
    simp [objs, batchMaskObjectPlanes, hobjlen]
  have hclen2 : colors.length = (fixedCompletionSlots large).length := by
    simp [colors, batchScatterColorPlanes, hclen]
  have hmaskb : maskLaneAlignmentOK objs (fixedCompletionSlots large) lane = true := by
    rw [maskLaneAlignmentOK, List.all_eq_true]
    intro i hi
    exact decide_eq_true (hmq i (List.mem_range.mp hi))
  have hcolorb : colorLaneAlignmentOK colors packed (fixedCompletionSlots large).length lane = true := by
    rw [colorLaneAlignmentOK, List.all_eq_true]
    intro i hi
    exact decide_eq_true (hcq i (List.mem_range.mp hi))
  exact proper_coloring_completeBlocks_of_bitplane_fixed_zero
    hl objs colors large packed hcoll hbad hobjlen2 hclen2 hmaskb hcolorb


def objLaneDataOK (objectMasks : List (List Nat)) (fixedBlocks : List Nat) (lane : Nat) : Bool :=
  (List.range objectMasks.length).all fun i =>
    decide (lane < (objectMasks.getD i []).length) &&
    decide (((objectMasks.getD i []).getD lane 0) < 8192) &&
    decide ((objectMasks.getD i []).getD lane 0 = fixedBlocks.getD i 0)

def colorLaneDataOK (colorVals : List (List Nat)) (packed count lane : Nat) : Bool :=
  (List.range colorVals.length).all fun i =>
    decide (lane < (colorVals.getD i []).length) &&
    decide (((colorVals.getD i []).getD lane 0) < 16) &&
    decide ((colorVals.getD i []).getD lane 0 = colorAt packed i)

theorem objLaneData_of_OK {objectMasks : List (List Nat)} {fixedBlocks : List Nat} {lane : Nat}
    (h : objLaneDataOK objectMasks fixedBlocks lane = true) :
    (∀ i, i < objectMasks.length → lane < (objectMasks.getD i []).length) ∧
    (∀ i, i < objectMasks.length → ((objectMasks.getD i []).getD lane 0) < 8192) ∧
    (∀ i, i < objectMasks.length →
      (objectMasks.getD i []).getD lane 0 = fixedBlocks.getD i 0) := by
  rw [objLaneDataOK, List.all_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.1
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.2
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.2

theorem colorLaneData_of_OK {colorVals : List (List Nat)} {packed count lane : Nat}
    (h : colorLaneDataOK colorVals packed count lane = true) :
    (∀ i, i < colorVals.length → lane < (colorVals.getD i []).length) ∧
    (∀ i, i < colorVals.length → ((colorVals.getD i []).getD lane 0) < 16) ∧
    (∀ i, i < colorVals.length →
      (colorVals.getD i []).getD lane 0 = colorAt packed i) := by
  rw [colorLaneDataOK, List.all_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.1
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.2
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.2

theorem proper_coloring_completeBlocks_of_batch_scatter_planes_checked
    {width lane : Nat} (hl : lane < width)
    (objectMasks colorVals : List (List Nat)) (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width)
      (batchMaskObjectPlanes objectMasks) (batchScatterColorPlanes colorVals) = 0)
    (hbad : invalidColorsPlane (fullMask width)
      (batchScatterColorPlanes colorVals) = 0)
    (hobjlen : objectMasks.length = (fixedCompletionSlots large).length)
    (hclen : colorVals.length = (fixedCompletionSlots large).length)
    (hobjdata : objLaneDataOK objectMasks (fixedCompletionSlots large) lane = true)
    (hcolordata : colorLaneDataOK colorVals packed (fixedCompletionSlots large).length lane = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨hol, hob, hod⟩ := objLaneData_of_OK hobjdata
  obtain ⟨hcl, hcb, hcd⟩ := colorLaneData_of_OK hcolordata
  exact proper_coloring_completeBlocks_of_batch_scatter_planes
    hl objectMasks colorVals large packed hcoll hbad hobjlen hclen
    hol hcl hob hcb hod hcd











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


set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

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

/-! inlined from CompletionMaskReconstructionMin -/


namespace CompletionMaskReconstructionMin

open Finset
open scoped Classical
open E19Split
open E19Atomic E19AtomicMask

lemma decode_pairMask13 {i j : Fin 13} (hne : i ≠ j) :
    decode 13 (pairMask (i.val, j.val)) = {i, j} := by
  ext v
  rw [mem_insert, mem_singleton]
  simp only [decode, mem_filter, mem_univ, true_and]
  rw [pairMask]
  unfold bit
  rw [pairMask_bit]
  constructor
  · intro h
    rcases h with h | h <;> [left; right] <;> exact Fin.ext h
  · intro h
    rcases h with rfl | rfl
    · left; rfl
    · right; rfl



/-- Semantic uncovered pair-lines of a big-line family. -/
def uncoveredPairLines (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  ((Finset.univ : Finset (Fin 13)).powersetCard 2).filter fun e =>
    ∀ A ∈ B, ¬ e ⊆ A

theorem mem_pairIndicesX {n i j : Nat} :
    (i, j) ∈ pairIndicesX n ↔ i < n ∧ i < j ∧ j < n := by
  unfold pairIndicesX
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


theorem mem_implicitPairBlocks_iff {n : Nat} {blocks : List Nat} {m : Nat} :
    m ∈ implicitPairBlocks n blocks ↔
      ∃ i j : Nat, i < n ∧ i < j ∧ j < n ∧
        m = pairMask (i, j) ∧ coverCount blocks m = 0 := by
  unfold implicitPairBlocks
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨i,j⟩, hij, hm⟩
    rw [mem_pairIndicesX] at hij
    by_cases hcov : coverCount blocks (pairMask (i,j)) = 0
    · simp [hcov] at hm
      exact ⟨i,j,hij.1,hij.2.1,hij.2.2,hm.symm,by simpa [hm] using hcov⟩
    · simp [hcov] at hm
  · rintro ⟨i,j,hin,hij,hjn,rfl,hcov⟩
    refine ⟨(i,j), ?_, ?_⟩
    · rw [mem_pairIndicesX]; exact ⟨hin,hij,hjn⟩
    · simp [hcov]


theorem covers_encode_pairMask13 {A : Finset (Fin 13)} {i j : Fin 13} (_hne : i ≠ j) :
    covers (encode A) (pairMask (i.val, j.val)) = true ↔ i ∈ A ∧ j ∈ A := by
  unfold covers pairMask bit
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have hi := congrArg (fun x : Nat => x.testBit i.val) h
    have hj := congrArg (fun x : Nat => x.testBit j.val) h
    rw [Nat.testBit_and] at hi hj
    have hpi : (((1 <<< i.val) ||| (1 <<< j.val)).testBit i.val) = true := by
      rw [pairMask_bit]; exact Or.inl rfl
    have hpj : (((1 <<< i.val) ||| (1 <<< j.val)).testBit j.val) = true := by
      rw [pairMask_bit]; exact Or.inr rfl
    rw [hpi] at hi
    rw [hpj] at hj
    simp at hi hj
    exact ⟨(testBit_encode A i).mp hi, (testBit_encode A j).mp hj⟩
  · intro h
    apply Nat.eq_of_testBit_eq
    intro v
    rw [Nat.testBit_and]
    by_cases hv : (((1 <<< i.val) ||| (1 <<< j.val)).testBit v) = true
    · rw [pairMask_bit] at hv
      rcases hv with rfl | rfl
      · have hb : (encode A).testBit i.val = true := (testBit_encode A i).mpr h.1
        simp [hb]
      · have hb : (encode A).testBit j.val = true := (testBit_encode A j).mpr h.2
        simp [hb]
    · simp [hv]


theorem image_decode_toFinset_append (l₁ l₂ : List Nat) :
    ((l₁ ++ l₂).toFinset.image (decode 13)) =
      l₁.toFinset.image (decode 13) ∪ l₂.toFinset.image (decode 13) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨m, hm, rfl⟩
    have hm' : m ∈ l₁ ++ l₂ := by simpa using hm
    rw [List.mem_append] at hm'
    rw [Finset.mem_union]
    rcases hm' with hm1 | hm2
    · left; exact Finset.mem_image.mpr ⟨m, by simpa using hm1, rfl⟩
    · right; exact Finset.mem_image.mpr ⟨m, by simpa using hm2, rfl⟩
  · intro hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_image]
    rcases hx with hx | hx
    · rw [Finset.mem_image] at hx
      rcases hx with ⟨m, hm, rfl⟩
      exact ⟨m, by simpa using (List.mem_append_left l₂ (by simpa using hm)), rfl⟩
    · rw [Finset.mem_image] at hx
      rcases hx with ⟨m, hm, rfl⟩
      exact ⟨m, by simpa using (List.mem_append_right l₁ (by simpa using hm)), rfl⟩

theorem pair_subset_iff {A : Finset (Fin 13)} {i j : Fin 13} :
    {i, j} ⊆ A ↔ i ∈ A ∧ j ∈ A := by
  constructor
  · intro h
    exact ⟨h (by simp), h (by simp)⟩
  · intro h x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h.1
    · exact h.2


/-- Semantic pair-completion of a big-line family. -/
def semanticPairCompletion (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  B ∪ uncoveredPairLines B

theorem coverCount_maskList_eq_zero_iff
    (bs : List Nat) (B : Finset (Finset (Fin 13)))
    (hbound : ∀ m ∈ bs, m < 8192)
    (hrep : bs.toFinset.image (decode 13) = B)
    {i j : Fin 13} (hne : i ≠ j) :
    coverCount bs (pairMask (i.val, j.val)) = 0 ↔
      ∀ A ∈ B, ¬ (i ∈ A ∧ j ∈ A) := by
  unfold coverCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h A hA hcov
    have himg : A ∈ bs.toFinset.image (decode 13) := by
      rw [hrep]
      exact hA
    rw [Finset.mem_image] at himg
    rcases himg with ⟨m, hmfin, hd⟩
    have hm : m ∈ bs := by simpa using hmfin
    have hlt : m < 8192 := hbound m hm
    have hmenc : encode (decode 13 m) = m := encode_decode hlt
    have hmA : m = encode A := by
      rw [← hmenc, hd]
    have hcover : covers (encode A) (pairMask (i.val, j.val)) = true :=
      (covers_encode_pairMask13 hne).mpr hcov
    rw [hmA] at hm
    exact h (encode A) hm hcover
  · intro h m hm hcover
    have hmfin : m ∈ bs.toFinset := by simpa using hm
    have hdec : decode 13 m ∈ B := by
      rw [← hrep]
      exact Finset.mem_image.mpr ⟨m, hmfin, rfl⟩
    have hlt : m < 8192 := hbound m hm
    have hmenc : encode (decode 13 m) = m := encode_decode hlt
    have hcoverdec : covers (encode (decode 13 m)) (pairMask (i.val, j.val)) = true := by
      rw [hmenc]
      exact hcover
    have hcov := (covers_encode_pairMask13 hne).mp hcoverdec
    exact h (decode 13 m) hdec hcov


theorem image_decode_implicitPairBlocks_maskList
    (bs : List Nat) (B : Finset (Finset (Fin 13)))
    (hbound : ∀ m ∈ bs, m < 8192)
    (hrep : bs.toFinset.image (decode 13) = B) :
    ((implicitPairBlocks 13 bs).toFinset.image (decode 13)) =
      uncoveredPairLines B := by
  classical
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨m, hm, rfl⟩
    have hm' : m ∈ implicitPairBlocks 13 bs := by simpa using hm
    rw [mem_implicitPairBlocks_iff] at hm'
    rcases hm' with ⟨i,j,hin,hij,hjn,rfl,hcov0⟩
    let fi : Fin 13 := ⟨i,hin⟩
    let fj : Fin 13 := ⟨j,hjn⟩
    have hne : fi ≠ fj := by
      intro h
      have : i = j := congrArg Fin.val h
      omega
    have hnoA : ∀ A ∈ B, ¬ (fi ∈ A ∧ fj ∈ A) :=
      (coverCount_maskList_eq_zero_iff bs B hbound hrep hne).mp hcov0
    rw [decode_pairMask13 hne]
    rw [uncoveredPairLines, Finset.mem_filter]
    constructor
    · simp [Finset.card_pair hne]
    · intro A hA hsub
      exact hnoA A hA (pair_subset_iff.mp hsub)
  · intro hx
    rw [uncoveredPairLines, Finset.mem_filter] at hx
    have hp2raw : x ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hx.1
    have hcard2 : x.card = 2 := by
      have : x ⊆ (Finset.univ : Finset (Fin 13)) ∧ x.card = 2 := by
        simpa using hp2raw
      exact this.2
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hcard2
    have hnoA : ∀ A ∈ B, ¬ (i ∈ A ∧ j ∈ A) := by
      intro A hA hboth
      exact hx.2 A hA (pair_subset_iff.mpr hboth)
    have hcov0 : coverCount bs (pairMask (i.val, j.val)) = 0 :=
      (coverCount_maskList_eq_zero_iff bs B hbound hrep hij).mpr hnoA
    rw [Finset.mem_image]
    by_cases hlt : i.val < j.val
    · refine ⟨pairMask (i.val,j.val), ?_, ?_⟩
      · simpa using (mem_implicitPairBlocks_iff.mpr
          ⟨i.val,j.val,i.isLt,hlt,j.isLt,rfl,hcov0⟩)
      · exact decode_pairMask13 hij
    · have hgt : j.val < i.val := by
        have hneval : i.val ≠ j.val := by
          intro hv
          exact hij (Fin.ext hv)
        omega
      have hcov0swap : coverCount bs (pairMask (j.val, i.val)) = 0 := by
        unfold pairMask bit at hcov0 ⊢
        rwa [Nat.or_comm] at hcov0
      refine ⟨pairMask (j.val,i.val), ?_, ?_⟩
      · simpa using (mem_implicitPairBlocks_iff.mpr
          ⟨j.val,i.val,j.isLt,hgt,i.isLt,rfl,hcov0swap⟩)
      · have hneji : j ≠ i := fun h => hij h.symm
        rw [decode_pairMask13 hneji]
        exact Finset.pair_comm j i

theorem image_decode_completeBlocks_maskList
    (bs : List Nat) (B : Finset (Finset (Fin 13)))
    (hbound : ∀ m ∈ bs, m < 8192)
    (hrep : bs.toFinset.image (decode 13) = B) :
    (completeBlocks 13 bs).toFinset.image (decode 13) = semanticPairCompletion B := by
  unfold completeBlocks semanticPairCompletion
  rw [image_decode_toFinset_append]
  have hlarge : bs.toFinset.image (decode 13) = B := hrep
  rw [hlarge, image_decode_implicitPairBlocks_maskList bs B hbound hrep]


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

/-! inlined from PlaneSlotColoringGlue -/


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

/-! inlined from CycRawPlane512 -/


namespace CycRawPlaneW
open BitplaneCyclicColoringCompute

def width : Nat := 512
def full : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def rawBigPlanes : List (List Nat) := [[0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x4000000000000,0x0,0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x3bef7dfbb37ffc3fffffffffbfffffffef7ffdf7fffffeeff3d18f7f1e419fe9d000001affefff7b3feded7f77fffffeffcfbf000a2000034607c088c1ff1b3f,0x80000204488000c0000000004000000010800200000000000000000000040000000000250010008040121280880000010030400800000000b8c0000004000040,0x80000000000000000000,0x8bce2ff649ac780202063008d441280cbaa84351042880eff3d18f7f1e459fe9d0000025001000804012128080000001003040080000000240c000000490005f,0xc0000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000008000b8000000002f0000,0x4000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f7fffffffdfffef,0x7431d009b653873dfdf9cff72bbed7f34557bcaefbd77f100c2e7080e1ba60162fffffdaffefff7fbfeded7f77fffffeffcfbff7ffff7ffd87bbfffffb60ffb0,0x4410800004000300000000000000000000000008000001100c2e7080e1ba60162fffffc0000000048000000000000000000000f7f5df7ffc01383f773a00e480,0x0,0x0,0x0,0x0],
[0x5510b2044ed70384840000624000000010800208000001100c2c7080e12a60162ffffbe5001408840212138088800001003040a7c59e38a0007c3d773350ec00,0x2e24dfbb108f83b783bfe0dbffe02766f7ff8256e3e3eef1093077e12d01ea88000041affe25770996dcc5f477f7ffaffcfbf502000031d4100020008000080,0x10000000000000004000000000000000000000000000000000000000000000020000000000400000000000140000000000000000000,0x641180090651872cadb0c1f22292d4b141540cae91d357000c224000e11260160fc3179a2e2be57bbdcdc87773494a56000000502a2840000703cac8ea0013a0,0xd70010878000000200c800000000200000100000000000004000080000020000040000010000000200800800000000000000041001d4000000000500000,0x0,0x882c4e06f8a8e0d302261b054821022a1881a6192604a840e1038f541cd58147d0000065c1d016c040333e8e8c10618deb7ddf5800408302b8c0010004af005f,0x8bce23f649ac38c202063008d441280cbaa84351042880eff3d18b7f1e459fe9f00000250010008040121280880000010030400800008002f8c4000004bf005f,0xbbef70bbb3778c7fffffffff3fffffffed7ffdf6fffffeeff3d18b7f1e459fe9d000001affefff7b7feded7f77fffffeffcfbf080a208003be87c088c5ef1b7f,0x77fff080a406070051d90691177dffcfa42ef9def9ffe1bf7ffe70abe7bafffe2fffffc856ede81fbfc881603026b4a83f86bcf7ffff3ffc073bfffffb00ffa0,0x51c90490010c6dc0840211c0d8000010066c3081c0280000017ce800100980040000000000269420148220a7d5967ce0003834371000e400,0x40000000000100000000000000001000080000000000000020000000000000000000000000800000000000100004400000000000000000,0x0],
[0xf80000000008f878001800810000001f84020180c67ffe100003e081c097ffffd024e780000007f8e00000078700340000422f58f049c65cb78452cf0fad1cff,0x1ff0000ff707000fc0017a0003ffc00000067e39800000fffc00003f60000007db1800001fe807078023f030018006038050870e260822001bac10f0006300,0xe007fff00000003000fe0000fc000003fdf8000000000f0000007e0000000000000003ffe00000083fdc00001e03f87c1d8000000000000000000000000000,0x33607000f00700dbd04b1e070f3c03c21801f8003a400061001c310600e80000001c080401e0180000003c0808a214088d83bfa5d5923cc1006834341140a400,0xf00f001000080008030001c00e41e01bec0bffe9201e00299df00ffffd0e1f3b80e03e07939cfc0f3d140081200200000080000220201c8c360800120,0x70010038000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4487899107130600410140300304e5c060641846190001843e6c7268272a00000b22e398322ce8021640c17060248860148000a0c3b830804022002082108200,0x3080ea2382c4800000200001441280c2828605924000038420005a3c000ffffd0000000c040000000310e0000000180220c9000000000004000000000100000,0xf4ccac8f0a451f98755c108402097828781c03ffe0000000400000000000000002f549d1798007e338f8ea6e2ad10366f00000000014040000000500000,0x8c100f7f5ff9fbffae26f9eee88200305bd1062106001f4084038f5438d50001fd530477a91217e4c0377e9fcfd95f57c079435e2045c31fb9d403000cef40df,0xfffff080a4060407ae36fb6ffef3923f7bfdee3f27ffe1eff993cf7e3fd7fffe2e8317ffeff67ffbffc8816030596bdfeb7ddc582a69c31cbf87cbc8ef2f1bff,0x7fff00000000007ffbd0490fffffeff840211c0d80001effff7f881c02800002fdce840100980041f800000007f7421ffc220e7c59639a00c38353f1002fc00,0x40000000000100000000000000001000080000000000000020000000000000000000000000800000000000100004400000000000000000],
[0xffffffffffffffffffffff7fffffffff7bfdfe7f3fc001efffffff7e3fff00002fdf1c7fffffffffffffffffffffebfffffdd0ff20000101087ffffcff43fbe1,0x800000000000000180c001e20000000001c00001f84020c18000000000000000000000000000002400c041fcc41600000000040406,0x20000000e04000000000000000e000000000000000000000000000000040000020900000600000000000000000000,0x4020000c03628100000008000001208a020e07fffffffffffffffffffffebfffffdd0ff2079833cbf800103002ffbfa,0xffffffffffffffffffffff7fffffffff7bfdfe7f3fc001efffffff7e3fff00000fdf1c0000000000000000000000000000000000078000c00000003cff000000,0xc000000000,0x840000800010401000000081c000e4702fdf1c0000000000000000000000100000022007380a0c2881803e0100200010,0x80000100002881efffffff7e3fff00000000000000000000000000000000000000000cf8019000000000000000000000,0x80ffffffff7bfdfe7f3fc00000000000000000000000000000000000000000000000001401fffdd0000a0000000000c00000000000,0x7ffffff7f000000000000000000001e100000000040002007d02042800000000000000000007febfe00000300d40070024000000000900404,0x7fffffffffffff8000000000000000000000000003ffe00000000000000ffffd0000380000000001fffffffff80000000000f00000400034043000000d00000,0xf8000ffffffffff80003ffff00000000fffffffffffffe00000007ffffffffffd003ffbfffffffffe07fffffff801ffe003fff18eaefd23ff3ffcec3fffd07ff,0xfffff00000000007fffc0080ffffffff84020180c00111fffffff8818000d9852ffca37fffffffffff800000007ff401ffc222e795302fd02c3c313e000af809],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]]

def colorPlanes : List (List Nat) := [[0x80648264700f48f60dc00d011a4104c86a2e4020111c23841648ac06394554111c82120108906090ce4604490a00d4b9424d0855268dcfe88440a035a6852207,0x7a59718bee2c3f1709a2eeddf03f91294b529e84fe12d95410404690a5a7ab65081e134db239f29b23eb6ced7b260f36a21fd5500a33844082035ae84cc75a30,0x25db28094bdc8804c0010194151106124c8820aa1ec2c0ee005412101588460821c13e65000f985300098b34148c108025bd0a2fd04090af632d4fd2103dc148,0xcc0055820400b30200084c42a84248100000000380c8241a010d11c3c03a0000240000002120252810122402c14102000000020010000d478104212000a00180],
[0x4e005de2d428b7ca6dc51c411707b283967e2756b1d013206554b481c1aed57eadffbf08a1366794d7217b5d47b0c743c7f05630e303b207799ca4fed17de5c9,0xce1e2982dfd40b047adbe06205f40e0acdd215686ccefd6a11151bd010360e08201cac08820647ac03815bde84b0c7c165a15e72c3033253298c24121128c548,0xa0e4a00021d0fc16001610bc0081988153840088020008006040080024014801a88205560009b5030070a48008082a3800010000004a4542c8001a1862520200,0x4c33df8d2406432109800302b008605088019b441451654e0004169080322402040000510030008000c8042018552042401c02151cbc44011753510127200306],
[0x25269460a000c0d4995e82dde0f62408b0f19df7e6ab184f002517505509d0070d7d973ceb4f9fb944d280834b55eb3ac81d7650104b43461104210027a74206,0xb676b470a1f084e560750d96cd49b32326f624da33c81cf4167d394e7a51a97b1de0ed99d5dbd281ee8417102cc6ce4a25a387ddfa385b03ed8a051ef37db9ee,0x118002663a5f8c3b5f217f00032cbbe70407cb0d18344241f5a0202520418491e81c2d4010a420c7a874a510249215b455c28b68e921b110c4ca9e4e54c0bc30,0xaa903180c0207806201aa0b418d00c0cc1f816a202da5c840301896a1a843f60308040cf6c5bb76001802002086832c312010000004004a90834000009004187],
[0xd332f88b267baf696efb642a0d8fbef7cc5612b76af135250ba75bfb963aefee07dc00175b42086b2bd46188ac939765ff9f51c01cfc87b51d320809627519a0,0x377a2686828aece852db78d25dc9fe6b45571d6ab49cbc7a026c9483e0392e3f8540ea95584dc884fa959fdc245e8eb36de65d27f9213a54755a8c3a54289ef9,0xa7b1269440d04004200051d1e0460c0402704e84387c119f0c2ef82c0ac50e03bb7eaf22c6f98a4442b252381010004e88381122c5c43243bbcdc7c7142aa7c9,0x8ed010b305205bc477082c29802010f78b200b0680cc0016d127d1bd3030941803157c0cb650bb1062a4c080e1eeb02480ec5800094808401012042b102000],
[0xfca02adb45f6ba22330ce1180682679bfe4b7008b664e2bafc1149d5849bb37f0e2ccbb3177a0f3e2279c137f5bc61d52333bbc81cd1c0ae0e6d5dec55e53f36,0xf9167aeea7e2463fd15d15deab8e13c4e07978bf046582059def54c5959a1699c2c853adac2b77ee3966c44eedca7eef89028983ddfb3e7523d2d9f5636a6068,0xb220a872a02201242f1c4b2416517a122820f076c33e85e0139ba4781f414806090990e4f280752ac7abd0c16b00029801402a0032cf4031fb847ac0ae3802cf,0x4b1780844e05b712d841b820a98e0045179b0dc9200a070b044490060866ff79d1e32c4b49728811d0041a2814eaf0433ede542020240f44140b24281000fc81],
[0x17db09999e007319f2a2c281eea8f9f97bf9ef2e48810868721807fddef6768b79c2007a43406f68f6c51ffd77f482135a62422090e7e97d4e5f4ed1ab548473,0x1b09e00404f35b362df2b6598563fe93a38b258f31106c0715b3fc1e625e8044bf20018b1645f0d4024400001924b0e58c6b1d83dcaa15a3a47fd323aca49b,0xf820fbfd840737722902b3439cd34410000611b2e98a0315000005c2510cfe9c843cf4a5c7dfda9c6039c9ee949974c4581ef307b670018670213023e319400d,0xef922206502b0c25847c4de862540de86e5d6448102561f0f8b342162cc18066ab438f063889b0470e36b213e346c83da26088ca4d07d80317560a3c48e69ae4],
[0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0]]

def permDigitPlanes : List (List Nat) := [[0x3237820f600fcc34295cbffda8dc9cc97b84ebe7268a609afbab4b543dc54481de8317163a8f97a839fdcc27f34af87d521391dd0cbdcbe81e737af96f451836,0xa232a80211d0c000694d9dd4b5540e02978b01ea569a60aa6711a7541ccc1e18bc022d478799d7abd520575a84ccdc4bf5a00035e0485344b8182e36330aa049,0x6c7ed9e04e287bd824406c940aa3080023a07081cf44a29a004c1a90a1aba365297f1315002ff09002108448080cebfbb0400a08020bceaf51209a20a6b70380,0x838900199a048004899a922810744414d8518f7638af9905e183016952040480c00040ea44400f6301ab08a690610280480d7c1214c605400a0541c109000086],
[0x483ef1908e24730c0d5add2192d104005a780560581e9b00e7c3adc498ea9ff4fd7e015a21b60523d5000483c360e083e2414c17248f43060000801523802007,0x164c0a64ca2f0cf63b163229888eb8c159d49f47e9c499d0ebae5c04295da7e7f21d961b3c8602973b14a0816b7e29fcf213df900ff7ad1715d22029c5671f36,0xed81719b1400b310bb805edea880601490098a952671649f670cb2bfeee35c139080c0b647f9f8ccd53bcc6c18113070581c321035c42913c3855bc50c306707,0x813f8c0b6a084803806421437021493ca38160105825c40510400c2b470042002c8357e06246284800cb68255309ca8b2a0c284d1009c2a84a3561d02a150080],
[0x83e5ac0b900040019b6a824bf0772d24a1d9ee26b0ba5c810741ad6e1e4c1c123000c0e86fd02f7fd58b48a7d338da0bda10741a25cf66bec2a150e522102487,0xe8175d9bf4083b11322af1d470d12528105005e0160a78ca72410bd4bd7340039081965e0eaff5ac0059c8ee98602270100044450141a1108a815ad00d854600,0x4961d5e995f473c7d2fbdc21cdf227264c520429c12a5871e09b01e896b2c1eec09ce8b8ec662d74120b3fb7d7a0e7010fb16420c7cc7a52e28964c3ba18c44e,0x849a08720a2080d229800c423001000022086140194484800644b00628c99575181e01000380408bc630e448085001f0d0000a1a220004ed0120302485a02381],
[0xa4010c0971d8880369a52f9e5580433a2602fbdc364124ea101416134190260828033f158c09d08300e93f7c14c5244075ac127dc04090e9bb3d7ef219afc148,0xcbadd1e92e20f3c280445d020024401cb209701249a5c5017400acabc6a6b174ac1e45a245600a43c6eb2c241001c383080c284f26cd47a8ca3550f5aa106007,0x925a26648a2304f9362e8309425fb5e190759f66a99edb0408614540340deb6703fc844b301647b42a1480cbe36601f4a242dd851b3025160cd29118c5421c30,0x78c45b8405d7373c4419c0b587fbd6d36e2e60b8c60b22ea8df3ebd1f03310994f622954bd2fb533fd949313ef93343417ef81aaecf510ea246e8e0f54c8ba7f],
[0x2089041bca2c880d16b23cf462216930dbf914904e05bb4ee4c2a6114190b1f6c97f970f0709f00fc4294cec183d1a88005d4c003140a1504285ebc400976681,0xa2e1a07b61d848ca444520d6afa60a0aa5ab61cb8790267e1418a21201141a1821613e148b19d218d6c97b7c14d8ed0b25e00068f20adaa8e239cfc6b39da049,0x14922a1621d304285f09824b3758f6db162e9a3c305b07a01e35f54758403c1a1f62a902bb90052fec445313ef83140457ee93f0edb43551f5ceb40f50f8bf7f,0x4e73d5e91400f3d109e05308400609202180ea06e1c0404062041084ac774601b480044104a6221002b98824100cc93b6010121d024a42a9132150f0a6224100],
[0xf949739d2e073736b21cdcb6087af4dde80570b1ce3fa41ffbab43fffaeb2a83d600c0a450f99df4295fac26b80300f4a81fa9c81db628bcc6f76bc944505eb6,0x85f6a81091d0c008ffcf9c038fd36e1625f27579807b5e31615d196b56806c0a85e0e8b8e4502df411221793cfe9ee494ffc663ac5cf7afbe9bca4233bb8c7ce,0x778409000440050070022ac0030920d9898b44e000054484c2ac02001010906000000309060013d4090824185cca0b00011000300b4300020141e423826281,0x170802662bf304f2fb850c413d8cb2cf1406000b19e48171183c50282295c56f069ce8b3f2402acf2a56f711679625f64fb2abf0cfb43d53bdda240bdc6a9d7e],
[0xfcde5fe4dffb3feb7f27639e5fabb3e3847f9e8dbf44febe0c7cfa928522f77e03fdbe1c91299094ee04339024b227c675e2dfb7ffb5b8512dda9f1fd06dbd7f,0x4d885d90ce0c3b1f9fb262295a216134e879ee153865db5586ceb0adef7316935161d2a861e60844c492a081433112b26a4d7e183100acf911a4a10404252501,0xb63a8a063a23442000c01edf302cd8d913848a967ec5a40e79245613408c81648e1e01463209d20829c444496b1bd88d820e9bc2183843458d462b086a605bb0,0x4924f580e4087b0b846670004200092c81f9140040305a417600acac8f7a781091e156a949f04840c44220c8082cca0988506440200bc6069010800422076201],
[0x9600027401d384f2608993080d5cded387879a3f21cb40b06a3d51457c4d62099a8229409c8647a32ab4b35aa49b1d7cb5ae93a5ca721c056d4e243adc78d978,0x360826664a0b8cf91fa02edeea2cf1f1b225fa976fd5a61e092c5213618d6c032fe393071a19b20f3b34c400281701b4c05e9b9a1b30adff45e6ab08c4775fb0,0x23a5840971dcc80dc4f521b45f24433eec2361db16a123fb909a0a39431c008841617ee4c449ba4300eb1b3414c1c4019ded206fc4cddaec323deed3330d80ce,0x809a28621a0400c42018826bb0d10c0059889b64391e840487c3a14618403a90500004132b9605a8d7004003c35c39ca22111800368601004000110581926007],
[0x200c24101bf40007523110b4d5202b225d8a01c85e14e16ae592aa100410d9fec49ca8478119b004d50033100cdc0e8805a10822e1033512b0881e06198aa6c9,0x79d3739f35d7372ec4914ffd372bd2df5e2e8bdcb63122af9ef2e6bdcaea58985be269e7f3ffb858ec4f7f357fc716049fefb1e7f8301104764fcfde595afa79,0x1c800028a008012a0061c402082080421d075408824d8456100002826916201a08040f94e4008d801b2e480006c28fa28106c0a104204a8c83001200d920080,0x3020a214e02fcc2c245ea3be0a78d4d94a749eb5261b3f1a98ab47535100abe46b7f170c181ff5a3286400caa823d045204fd5c50838ca420456ba3862455a30],
[0xcf7ff1fbee287bd8ad4ee041aa56040c9271156389fe9a55130d19ecbb7fad65397f57ea6af00ffb13dbc8a7db70c3f3ca506e52168dcb475311c1c1afb50306,0x583ed3e47e2ffffe365060211208b0c9482400001904830098a24c80a12b81e7677d9240382060842af4a0496b02d1f5825389c20fbfe25404c29029e6c51eb6,0x5e045fe4d42b3fe3092ee10250dcddf101d4043211cb5c800a255dc7dd668564361d161910a007202a042082a03f290e501ec7950a3180011d562018c8671930,0x2060ac1221d4c015527110f4ed82232acc030089861021bef19a021020090a8bc000a8548619901c1170d3100480e631b5a10060d1487a14e8880f223618c4c8],
[0x3f28c62d1f8c8d3d2e32f4a6d266b3625d2ee1fe1a15d310018042b678dc16f009dfae9ca466a5c0232f7d80cadcd398dac742fc30afebea0ac2432b68fc648,0xa7ff8c690bf440d5c0fd83be45570f26cd838aaeefeea52f83d71b7e3a45c3ed509c68a5c0cfff70039b9b7e949ccfb92db13a27d68f56033b195fd3b6aa81ce,0xc90051900404331680145020800000044a08000000200001e782a0acaa6b1091d80245a04de04843d512a0480000103088012000204004441810102404006001,0x7893539dd5fb3f287f036d968729b2c3167e15c806007fea0c70e69285b2f57e2fffbb0f95299084fc0d1fb43cf6164455e2c5b7e972b112e6cbeede59dfbe79],
[0x5f927be625d337e8c4854041b78dd2df0426015a11f10365187454a9c2364a0827e06cb1f6766a483ac6535967c737062ffea3e0da701401bd5e852ad96a99f8,0x59007794a5f3b721e0abd102cdd997ef065e1429003a5cf17c79e5ea963abb7c8a1e69f8d9764de3fce613daa4a23446bdb2e5e5ecb61846744a343f5858f8ff,0xa084201261d888005b0121d43521220a260a60881610202a1550aa1001005e1a2c83bb44831fb00cc5e053100490160265a0007fe587b0ba20a80e17108da44f,0x3645066dc02b0ceb16aabe9dcadefdf1a1f5fff7e7cb7a9a6b2d5b555dcca166937d921c3889d7343b0d2ceff36b290c924ed78a0b31a8bd5fe7dae8c9f51db0],
[0x5de0dbe43407f7fc84d04023028b90cd782c6000c16007c59ce6f0aaa2331091676040b375666850ee7680496b06f1371a43a3c83a7847eb5d62910ce6727bb1,0x1441060f90270425093a8e6970faddf16bd4fe34f04b19c489a751415090e5e44e9e05593600053b290d4ca7f33f380e520fd798187004ab8f6751c848e219b0,0x12092a7debdf8cee6d9ba1218f5d96cbec77756b499e9b709afb414419542e8857613e08b09007a33aed3bb7f7e207c467f3cdffca3298a8266bc4fad14d9878,0xcf44718015d03300d2054d000d0622061402000b80f00035001c1ca882ae080a2000e8a2c0704a5400821758048014028db02225d5853d15b19805131028854e]]

theorem planesOK : cyclicBigPlaneOKOfRaw full rawBigPlanes permDigitPlanes colorPlanes = true := by
  decide +kernel

end CycRawPlaneW

/-! inlined semantic instance -/


namespace CycRawPlaneW
open BitplaneCyclicColoringCompute PlaneSlotColoringGlue CompletionMaskReconstructionMin E19AtomicMask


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



theorem lane0_activeFamily_eq_row0 :
    slotLineActiveFamily rawBigPlanes 0 =
      ([7,56,73,448,1537,6145].toFinset.image (decode 13)) := by
  decide +kernel


end CycRawPlaneW

namespace ToyTest

def decode13 (mask : Nat) : Finset (Fin 13) :=
  Finset.univ.filter fun i => mask.testBit i.val

def row0Masks : List Nat := [7, 56, 73, 448, 1537, 6145]

def row0Family : Finset (Finset (Fin 13)) :=
  row0Masks.toFinset.image decode13

end ToyTest

theorem toySolutionTest : ∃ c : Finset (Fin 13) → Fin 13,
    ∀ A B : Finset (Fin 13),
      A ∈ ToyTest.row0Family ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ ToyTest.row0Family, ¬ z ⊆ a) →
      B ∈ ToyTest.row0Family ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ ToyTest.row0Family, ¬ z ⊆ a) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have hfam : PlaneSlotColoringGlue.slotLineActiveFamily CycRawPlaneW.rawBigPlanes 0 = ToyTest.row0Family := by
    rw [CycRawPlaneW.lane0_activeFamily_eq_row0]
    decide +kernel
  have hobj : CompletionMaskReconstructionMin.semanticPairCompletion (PlaneSlotColoringGlue.slotLineActiveFamily CycRawPlaneW.rawBigPlanes 0) =
      ToyTest.row0Family ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ ToyTest.row0Family, ¬ z ⊆ a) := by
    rw [hfam]
    rfl
  rcases CycRawPlaneW.lane0_semanticCompletion_properColoring with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro A B hA hB hne hinter
  apply hc A
  · rw [hobj]
    exact hA
  · rw [hobj]
    exact hB
  · exact hne
  · exact hinter
