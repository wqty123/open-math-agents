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

/-! inlined width4096 data -/
namespace CycRawPlaneW
open BitplaneCyclicColoringCompute

def width : Nat := 4096
def full : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def rawBigPlanes : List (List Nat) := [
[0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x800000000001000200828800200000004000000000000900000004020500000004000468ffff18001000004000200080a2000080029400d809541bffe800300000040020080000000000000000000000000000000000000483080004302048180c8508080620080000000010000002a8082028002001200804008240880011a0020810010340000000002000214100401004040000000004047ffffffffe48210820180002615180001109180022400005000000000040000080000000001200109000002003ffa400040060000000024020211208008800104884800400300104060000200000142080902018000020400000040000000000000000008810d2131d800890ca164b300004002c0001008000002140200300010000002011000c301118056e00102010006000000027fff0200900001020000000000000000000000000000000000002000280000003fff092fc0140001002440f05c00002000900c848001044900000198a9b07c640a9379c14a53f8213c3f042a13480011001821101180108003018a000000008000000404244001121f17f826e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000,0x0,0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffefffdff7d77ffdfffffffbffffffffffff6fffffffbfdfafffffffbfffb970000e7ffefffffbfffdfff7f5dffff7ffd6bff27f6abe40017ffcffffffbffdff7fffffffffffffffffffffffffffffffffffffb7cf7fffbcfdfb7e7f37af7f7f9dff7ffffffffeffffffd57f7dfd7ffdffedff7fbff7dbf77ffee5ffdf7effefcbfffffffffdfffdebeffbfeffbfbfffffffffbfb8000000001b7def7dfe7fffd9eae7fffeef6e7ffddbffffaffffffffffbfffff7fffffffffedffef6fffffdffc005bfffbff9ffffffffdbfdfdeedf7ff77ffefb77b7ffbffcffefbf9ffffdfffffebdf7f6fdfe7ffffdfbffffffbffffffffffffffffff77ef2dece27ff76f35e9b4cffffbffd3fffeff7fffffdebfdffcfffeffffffdfeefff3cfeee7fa91ffefdfefff9fffffffd8000fdff6ffffefdffffffffffffffffffffffffffffffffffffdfffd7ffffffc000f6d03febfffeffdbbf0fa3ffffdfff6ff37b7ffefbb6fffffe67564f839bf56c863eb5ac07dec3c0fbd5ecb7ffeeffe7deefee7fef7ffcfe75ffffffff7ffffffbfbdbbffeede0e807d91fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0xea5dfe87ffbaf956eff75dfe8118600aabeefff7388d26108b7ce1ee4d738bafffff7c1bbefff5f7d9dfbfffffb2f81bdffdf4242e381b777378bf5ee3fddfffff0500e4d7ed3b6ebfffd7437348d3df3f6de9e22576aff7fff487c027b9ffdfc9fef3efbcff5ffffb78b9898fd2e87ffbfffffff37ebeed8a49e7fbf7dbffeef7d7f7f73bffdfdd88bffffc45fe2d0571dece9e6c1ffff7fffffeff7f9f52f76fa9fc7c46fffffeee7cefb67e7ce3f2d3efffffffff928f06df0095de63dfa7378d160e7f0ffef6e67efcfdfdfeff9fefb5ee1ffbf7fd7fcfdffffc9ddb2fec6757ffff923ffbe0815df69d3d1bdb8ec5d6737196efb77b74fbbfebfef33de3ffdffffbfffff7fffdfd9fdff7f7ffd7f77ffdffffeffdffb7ff577bbdfe7842eefe39bd78c5feeb0df208ffeb3e77ef52355f98c66a904c2f9ffefeebce8ff7fff1d6ff1eedb5180fffffffffffffffdffff5ffbbfffffeaffcffeffffff7eeffefee2bd77fba6ffd2abe3fffefcedbffb47feffdbff6fba5db77bffe7ffffffffbefffefffe6ff7be7adfbd7ef1a6bffc00000000ebd5ec95fdaefd679eeeee67cf30fcfe75fffffdff7dffbffbeb5bbf66cde000000017bdfffd3f7677bd83bef7dfbb37ffc3fffffffffbfffffffef7ffdf7fffffeeff3d18f7f1e419fe9d000001affefff7b3feded7f77fffffeffcfbf000a2000034607c088c1ff1b3f,0x15200118004500a91008a2000400800554110008c172d88060831611928410500000814441000a08062000000044044420020a8980008488800740000002200000faff19001204914000288880b62000c0921400d8095008000830341846002036000c000100a0000480007420000000040000000c8100103430000408040001080000080000000010000003ba00403804200120012000080000010080000d08801600000100000000011040000004040000000000006d70f920ff6a218820584002e951802001091981030202010000004a1040040800000020000200009000002000006d80040866020962c2e424613a29808a6910488480040010010402000020000400000000020260000008000800000000000000000000a884420187880000c64287300004000c410014c1000021c8a047100100001020010004301008000e000020100060000000000000000000000000000000010000000000000000000000000000000000000000001031240041801002400904422488400180000000041000100019008000420028108494003f8213c7f142a1348001100182111118810c303018a000002008000000404244001121f17f826e842000200000040080000204488000c0000000004000000010800200000000000000000000040000000000250010008040121280880000010030400800000000b8c0000004000040,0x6000000000000000000000000000600000c00000800200000000000008000000000000000000000010000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000,0xd5280d0003c51b2d100eb0028518600554100008c272d8848ac21f5906e008d00fff0106d0027a7f5f24a687fff00504392c0aa9a22084ba905fe406004a2a0397fafffc001266ff7de3facbf3f6f05de79a1400d80950080018003521464a007650c0000500a000d6d0b1fd00828859168603fffdd524fc04308514acc632c73b81d4be1bbb8bd910345fffba04483d703041a005220918922481c8c7081d88c016b86403000180681998543e688644018203009bfbed70f920fffe77c8e27c6607ed5baf0005c93debcfbbcb41be068ddedc4347cd71508620000200009000002000007e000408e84b0f7383f42561ba2e008af9d6dccea03e9e9801060a2202b00ffce999464dd3878009449aa0994026b0f67347d1d81427edc5674187882468f76287f000860c9c490a7cd120c063c8a04716431004302587a044fc1a29208e80ae38700060022411d8000dcbe48d9fc0d7b3dfeb3e003437eeffe0c0ac70222e0a9140000000000000001f7d2554c00010425129344db79d4481ec312421e7980e80083f75e0e06bbb7ed8863f5aff8213c3ff67f3bd8b93f887f3ffdd9eb97c00309ce49a08e72cc19883fef7fff67dfff17f826faeb76820e34217808bce2ff649ac780202063008d441280cbaa84351042880eff3d18f7f1e459fe9d0000025001000804012128080000001003040080000000240c000000490005f,0x18000004800000020000008000000100000500000860210000f8049100000084c101000400004000000004404200020000080000000000000000000000000000010080800000000000000002000000000000200000000030021800002000000c0000000000000000002000000000000000000000003000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000180800016008000400000000001a0000000000000000000100000000000000000000000000061000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102000000000000000000000000000000000000000000000000018200000000001200000000000000000000001000000000000000000000c000000000040000000000000000000000000000310000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000008000b8000000002f0000,0x800000000001000200828800200000004000000000000900000004020500000004000468ffff18001000004000200080a2000080029400d809541bffe800300000040020080000000000000000000000000000000000000483080004302048180c8508080620080000000010000002a8082028002001200804008240880011a0020810010340000000002000214100401004040000000004047ffffffffe48210820180002615180001109180022400005000000000040000080000000001200109000002003ffa400040060000000024020211208008800104884800400300104060000200000142080902018000020400000040000000000000000008810d2131d800890ca164b300004002c0001008000002140200300010000002011000c301118056e00102010006000000027fff0200900001020000000000000000000000000000000000002000280000003fff092fc0140001002440f05c00002000900c848001044900000198a9b07c640a9379c14a53f8213c3f042a13480011001821101180108003018a000000008000000404244001121f17f826e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000,0xfffffffffffffdfffffffffffffffffffffffffffdfffffbfffff7ffff7ffffffffffefffffffdf7ffdfffffffbffefffffffff6fffffffffffaffffffffffffff0500e7ffefbfffbfffdfff7f5dffff7ffdebff27f6aff7fff7ffceffffffffdffffffffffffffffffffffffffffffffffffffffb7efffffbcffffff7fbfffff7fffff7ffffffffeffffffd57ffffd7ffdffedfffffffffffffffff7ffff7fffffdfffffffffffffffefffffffffbfbffffffffffff928f06df01b7def7dfe7fffd9eae7ffffef6e7fffdfffffeffffffffffbffffffffffffffffdffff6fffffdfffffdbfffbff97fffffffdbfdfdeedf7ff77ffefb77b7ffbffeffefbfdffffdfffffffffffffffffffffffffffffffffffffffffffffffff77ffbdfefa7fffff3dfdfccffffbfff3ffffff7fffffdebfdffcfffeffffffdffefffbcfeff7fff1ffffdfefff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefefdbffbfffeffdbff6fbb7fffffffeffffffffffffffffffe6ff7fffbdffd7ef7bebffc07dec3c0fbd5ecb7ffeeffe7deefee7fef7ffcfe75ffffffff7ffffffbfbdbbffeede0e807d91ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f7fffffffdfffef,0x2ad7f2e7fc3ae252eff14dfd7ae71ffaabeefff73a8d2777151ce8a6011b662ff0007a382cfd0100a09b5978000bbbb9c6d1f55655df7b416da01bf9ffb1d5f800000002ff6d5900821c05340c090da218656bff27d6abe40007cfc9c6b9b1df89a733fffaff5fff292f4e02df7d77a6e979fc000228d303cbcf5aa343314830c4780b41e4447426efcba00045f397c28bcfbe5ff2d9f6652d537e2618f5e2673ee8079bfcfffe5f97c626ab818779bbfe7dfcff600000000000000188371d8399f812a450dfea36c214100434ba41f9722123bcb8320eaf79dfffedffef6fffffdffc00007f7bf709b4708c3c0bda9e45d05f75062923315fc16147eef9f1ddfd4ff003024639220c601ef69b255f66bbd94f098cb82e27ebd8122a08ac6077d3070089300fbf79f343b6f4832edf3f9c375fb8e9bceffbcfda685fb303e4c6da117f41c78fff9ffddbee000002141272602f084c2014c0fdcbc811001f3f538fddd1f56ebdfffd7ffffffc00000002aa3e7defbdaad0ca284860bb76130693de0823616ff7c000041810040000610000007dec3800980c42746c07780c0022614683cecf631b65f718d33e677c0108000982000e807d90514897df1cbde87f7431d009b653873dfdf9cff72bbed7f34557bcaefbd77f100c2e7080e1ba60162fffffdaffefff7fbfeded7f77fffffeffcfbff7ffff7ffd87bbfffffb60ffb0,0x82006000000000000000017ae71ff000000000000001631400000000086400000002200000000020004000000902a00000015251c760000c8000a11c0000000000000228000000000000340c010c200000021d0280000000034808c0000000000100104200000000074602502d17800000000000004102418618000020001000280800c400202267400000000192c28a01304192c00000000000000060a00010400383b800000111820009818318092c100000000000000000000000140000887000a000d000000000000000000060100001a0000002803000000162244013988800000040001700a000000000001000000c04000000000b0040040008c01c000000000000080000000020080000200880020000100200480000000000003511010000000a0110f201b600000088108c02002029946fb3c04000011001600000002900c1024a87f00000000000000020000a00440000005003001000000811001011d42880459002d541c000000000000a00000000000000000000000000000000000000000000041810040000610000007dec380000000220240028040000010200c0000000000000002004000108000982000e807d900000000c089880274410800004000300000000000000000000000008000001100c2e7080e1ba60162fffffc0000000048000000000000000000000f7f5df7ffc01383f773a00e480,0x0,0x0,0x0,0x0],
[0x15f361701c4766e91008a2016ae71f755c111008c772d84f5cc7489326086c58269a9af6e12ac8f1b60260a4e9cda3f4780a4b53d1c764b8e4bfc0e13caa3490000002db2b20f7f122c348f40f37ec20a6980f4d568181a4212b600bd04e6121368348106b04a11004e6467e403d378247214808081a411e6187380405200011002a0000c401306242000003127913dbcc01b043dae01008254005000060ed0898f00201010000019383106b8103200da0000800000001020000012200fe334008f0c8eef8e018078091018e220000e0b04a19f44c00060000200003e625d506803001206d0320175ce31fe2dfb40650b8250c27fde20060034058106668501fefc3fffe4012880c020646620e1f02390c280207205802014e04f0c40000ea255101364286c293507201b7f05f57a811858a807c29c06c8290ca8001b0013e0002800b400103e8a60d484000040e8000f2801b0047400ec15cc3801518201811703e31d0a05c6db462d95e0051073127ff4b0c400767097f1b3f8c4000c0000001a4100c90001000041810040800e10000007dac380781000eb036412804c81017cba4e65100a8880062042004000108000902000e807990c420003e0cdfc4265510b2044ed70384840000624000000010800208000001100c2c7080e12a60162ffffbe5001408840212138088800001003040a7c59e38a0007c3d773350ec00,0xea049e07e3b89916eb0749fe1018008aa1e8eff7388d27308318236c016302a0d96520081a5531060994171b163218098705b40424181b470b003f068315c26fff050024c44d080e883c97016048119b1965e03221562e53ced40fc027b18c1ec918a3e380f95c6ffb0189811fc2807c381637f3f36038e10a0807c3f003ff06f401e4f403fe0018083810004584a00433de0098041fe077c02e3aff780012f70001d0f00e800bfe001cef043ef043c201cc90020000120800000095de0040a6b00d1600071fe0f06646fc019dfee2020fb5e00313e6d1f80f4a013c09d808f06742004012741be0011c6011000bd88e45d25150000db713483b87ee80930dc000100001bfec47f3fdf98889f0002106a3d7d858dfa1e1eeb1fb073bbdfe10500efe09bd780d0ca305f200000000570610355f00c03c83794f157efe034601f7f57160bfcca41719f2b7bfff7bf17fff0d3fa07e90bfb13e81387fc0041f01428f80c0254ea38003880401ffaee8ced800a071aff800f680a4c073bffe1079ffda5befe04fffe6ff7b038de9d7ee1a2bff40004000083c5ec14000ae065126eee000520880e75157c21df10be8f7a895ba82e8d6000004013bdfffc070003bc102e24dfbb108f83b783bfe0dbffe02766f7ff8256e3e3eef1093077e12d01ea88000041affe25770996dcc5f477f7ffaffcfbf502000031d4100020008000080,0x140000800000000001000000020800200000000000000000000000000000000000000000000000b0ad0000100000400020000080000000021000880850080000003000000000000000000000000000000000000000000000000004810000043000000804000000000b000000000025c7effca8000020002001200000000000000000000000000000010af07ff40000000000000018305e3367fdffffe870dffffe48210000180002211100000108180002000000000000000000000000077095fec000000001188dfe1f8000040020000000004000200008008800104084800000000104020000200000000000000000000000000000000000000000000000000800400105800000000001300004000c00000080000000400082000000000020000004000008080c000000000040000000000000000000000000000040000000000000000000004000000000000000000000001000000000001000000000400000000100000000000010000009000000400020010414003c820343f042a010000110000211000800080020180000000008000000000240001001c179820e000000000000000000000000000000000000010000000000000004000000000000000000000000000000000000000000000020000000000400000000000140000000000000000000,0x28d730e5dc226052cdf10cb952e71af2836e6dd630800123150cc4a2001b662ff00072282cfd0100a09b5978000b0aa8c6d0f04251866204688019f06f919578200000027e2c1900000004340c090c020001cbff27d2a7c1c005cb48c69930d789a5301572824be0282d4000df3c73a6a978bc000228d303cbcf5aa343314830c4780041e4447426ca080000457296020b41bc07e0d8b6612d137e0400f402043e0806810c000a13940420aa0087018ba04c9802000000000000000088371d839948122450568826c200000000900169402123b8a0320a877895fee5f1cb6f7bbfdffe5f805e4b6601b4308c3c00821c45800e44062922315e812167caf935d5f14c7003164639222c701cf6bb255f66bb194f098cb82e274a00120a988070169202009c000f2779016026f4822ed038003051b089a46c8a80da4853830284d61b313501078ff8960d4840007042000072400e004c0004c078c0800000002e10005911d42cbc7fcc77f7fffc00e002c0a83e38e525aa964a8048608b40134e914c0067116673400a0719900401257100a500796c3800980c42746c07780c0022614683cccf631a65f718d33c677c0108000902000e8079905048901f1cb4281d641180090651872cadb0c1f22292d4b141540cae91d357000c224000e11260160fc3179a2e2be57bbdcdc87773494a56000000502a2840000703cac8ea0013a0,0xc0008c0003809904000600020018000000801000000000008a40134804e008800fff09129002707519002284fbb08010190c0000200000300018a0020008000000b000e40100226260c350400340d008270810000800000800100000210040004000c00000000000904001890000004002000038311100ec000004000c04000600010480031100100030100000040005700000800400000000200000000000000000010af07ff400000800002c0018305eb367fdffff800007fffe04014040240001201b0f00004024000280800000000404080211800000020000000000000000000000120100002049061101100000800e000090c200c600001e082002080202b00fb86010400cd005820804122011002000463041c00014044040000104000000300001f08000000000004880000000000000001003714f00000000000a0000800000c0000709f2b7bff8003c80008816800003504b3e041003441c2000007020a0000040000000000000001f4c014480040000012030459305000140100001a2800c80002050000000005680060108408202401e0140180003e00003cfc00e0078020000019800430c03800200842000e00200008601008200004000118000000d70010878000000200c800000000200000100000000000004000080000020000040000010000000200800800000000000000041001d4000000000500000,0x80000000000100000000000000000000400000000000010000000000050000000000000000001800000000000000000022000000000000500000000008000000000000200000000000000000000000000000000000000000000000000000000000000000000b000000000025c7effe000000080000000000000000000000000000080000000000000000000001000000000000000000000000000007fffe000000000000004040800000000000000000000000000000000000000000000000000000000000001fa40000006000000002000000100000000000000000000000000000000000000000000000000000000000000000c0000000000000a1fb8000000000000000020002000000000000000000000001000000000000000000000000001000002000000000000000000000003000000000000000000000000000000000000000000000000000000000000000f010040040000000000c04c0000000000040000000001000001000000180000801800000000002000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x17289b1a235d8ea93208f3469538e00d74d18229cf7fff9c60b3281dfb649150084184c541002e0a4f6480000054554720230eadaa2885cb914744048002200000faff3d80d3c495c51c2b8a90f632d5d8b63400d82d5008001834b71866822876400f800559a40fc79039f520828800040000201cc504d034308004086400831980100a0188098935c7efffba80483824b84128012048080000816097001d8b801628b40f80090860119e441208dc745f3367fdffffed70f8007f7b318820584603ed518629058919a5530356631c000a4a9041166920a88d6a010a0800908158adfe006fa09488de02c962c2e735e33e7bf19a6910488ca004001011040220002000040809000002036101400880884200202000061010a1fbac84624987c82004c663b73048860c9e490814c102c473c8acc7d60ff00cb020010044b81008080e8000f0500769f2b7bff800005932042960892022f031832c7caa40cac1ea0cc0c72b53000000000401fc0008712400c1c312525069843a24887035842002b20c1062198cbb04a0c06212785084fe52bf8211c7f962b13589011c81a1151718b15c31309ce500002008635400506754e4dd29f17f866fa6310da023802640882c4e06f8a8e0d302261b054821022a1881a6192604a840e1038f541cd58147d0000065c1d016c040333e8e8c10618deb7ddf5800408302b8c0010004af005f,0xd528051800c517ad100eb2008500e00554110008c772d88ceae31f51fe0499d007be84c7d302deff5664a687ffa44546392e0aa88a2084be925ae406004e2a07ffffffc10092e6ff7de3facbf394e25de79a94008829541bffe0303739464e201658cc000500a00056d0b07c20828859168603dfedd72c3c3430a55cbcceb7cd3b87ffbe1abb8bd910301ffdba0c6835543041a00d26099ad2ac81d9e70a1598c117f96ef37ff5a06838d9547e788644018000001ffffffff9ff81fe77c8e27c6606ad1bab2015c93debeffbcb45be068ddedc4347cdf157f6b5fed200109000002003efd98084089e4b8f73c1f42561aa2da08af9d6dccea03e9eb811060e2202b00ffcfdb9c6ddf39ee10964daa09944e6b0f67347d1d814076dd5f7539f882cf8fd76cdf040860cbc490b7cd120c062c8a047165313757f2597a04cfc0b3925ee80be38700060000001ffffddebed8d9fd0f7b3dfeb1f023437eeffe0c0ac70222e0e9de2000280000003ff67aff955018210425507319fb79f4489ecf96c21f7dc9e90080ffffbe7effba7ff1effffff8211c7f767f3bd8b93f887f0fbdd9eb96c31309ce49a08e72cc19883fef3fff67dfff17f826eaeb76820e34217808bce23f649ac38c202063008d441280cbaa84351042880eff3d18b7f1e459fe9f00000250010008040121280880000010030400800008002f8c4000004bf005f,0x2a5df28ffc3ae052eff15dfc8500e00aabeefff7388d2690213ce0a6d917932ff0007c192efd878ac0ff9d7b0602fc1bc6f1f4ac0e389b4773601f5ee3f5dfffff4fff00d7ff190c9f3ca70bf08803dfd867ede2a57ffff7ffe497f40eb9bfdf89fe37efbcff5fff6b38b800afd2e83ff9ffffc7e6eebe019e79e3fbf3dbffecffd6f77f3aeedfcd982fe000edfa6d2001fecfbe6d1ffff7ffdffeffff9f52f76faffc7406fffffeee7cefb65e7ce7c681cfffffe0007ffffe0000d9fe2bffbf778e1704700fffffff7efc7dfdffff9fefb1e65ffbfffd788f5ffffe9ddbbfec6772fdf000bfffe88314f08c3c4bfbaf47d0f3f9063dff39f4ffa3f3fff73fe1fd4ff043bfefb7f37df83fdff3e5dfc6f75ffdf9dfaefdff13f81f3bfffe79caeefec9bf7805feef0dfe48ffa33e77ef72757f9bd66b900c2fbffffeeffe85ffffdfd6ff3efdb0700ffffe07ffe37fff5feff5ffb8afb5c4affcffebe3dff7ee8fcfce2bd33fba6ffd2abe3fff8082fabb34fffffffed3cb204872bffe3fbffffe596fe36fffcfbffbe66ffba3fe18ffffbf001187e0febfe5dfda3fd7f8306ff07d831fffffffe7ff9cf3defbfdfef3dff61dfdf17f006e7b5fffd3f7676bd8bbef70bbb3778c7fffffffff3fffffffed7ffdf6fffffeeff3d18b7f1e459fe9d000001affefff7b7feded7f77fffffeffcfbf080a208003be87c088c5ef1b7f,0x8240e00000000004f004017ae71ff00a060000000001631400800000186407000042200680000020094c53040922a000f0015e55d778400fe002b95c644bc7df4f5002380000081f208035fc010d200840029f028008361ec3c808c0001fc0003f107edaae52f8000ffe02d06d5799d0cfe3c7c000ff02c1c659f9b2fbbff86efcf83ffc22e7e7d7c000000003bfc28a073e5db2cf4f96dadfe09ffbffe07177ebfecbf80000ed7fe24399c1ffe7397e3000000000168d2000008046158e01bffc00a020d06210007aac7c799deffff1b067ace817fff7708000117ef6629ee70d00800048601700a0000c2009781f43400e25020c9f001fffe0850c08e01c1c0f804081e03ff309c8103409e0dde2b987ffb8c7920ffce800013107be0037dfffc901680a3118f201b60fa138ff7fbc173f292befeff3c045f7fd79ffe123f4427fff3ffa4f8ff00000078b8126df21c00f7ffcad000070030013e3df7e7f87971bd3fc83d7fb9ffbe1c3ae00801a121e00088888d08000003215de2f87fffe510ac3200004a1dc7e1fff801a690000037dfcb8000c07e227fc007ffc2009c12e01c00e210263ff8c72fc1ff9ff788f3f83fc3e867df0090473cd89fbc03f77fff080a406070051d90691177dffcfa42ef9def9ffe1bf7ffe70abe7bafffe2fffffc856ede81fbfc881603026b4a83f86bcf7ffff3ffc073bfffffb00ffa0,0x2800050000000000000000400000000000000000000000000000000000090840000000000000011044d51800040002195040480000000000000000001000002000000120004000800000080010020000000000000000006e90221200000206020041540100c000040000000200c4403802880078026400007c00c60020000000000100c280061e55320103841a800002083fe06065c00100000000440de20091c100180000000000000000850000000000118c000030008000806210000800700008403d70000788800000000000000032262201188000800000001100000000000848000000020000000100010040000000e00800000000000000000000001400c00060000001800000000000000020002400210101000000000008f201900320000d0b8c070200201000000000200c18016000c0004800c00000000000000080000400000000000000000000030010a315060583001884000190991e04000000000000000000088888000000000000022a80000000000000000000003400000000000000002480000000000206e00000000000000000000e0002001c8002900000070801180000060060000100024980098022000000000000000051c90490010c6dc0840211c0d8000010066c3081c0280000017ce800100980040000000000269420148220a7d5967ce0003834371000e400,0x1000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000004000000000000000000000000000000000000000000000000000000000000000000000000800000020000000000000000000001800000000000000000000140000000000000000000000000000000000000000000000000000000000200000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000100000000000000800000000000080008000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000100000000000000001000080000000000000020000000000000000000000000800000000000100004400000000000000000,0x0],
[0x1f0f0000182003200180170080800070e00000c001a03fbaf7fdd807df000000772d04e0040061c0c00000137e2fa14100e02820c0001c0038060010000000002004fec23c800118000e0400161c4000003c01e0604000001fc40ff4001c0000070000010000000100013e020000201000000001000018200000000400040001080002000018254000000004c00033c0018005000040002000000000100000140102b0001000001c00003e8018000c10001000080040c0001000000000fec0000000071f01e07f060003800000000f80000007e800003000440001c000711888900402fef80fa3fee814300000e10002f11801000007efc0200fdc07c0f804360000000058000001bd0808202800028000780001f60000000000000007dfe000c000003f7c07900e780080e0000078000007dc1003304100000007fee000003fbe00c0000201d0a101c040000000003fff81fc00003efb3d0fe8658001fe000067fc08a00ff001fc01fc1060000000c0fb8000000000c1e4000000003a00000000000c0000000000e000000006c00000026004000000000001ff9800000000005c1d0600006003800200fdfc00f80100bffe018066fe0000000000003fc1f80000000008f878001800810000001f84020180c67ffe100003e081c097ffffd024e780000007f8e00000078700340000422f58f049c65cb78452cf0fad1cff,0x1ff60e01c0366c01cd03c11e0475f701f0600406702184f400408022018201f208200c000008081820b08a0080801c040b0420253c30080e0e1c0f920e034000090000a0000c100760000f01803e86080181fc11e0181a8a103c00bd00873c100e7501c7c06018000fe7e1ec03d2a03c7280008001ec70ec1c3f0380df800f801fa0203fc0139e600042f4c007b1fc3c801fe42ea003f8027d0000007ffe0009ae80008007c0403fea2006e4100003000234025ff33818204d5000001ffff010ff0007ff8c01e078038039c00001feff0001877e8100007009592c3fe21dd8000016f49840000001c00100800000700000c0625060000f810004000000820043849f0e0001fa0000006003401c1d6e07d003f80007e09ff5e0400000001f8000001000007c000182201061f231e08ff800700f803effc8eb0000003f8010000cbc041ff3ffff8f60d48400187c00000ffc0000000004fc0000000138240fe00837f1803f34070097e03fe004f000007ff1e000007fe007f1a08000001ff84003e00001fa020400007fe001f8001f9000f80fd8c781000001ffffe00603c00000fffa1c01800fe807c000dfc02001f0000ff00000e0099000000003fffffc01e001ff0000ff707000fc0017a0003ffc00000067e39800000fffc00003f60000007db1800001fe807078023f030018006038050870e260822001bac10f0006300,0xfe000000e3fc0007e00fc02c0008000fe00007bf881de61000000000032000e051650000180438060c040301106000000604ac0d8008070f0106010081038003a06c4030000d000388041f00e07c008319a1e002600e060146180000000080000300802202181e7f1f0000e00000558408c7fc57e1e00070000408007203c3001e04f40c001ec601da3810000780001c0002000d10c0c005d80ffe00f800006f6503fef50f80081c01403f91807fe7cfa1cc980200000e0d38000007fe0000000001ff800000201000001c607c03e0100007e7880007fff88f6a010c000e220ee77200a0780001e0400000238007f8023ff000400801ff00000f87f000100f00000000003fe00070fff80000700000008000c0001f8000000000000ffffe0000007e07fff800002001f00000040003000000ff000000000000000ffc000000ff34000000000000000000000238001fff0000003e003fb00000007000000f00000c8000000001800080000001a0007ff800000007f8007f80200001fffe00000fc00fffe000c7807ff80003e01ffe0003f047001080a0007fe000000001c007fff0000000000f00008001f000000060003e000000700f000000ffffc00000000000e007fff00000003000fe0000fc000003fdf8000000000f0000007e0000000000000003ffe00000083fdc00001e03f87c1d8000000000000000000000000000,0x600e31b241ca4a82320c3c4280085006081100185042008603b2005f804910000008cd103008480004000002004f853a80305140c59111107280e09802c00044004800101c08084001061000004032008642040002008361ae030c21834042c04080dc08068240001020e2222c180084000008000020800300020481008050800020b000000000025c3a000188921c0c4fe02780a07408a40c0007f3803e19300e00102c023c1ec02a2cf0041000000502024c54000329a000100380000010000200080082140100040606c7c7c0010f00807881807fff88f6a01100e16238ee77200a00181f8111600e840443818060071b0003002010001d0c0003c20c0084882010040208090000863000042000104c0000020000000a1d800f0007e0861cf9f1801f840fcc0f4129021190037079c080f08600000400c03f03c3801630034c00e00000004080012ae078c00e03f0000210000403001070300100253000393809823f346801b9e0bfe02af018018070187881806008112040e003e008070c23000e09d08838038060460800208e41008048005000180000002000000080000002033201001800002000200000000400080008011040007000fc0000fc06233607000f00700dbd04b1e070f3c03c21801f8003a400061001c310600e80000001c080401e0180000003c0808a214088d83bfa5d5923cc1006834341140a400,0x383f0020006140104c411800c0020a13873a28de70e048010780c0f8001966279000722c6cfd0b0ae6bfdd230000000c0240100080042842300240105e00cff89f031f001e341c180020820120982001000241a6a4d012c00004c13843c318d2985020010480c080621c9044c5040a30983803400eecf713cfdbd3b7e1f03af1fdf8007ffcee39ee00000009e01000200000040510d80034190ffe80000406606703fef50f800a0005400097827fe7cfa1cc980200004025380001c03e003e02300e1f01f0028009820184000180200300f0e001e06000000000002010481c2000000000080e0622403e018cb8c021084f800080423c7e18762701f1c1c81370914c00078fcf3f630ff21cf3fbadd9eefa1fffb9cfbe3e0000003f007f800002000000fe0001000002010640203e480000f7300083effc8eb03c01c0000e040fc001d1ff3ffff8f60d48400013c301c007c1c6423c8780c2384090e02180020c000307c00008138421b00000000001e03826187060789f0e00e0f003c01f07810c403f0362114c07c1f82883207c301863b73935aa61fe3fe3fffc0ffefc303ff1ff87cccdef7e67ffbcf1fc7f01bf3b9eff0e011eee1980f801f0003ff0000c0000000f00f001000080008030001c00e41e01bec0bffe9201e00299df00ffffd0e1f3b80e03e07939cfc0f3d140081200200000080000220201c8c360800120,0x4000040001801800000200000000000000000000000000000800010000000800022800000000401000000058478000000008000000000004021020000004000460231f400010202000410000018040000202800080001413d8e0001000000000000800000000000000000000000000000000000000000004000408000203c0000204f4000000c601da3810002000202010000000000000020000000100000010000000000000002000204100440000000000000000000005780000400000400c00022102030000080c0020000004000000000002008000000000001000100000000000e0000000000040020000000000800000000040000000000a3800000c000200020830000004701080040000060001000002100041ff5e04001080021080008068060810000000240000000000000000000100000000000010000810011005460000000000000000000023c42001080200000100031c00000100080000002000000000020002800000000f028668410000100001231101010200000000000090c004000000980a06040027861a018c1100018042020020000000000051c012000000020000000000020000fc0000010001fe0022607e000200004000008000000070010038000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x88c760c04aa2635084950c096ad710208b0c09063200000690441e0204c0000004000102800353681000045a87a903a0549c315a55d35220001082205c414bf91f485fc22008434812e2a435df898d2284010608aa00080400050021a009010089b7f07df8a64980600001080048558110c7fd07e60030a90018008380101830ec7800100ce0c6e1da381000c922062708043830e009073186500086c9fde2041ae800000008044039400099807fe7cfa1cc9802000004308120fe88c21f861133ce023c30406202101888140199c7ed70316074e8100000008012c06006e20ee772000010000654288114010148ea3dc38c0ee9869d8e0080001e40000020040001f47180c0030f90e4000180104176b8030004c18001ff5e044f23038421241320a10801a20118c0c8a0064300d57bac70733b280000000040620400200860d00a41ff3ffff8f60d48400000090e4031c0084443998d404002200190157e11401f00d0000104891ec3fe00001e08039a380029838184724c1a700c4223009001c3030940120d20c4385b1c6098651e002a480350047c81c400fc100303f241ec0f8a0000f08001045c101c0000c34bc61f12002254687e391c304f8071c0304487899107130600410140300304e5c060641846190001843e6c7268272a00000b22e398322ce8021640c17060248860148000a0c3b830804022002082108200,0x3080800035d1900000870020018000c30000229c809b2108040170800e00000084101020200200019000400075000000020000120042840004d0000004400025f0300bc0001020c9da4800002621000004400005000001044f8000020008e00600000020200127f8000a19100008019100002a7f00008c000000158b0e8244a2284f4201122010000045ffe000008182000000004060992c2800018020a08f06503fef50f8008804801c00018000000000203009fff908807fffe91440080200405c44004000000206afc1980000814011007880307fff88f6a0100001000800000021fe600008060010002020310003412000400049000003810800000000000000060812004896109000000c08000010400804202800000278111041800000c401f30760000000400000b000028000107040003effc8eb005840040c011212000000000000000022411fc8831728e000c003982ee702400004602e18800248f001b03f34000020000000320fdf29400c0000200016824e41012348c2cf96e317d4cf2000c36a1104100005b6180000000000200080402000300200403ac0e0030500000000002088420e19c010404892041fe000000010a0440808182030003080ea2382c4800000200001441280c2828605924000038420005a3c000ffffd0000000c040000000310e0000000180220c9000000000004000000000100000,0xf5709f1493efdfef100ea2020018000f5cf1d43bcff3d81ccbc7087326e20ad80fff89def10278751f092adcf9f6815c790e0a01a4101cf8c01ff218200a7bf800b000fdc121eff360c358c00376f10027dc18805d00010c1818260335ce60207600ca6c9922f27f9ce001fd0840204007c7fc38191100fc204044250e07c0034001038021110010009fefff1644001d75060e1a2021020c382fff0200100d098010000841fffc440401326020000030522fffffffff800007ffff2601e108c00009f85fcf2c6204408103e27e084008006e18041400000740ffffc0108100400005fe1fff3101007d4f1ff3c3bd44c0f86f4232f9ea01e700001d0a2200108303b1ffbe4010400e8e07c212041e261b00600107a4410000a7fbf0ec0021c600000036c187f48208010001807cdf0408019888c4000000401f80200801001e820a300000000005080ffffff8003e8410c030000003704ebb848088041e74044074e4e000047190044100003c00ff7d07e4c1644c8c89fcfcffffadd111c0400001aeb01c90003040000180005c01860000408202401f8944180401c00003cfb00ec07c220d210378106b4e0300fe00042000600200008201c5e0033100003c0000000f4ccac8f0a451f98755c108402097828781c03ffe0000000400000000000000002f549d1798007e338f8ea6e2ad10366f00000000014040000000500000,0xffffbf7ffc12a01ffb0ffbff95bffcfff5f9fff4303fffe320396084dfefb1f8ffffbc11f97fffffdff6b3acfafedc939f0ffeb1faaea7bff89ffdc6ff9bb43820b0afffc7fe1077e0df7ffa03fffadff7bfff71ff7fffc9e13f7ff4ce33e03fffc0ef836751ad07fff147ff7fb2fde62f301c383fff00ff7ebfae064d04400791030fc043dd38182fe7eff7fffcd0fffff9d1a7ddf0b06925201f6004201f8e9814013ffe7ff713809dbc6e3e8018fffff367fdffffe972dffeef7fb9fe71fec833ff7fdfff9dffff855383866210200e4f987317e8000fff95feefa329dd7118ffff7bfff79fe88310e7f3dff687f0bcbff9defdf360ffe8005f7ef3f73fe7e3f07f9f7e1fc00cf637efcff61f221d46f80047387df003f9fbfecef841ffd8310136fe97fdcfe70fff4ff05ec7808043e8c0f6d4101fffeffa080396001edc0bbda000c007fffff2b7bff8747ed920fe3ff0800352ffff8ffcfffc1c2081807878e42c0fbc680460041ffc519f7fe5edebfff77776034b0003cdea21d0780001aef53cdffffb5e2781f0007fe5d7fffffcf64b7ffff3f81ff803ff8003dff63fd1fe7ff3defd9c00738d03e006008770c0fc01c579960ff6fb8c3e7e0c3fc18c100f7f5ff9fbffae26f9eee88200305bd1062106001f4084038f5438d50001fd530477a91217e4c0377e9fcfd95f57c079435e2045c31fb9d403000cef40df,0x804080fc00001ffff0047fd7e47ac00a060fc0003e07a014008000071044ffff9e4220fe9f83ffe036f7b7fc0126201ff0feee032ae7fffbe005e6afbfb7c7ffdff000383e007fef2fffdffc0104dfffbbff7f009ff7ffafc0883c0003ffc3ffff10916fddedf8fffdf80091beabfeff3fe3fbdfffff00873bbfc7fd77bf87fd9bf9ff83ff39fff5c2c0b3fffeff000239e1aacdfefc7be57fe1fdf7c01f9f9a3fffcaf056f3bbf21dff6e3effff305e1147e820c47f7ae20a01ffffee73ffffcc00a020109deffff7ff8ffbf7bfc28ffff8777ffffff77015ac3fcdd9ddffff8d6d52004867ee80a007fc2ff7b7ff43400dfffffffefffeffa0850fff1ff7ffff8fdffffffff309c810ebff3ffd9ffffffe7ffffffffca1b3ffdfffdbffdefefec901680a33f70dfe6ffcdff9f2f473f8fdffdfffe3714bffdff3e7fe9fff3fffb7fffff80709f206383f7fbffbfffffffffffcad000070fcffef5ceaf9fa7cffe77ffc9e6f66e1ffe1c3fe80801a121400777776d0800003fffffdd57ffffe510ac323ffffffffcbffff801a683fffffdb7ca3fffffffdf91ffffffc2009c12e0180f1fffdffe37ffd6ffffbf8f7fee7fffdf9ff9ff1fefffdb67ff67fddfffff080a4060407ae36fb6ffef3923f7bfdee3f27ffe1eff993cf7e3fd7fffe2e8317ffeff67ffbffc8816030596bdfeb7ddc582a69c31cbf87cbc8ef2f1bff,0x10007028e0654000000000000004400000000001000002e01000000218000000393847000000000030c10e47f5180007e007f753f04807804ce000000000001f080021fc0001fc38400083001fe8223702000000000f83001f00f691ff12000002fa0201ff547fe0c003c400003f0207e447f802883ffc026400fffe00c6000000000000013f42803ffdd5323fffc41a8001fffffe706065c00000200023fffebe0091c10010000600000800007fc50000000000118c003ff000800080fdf000fe007003ffffefff800788800000006000283fffe622001004018000000011000000000c08481f00000f0300000100013fe00003ff600bfc000800000007f0000000fc07e001e0003ffff80000000000000020002400211effc000000003ff7a0191ffa001f7fff60702002010012102ffffffffffa000c00048008000010020000007c00004000000007ffc00000000ff0017e33fffff83001884041ffff91e000003c0000000000000088888000000000000022a81fffe00000003e0000000341fff800000200000249c038000000206e00007fc000000000000fe00021fff8002900003fff801180001ff806000010002498009802207fff00000000007ffbd0490fffffeff840211c0d80001effff7f881c02800002fdce840100980041f800000007f7421ffc220e7c59639a00c38353f1002fc00,0x1000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000004000000000000000000000000000000000000000000000000000000000000000000000000800000020000000000000000000001800000000000000000000140000000000000000000000000000000000000000000000000000000000200000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000100000000000000800000000000080008000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000100000000000000001000080000000000000020000000000000000000000000800000000000100004400000000000000000],
[0xffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000002000000000000000000000000000000040000480100010000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000240060000000000000000000000000000400000000001020200c0000000000000000000000000000220000000000000000c00a000400000000000000070001e00007e003800028018e00000000000000000000000000000000001c00000000000000000000f0078003c00000000007030c008000000000000000000000000000000000000000000000000000000400008000000000000000000000000400000000000000001c18190000000000000000000000000000000002000008000000000000000780070000000000000000000040003ff800ff3000fe18004000000000000000000000000000100240000000001803f30000001e03e3cc021ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffdffff03fffffefffe01ffff9f81ffffffffffffffffffffffffffffffffffffff7fffffffff7bfdfe7f3fc001efffffff7e3fff00002fdf1c7fffffffffffffffffffffebfffffdd0ff20000101087ffffcff43fbe1,0x40000000000000000000042000000000005800099002000200000000000000000000000000000000000000000410600000000000000000000002000210000000000000558000c1c804800000000004080002000000020419000000c601e7c3c0f0000000000000000510c000001801cc000000000065003f07f003f00001400091800ff80ffe103ff801fc0005020e10000000000000000080000000000000006060000010000007880001ff00f000fc000006220ff8bcf0bf7ffffffffffffffffffffffffffffffbffffffffffffffffffffdffbfffe0f9ffffffffffffffffbfffff9fffefffffffffffe0060e2fffffffffffffffffffffffffffffdfef9ffdfe1f7fffff8fffffc0000f00fffffffffffffff3fffbe00c0000f00401f0067fc3fffffffffffffffffffffffffffeffdbfffff7cffe7f8043ffff6e1fc0013f0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200001800000100000c0000601000000000000000000000000000000000000000800000000000000180c001e20000000001c00001f84020c18000000000000000000000000000002400c041fcc41600000000040406,0x100400000000000000000000400000000000004220040314000000000000000000000000000044000000000800089ffffffffffffffffffffdfdffed80ffffffffffffaa7fff3803f81ffffffffffbf7fffdfc3ffffdfb00ffffff39fe00000103fffffffffffffffaef3ffffbe7f001ffffffff9f9afc0000000c03fffebfff6e7f8000100000c00002007ffac03021ffffffffffffffff7fffffffefffffff9f83ffffeffffff877fff800010003003ffff9ddf0000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000800000000000000000000c000000f000010000000000000800000000000000000000000000000000000000300000000000001000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000300000006200000000000000000000000000000000000000000000000000020000000e04000000000000000e000000000000000000000000000000040000020900000600000000000000000000,0xfffffffffffffffe000000000000000000000000000000000000000000000000000000000000008400000000010004080180108ffffffffffffffffffffffffffffbbfffffffff7fbe7000000000000000000000000001022000000000000040000024001000000000000000000008000000420000000000000000000000000000000000010000004000e0000000000600101c03830fc340001400001807078700e1340783e0c000516de01ffffffffffffffff7fffffffefffffff9f83ffffeffffff877fff80002300c1c7ffff9ddf0180c37410000000000000000000000000000000000000000000000000000000000011040000000000000000000000000000000000000000000000000000000000000000000000000020100000012080000070000007883314300000000000000c00040f3c0002301f0e301e003bfffffffffffffffffffffffffffeffdbfffff7cffe7fc089ffff6e1f80163f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000004020000c03628100000008000001208a020e07fffffffffffffffffffffebfffffdd0ff2079833cbf800103002ffbfa,0xfffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000005804fffffffffffffffffbd7bfffffffffa3ffb407e0fce0000000000000000000000000000000000000000000000000000000000000000000000000400000000000001080004490060000000000040800020340000200db000000c601efcfeff7fffffffffffffffaef3ffffbe7f001ffffffff9f9afc0000000043fffebfff6e7f800000100400804010fffac000000000000000000000000000000000000000000000000000000000060110000000000000220021400000000000000000000000000000000000000000000000000000000020000000200000000000000000040000060001c00000000001ffebfbfffffffffffffffffffffffffffffdfef9ffdfe1f7fffff8fffffc00000000ffffffffffffff3fffbe000000000201000c0ffc0000000000000000000000000000000000000000000800100000080600c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000020000fc0000010000dc00006039ffffffffffffffffffffffffffffffffffffff7fffffffff7bfdfe7f3fc001efffffff7e3fff00000fdf1c0000000000000000000000000000000000078000c00000003cff000000,0x1ffffffffffffffffffa7f80000000000000000000000000000000000000008fce0000000000000000000000000000000000000000001e70000000000000000000000000000000000000000000000000000001ffffffffffbf7fffdfc3ffffdfb00ffffff39fe000000000000000000000000000000000000000000000000000040000000000000000000001000000000000004047ffac000020000000000000000000000000000000000000000000000000000000000000000000000000000000340000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffbfffff9fffe3ffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100010000000000027fc00000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffdfffffffffffdffff03fffffefffe01ffff9f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000,0x1ff000000000000000600000000000fffffffffe00000000003fffffffa7f8000000000000000004283fffffffffa3ffb407e002e0000000000000000000000000000043fffffffff7fa00000000000000000000000202001270ffffffffffffaa7fff3803f800000000000000000001000000004bffffff39fe00400210000000000000000100400004080240000000006064020f0bf077f3fffebfff6e7f80002020010100006000000120c40000000000000000000000001000000000200000100000078800063e077015ec3ffff9ddf0000040000000000000000000000000000000000400ffffffffffffffffffdffbfffe0f8000000000000000000000000001fffffffffffe000000000000000000000000000000000002000400200008000007000003b10ff34fffffffffffffff3fffbe0000004004020000000000000000000000000000000000000000000000830010042cbffff6e1f80000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffff0000000000000000000000000000000000000000000000040000000000161ffff9f80000000000000000000000000000000000000000000000000840000800010401000000081c000e4702fdf1c0000000000000000000000100000022007380a0c2881803e0100200010,0x3ffffe000000000000000018000000000ff0000000ffe00000003ffc000000007f800000000001ffffffbd7800000000000000a07e00c0000000000000003ffffffffffffffb80000000000021f000000000000007ffffffdfdffed800000000000000000008603f800000000000000000002bffffdfb00000000020000044420000000000000000000000000100c81ffffffff9f9afc0000000000000000001000208000000203008881000106420000000000000000000000000000000000604bffffeffffff877fff80000000000000000000040000092000000000000000003fffffffffffffbff000000000000000000000000000f800000000000000000000001fffe0000000000008000200000000000000000000000000000000000002011f7fffff8fffffc000000000000000000000000000024006000000224109001200000000000000000000000000000027fffff7cffe7f8000000000000000004800000000000000000000000000000000000000000000000003fffffffffffffffffffffc000000000000000000000000000000000000000000000000000000083fffffefffe000000000000000000000000000000000000000000000000000000000080000100002881efffffff7e3fff00000000000000000000000000000000000000000cf8019000000000000000000000,0x1ffffffffc0000000000000000003ffe000001ffff070000fff01e0000fffc004000003fa0010000001fffe000000017800000000043ffb400001000000000007ffffc0000000000003fb8000000000838000000000003ffff8000000201ffed80000000000000407fff38000000000000000007fffdfc00000000000000000400009090000000000000000004003ffffbe7f00000000000200400000845108800004000800000003052200409000000000000000000000000000000000000001000ffff9f80000010000000080000000748b02080000202000205080000000000000007fffc00000000000003ff0000000000000000002003fffe0020000000000000000407fff8000000000000000000a5040000000000000000000000000000000001ffdfe000000001000000000048100000000000000040000000008085080400200000000000000000000000000000000007fd8000008100000044400009180008000000000000000000000000000003ffffffffffffffffffffffffc000000000000000000000400000001000000000000000000000000000000200001ffffffdffff00000000000002000000000000000000000000000000000000000000000080ffffffff7bfdfe7f3fc00000000000000000000000000000000000000000000000001401fffdd0000a0000000000c00000000000,0xffffffe00000007c0000600000000fffffc0061ffffe1fff39007f00f00003ff001c0380003fc008030007ffe000e00007fbc000000007ffa000003800000f00003fff80000c0000000001ffc0040000001ff7c02020003ffffc0003800000fdfc0000070000000001ffaa0000001c002000000007fbf0000000400000000400000000002938100800000000003ffffaef00000000001e0000000000000001b48f80080001000000800118c785cc9802000000001801100000000000000000800000ffefff0000000400000000000080000000888f6a01000004000198f20024000007fffffff8000c00000000000ff8000000000000000003ffdff80000702000000000000000fbf80002000000000000000003160400000000000000000000000003fffdfef80000060800000000000094750cb00000000000000000000100c007b0700d48400000400000000000000000000000ffffe800000000000000040340000000041e00016000000000007ffffffffffffc0000000000000000000003ffc000000000000000003fff80000003e00000000000000000000000000000fdffffe00000000000040000000000020000200e00000000000000000000000000000007ffffff7f000000000000000000001e100000000040002007d02042800000000000000000007febfe00000300d40070024000000000900404,0xffffffff03ffffe0001fff8000ff807ffffff03fffc1f81ffffffffff8ffbf030061fdff03e07c001fc0001807fff9ffe03f001ff800204003fff8000c0003f81f631fffffc1ff800ff00001fffffe0000040003ffe0000448ffffc3fffc0ffc001fff000200007f0000fffffe0001800007fc03e0003ffff80008000003c0000000f60000000001da3d3f4c00003fffffc0000000c00000000ffe00000000000003fef50fa90c0000000000007fe7cfa1eeb817df3b80003df5fe00000000003fffff7fffff0000000000007c000000000000000007fff88fea53c00000000ee772922dfffff8007ffff803f000001ffffff00400000000003ffffffc0000040001f060000007ffffffff000000060001000000000001ff5e4c0000000000001ffffffffffffc0000000600001e00000000000003effc8eb400000000000000000001ff3ffff8f60df9c7c003c000000000007fffffffffff0000000040000000000003f36000000003fe3c0f7fffffffffff800001fffffffc0000000001fffffffffffc00000000001fffffffffc00000001ffc0000000000000007ffffffffffffff000000000000000000fc0000000001fe0000007e000000000000000007fffffffffffff8000000000000000000000000003ffe00000000000000ffffd0000380000000001fffffffff80000000000f00000400034043000000d00000,0xffffffffffffffffffefff8fff1f9fbffffffffffffffbfffffffffffefffffd1feffffffde7ffffffc7c7f8ffffffffffcf3fe1f81feffffc1ff800fc0ffff87fb31ffffffffffff0f7fffe03fffe03c7fffffcffe01fddd8fffffffffff07cffe0ff03fe00ffffffff01fffe00ff801ffffc3fffffc0fff81ff807ffffc003ffffff0001ffffffffffffffffffc03fffc0003fffc0003ffffffe0000000fffffffffffdfffdc000001ffffffffeffff9fffff7ffff803fffffffffffffffffc00fffffffff001fff01fffffc000000007fffffffffffff9fffd7c0001fffffeffbfefffffffffffffffffff3ffffe0fffff0fcffffffffffc01ffffc003ffc03fff7fffffff80fffffff07f81ffe1fffc00007ffffffffffffffffffffffffe0003ffffffffc0007fffe007ffe000001ffffffffeffedefd00000000001fffffffffff7ffffeffdffffff83fffffffffffff8003ffffffff00fff81fc00000fffffffbfbe0000ffffffffc3ffffffffffffffffffffffffffffffffffffe0001fffffffc1fffffffffe0007fffffdfffffffe3fc7ffffffffffffff803ffffffffffff03ffffe0007ffffffffc0007fffffffe007ffffffffffffffffffffff8000ffffffffff80003ffff00000000fffffffffffffe00000007ffffffffffd003ffbfffffffffe07fffffff801ffe003fff18eaefd23ff3ffcec3fffd07ff,0xfffffffffc00001ffff00073ffe07fcfffffffc0003e05ffffffe000c7ffc0feef91fe00fe1b803fe038384700fffe001ff0dffe07e4183fffe007ff5ff0494797ccf0fffffe007fff0bfffffc0001fc3843ffff001fe827b7dffffc0003ff837fff00fe01ff120cfffffe0001ff557fe0c123c7dfffff0007e407f802003ffc0204a0fffe00c00014020883ffffffc0003fffc510bfffc4180131fffffff0406103b042204223fffffe0091004e17884e0966ec31c27fc4218869fffffffffffff000800000fff000fe006013ffffffff8007000001c06c6055aa3fffe6200f140ded9affffffff800007fc0fffffff00000f0700ffffffffffe00003ffe007fc01485ffffffff0000000fc07e001e0003ffff8000001008193ffffffffffffffffc000000003fffa0107ffa00dfffffe06000003525b218affffffffffe000800041c8bf074f89aa96b91fc21ffffffffffffffc00000000ff0017e23fffff820018078c1ffff91e0711bbcbdffffffffffffffffe00000003fffffffffffffe00000003e03fffffffffff80000020003ffffc038ffffffffffffffffc000000000000fe00001fff8002000003fff801000181ff804041fffffffffffffffffffff00000000007fffc0080ffffffff84020180c00111fffffff8818000d9852ffca37fffffffffff800000007ff401ffc222e795302fd02c3c313e000af809],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
]

def colorPlanes : List (List Nat) := [
[0x62801020a90f21f3400064bb7e0000d1dc49a1756268603563863c652042955443332832424a6ab6d5d414b2cbb4f2342c3c24139eafa684d7bddaf71c8d0a6c585523567912d06185b038572bb4eb0610042c621ab1c0fc0eda368b44cbcbb6175e594fe4b28527fc7d84588b8aa9d3e0b034bf4d05e21a564725818beae0b3318a42c438acac3450887101ba1769319bdad71f7cc0a8b8c5a7de6107c181726194951222277cb967321eae8b6a5694c90cc8015c0457b0a1502379ded83b1329cdc316ded54c79519211e52e53fef4e48c68a56a19e4986401f167df16bd6e3a4a1c8c3a7d24e2ae0c15030e536f84181b6ee61d22e8b406121e2d2f6cf96c082d5e6f12673413c157d215ba441c35916d91544870314e1e93895029fee2dd6374da5ab0e43e205dc3186a211525b5d55be0002eb0edf63808a4568037738b4f959511c40a88076b061287cf961ade0c23f224022a006f2244c23a00c9710e4074a18aa93eb928009d8208c6cefde359bcc03100124c86c909a00fae1609838e28ae65f40514f3e42979c2900c0f4f3cb4c1a430774dd2140148c7e58209514dc6d6213901e4b48284d2f4043b20821476d9cc0d4794fbd418c2a3014519280648264700f48f60dc00d011a4104c86a2e4020111c23841648ac06394554111c82120108906090ce4604490a00d4b9424d0855268dcfe88440a035a6852207,0x7c57907a977d1f52e9ff5849a33fa2b485cf18071b0926008235c8a309198836862d77d1bee3ffe6c05c792ab04dfd9fdf0e2252398b80af8e1e0cf5b420f493baebffc8d9d464668386764184897e2395a5a2c5ba28f82d2120aaf920c865000036b20282f4b27142dfc0b8b1b821f9767ad35a015acb83dfd06a0741c5f4c70bf38f0ba7511c38b3fb05e70a3a18be2f8a54bbaf9344f074fa08c7d6e8f4014aca2002d885a3e2681b020ee18f4f6397f440235286e0b398e2c656a1efc951395a617292e8d544113000b844c98916aea73de5656ac19d8a4afccc6163ea57e0050ea0d469d2840200841c8015bab34cc3d2fb142155f1d5ac2b69f0006d84161976611a28ae1ed803c35d57bc2e360457de0167128da7bf4dd4d0e6643c83bc45e45905b8c84c042e9745ea62815176374d3effb1010f8c3802190404c493e98dc901839c5d1c6101a900ea648b20f826e1c5669c8224d2c02d6ed8f9493ec8010107557008894375246511001d255557835f8cc92354149304231a22a706590708272f8c81219820971c9512c6370ebd4b517775036b8c3507c4782d5f0a822d6171a533a1d628027a749d94071712b47e6b49bd07fc52fe6dc50c43a1677a59718bee2c3f1709a2eeddf03f91294b529e84fe12d95410404690a5a7ab65081e134db239f29b23eb6ced7b260f36a21fd5500a33844082035ae84cc75a30,0x8c770e7d3000d0040011998e98128fb261637c0860405fb428e304f80c5054b001de0420760132071396a7448114580a02e41c0728105514788042133c8c9001008f404645ac1ab02410d63b44c42100aa199d09006805c802305122099a8406512a40208821c68420a0c23d22408d901e80036dd82080a840030014b24018325ce2634113984ab0500370064464850474d0022248008085106b08045100626459a0a20c5a50470a20a3d9607309055a12132c21490c50dc00b55588910015220a30c21253020150471410000813a706ae100040c83320850311142110291048c46a104d938f0119420040064a18a004c8b2118496314d861cf64089110260090808208804c100b4880901c6b106cbcef08c448925458085a293002804365510225bad6118c8331272d76a8839acf426a03e14d1a0226988a05c635640bc1682439a27003b1f92eccf185ef5cfe08909111908240d615c7a088b10f46882210036500c20c04d180994e42426c62c48070f8430e020ea080b90c914010a4c180002005801e4006a92c5ec24004040a158c03417c2362f87c842c5e0f7d008c1424bc2e9c824127802b4239b588720f061442cfc00862516ad0602b20142cb300225db28094bdc8804c0010194151106124c8820aa1ec2c0ee005412101588460821c13e65000f985300098b34148c108025bd0a2fd04090af632d4fd2103dc148,0x4e05040203210200a1c008e52042543863b71680201400406d18b60ea4c4a9c1c200811200402082881d2c0001c1fd103480410c090a168120404a42097c5a000d23000933414f080004201e040354000000245040601101d00228000054a004048c70ca0824000003808504004b40c22c300204130080108a20841002c081081866a40624082b582060000190200000125820202a188900626202180a02254004368002002100402480040608344000904004009004020000202000808210e008000898020062a4129001a2100940c8032b38986110080ac2400048233130d00290443008021582bd204805130483000300820e0030a100054042ed8270e08087294000a12810442a82820210310a3023a4d8103250082002c1094800500100001806700c14e0000444040808080d80492c5d101440100010030001205d3440c0822000610020422000101040522013200120928081801242809720462800888526102011d0031209d811830000007b70a622350021a96e000000204842240d5008033190000092600280022221000020a509001800920a0a03812712202100120d48210538038000800a8d050400110002088000520008408608188e3ccc0055820400b30200084c42a84248100000000380c8241a010d11c3c03a0000240000002120252810122402c14102000000020010000d478104212000a00180],
[0xc4008e854301031aedc88fa3fb050d4888848dd4f508595c0b74810a26c00dac1de17c9043db88b8502236cbdfc0dd964fde1131eb3940917a850e0ceaadf86c4841be103abeae35ee50a06b227a31ee8af8e97971230b97f7dff7720841ca52685ea003266179f4e310f482a5c209b07aec343adf67273feb318b13e4c312cf9b148ade9d53ce394acc08f98a08d5ed91384a51631248e7f0528fd1bc0a9ef713c9857800fa73ef6b8eaa803e0651e0dcbfc68e1e4cf08da5ae7f172cf3be5bc6186281f136c13d748020f8735e3df2b9b71d448d53619850443c3693149d65cd941e3eec204415a2228232fb5d5a24d5cdc16a8290445ff2747b74f1800d8b0a3c54397d16f372aa63dd97fada44a34e3d4e76540107e4a9a0c8226810449202e40f7b47798dd17a03a184e05a3565ab51edeedec30901a230f3530f0208c5e9d5514038c49e80b6adc0c0ea540220e125cf4a0178dc7c282729dac15931cf9c520ea1251a16424a6e804c65fc94752d19882954339c49920463aa8001eb9e6bebb5a0d80bd053c6f3d200eea6ae0d0548aeabc91242420c1b048016fd1ae129ce71e5706b9d4fe411a5ae7ff0b7862096509ffcbb96b316486eccc9a3a1864e005de2d428b7ca6dc51c411707b283967e2756b1d013206554b481c1aed57eadffbf08a1366794d7217b5d47b0c743c7f05630e303b207799ca4fed17de5c9,0x74a86000d56ec120cf06703238f5054048d497a820c87f58abd748a202500404106430403a50001f1a04b552f1c40c8887d2391900150639a41e660a8093006de04147f06932c4f3ac12d46a107425a197fb7d390006db87f0e42740624bc4005054486820408ab4406103bea8801d200aa93426e7269bbb6190684cd028a5fecdf543c5219b50342b0705f443644478a13847230b140006d47b2f014c0682500beca604607262db46b1ba0452084994f54fe4000f0c9a07d0a247df08f33445c8706093cbb0f87863a43008530dafd03bb11c35a44b008e084acc46701c884858d88d3339004435001600326848a806136b412096350909ea96603880042fad0b14280916074ef6582440d3f016a60cf6a3502fb72093a9aa938e13417845c006c26304009031841645ca88999cb5250ae962771e8344000a8c805248041e898a152681b8830ee08f7846e73328884951aa01c411685c5a0801a81e485dfb0f5a1008214574684b44a707ee20ef96b10b7180795766002b812502e289119857421a49f20e1b418ec30175d8690534092136ba2109b268d26f906479810b59696a2e0da07002bc6c0b216044021692415828ac0800c8002100895056aa4bbe1ece1e2982dfd40b047adbe06205f40e0acdd215686ccefd6a11151bd010360e08201cac08820647ac03815bde84b0c7c165a15e72c3033253298c24121128c548,0x418820022310001e20c80059132292f46343118b0a402602f48a8bdcdc0428090ebb05bd23b076304a43c294c069980102f10a5894824c11478428b4d99440ea88a04c0351000084080002049495aa03b40282c40880a41be2f0508898baf7a1500aa45736020c001e170000273e720d6042675431d6598ed41638900080e08e09e946a43102864a0e2085422205c6a078c00304808092021c6a2ad6317c1010242624240002c6021c48349ea18903050380889100424427fce2e670810ec36e3d88803164580101e4a432b00c04300c0c0c02b9310b0e030f1fe0658330ee32352203606c079000009402000307329105302680085610e42d441830228ac43000a207f0181ce1008a122228150490402402110b0062940054055e413001e215f70a0000b042f31240087af81305183adcca0a8220096c46000618508002449213b46e832003a09c0e004f0026241309089b7c5848152200f20294808080651000044c18002118e20482abe800009030420a0312439d2d9a041404001a703249601188888701411587202484842042b08f8173611f55a910150470a9f90d1629f121511127319fc280020a508880050e00912c220346c17f10412c0160d00102a0e4a00021d0fc16001610bc0081988153840088020008006040080024014801a88205560009b5030070a48008082a3800010000004a4542c8001a1862520200,0x8578078103105841011900288d51009862062230300001f5f4902444bd25687635ab80e486ac18014212c060a2606f42d01926722c52282812051132529b182209a12888810e40006940291e04050ec280400a3dc9104480d0b067396e139b588751a188054b1e59d0a28c6c818e55e0097c82bc81182011024d14cbc1e0040100209494e0420429433f83999032a4b0593d88c104dee60a000540284e006834003401382050010500088029a9136905068365240028c8803098027810409b003d23340048a02201811014621800406828221c084004f150400009a1cca010d4acdb04c903c08a4f500385ec8a245ed8a04b77beb886aa1c1a300878313c2c03403088144280650242500aaa048682109450cc40e902bca5860309400d0a3ece040c180e12e006a08408541e26b80122002416c7c8a000015c0090a2010c809440180101b184910000fa0021000113280502082162020a184800b01262a008a808dc1380207802003500011435c03480017b0a7ac220084504898c442ea04028002072568f680080081520440102cacc03c001060a28681209118420000451082c08a1c1a0a021000892909000390880600002062117000861ac3a49802c03c4c33df8d2406432109800302b008605088019b441451654e0004169080322402040000510030008000c8042018552042401c02151cbc44011753510127200306],
[0xa100e09ab412c496ef0e58186ed22849674255b802c8265fd5af19cde0a7b7b43a063949b878375d25e88846db644672b0250a45cec06e0a3d56a10b0b7949edf73f4d1e6196b28c8ca2364c15a402a088d1408058f6e236ddf98491926ae9b55ea42c5ed1a69fac99c01743841c546f24387fc800b48c626455518c546ac400214cf7033812507714977a8aa520637f4411afc54f7279736aa5b70dcbf28198f431ca01598740151b7b640385f480041714890d15c40849e90128037e0248a6033d764d5e12bda4eb56fee1994fbef8832fefacdf77922649913016e3508ca01ca81cd320b2cb024d94bf010616a880e7d37da0004fd97cd40a8c38930c2ab3208e5fe3e58e0ceb06056924246424d77e23fdeb9f669354e5ecfacee500744ee3f2822d74534ea42cb280f05712191ac0fd8400c0299cc528939870c0a81cbb513b813320941480467bf93775a55b564ca5c1040a9403830ec096e246b6cf04c88ec6b985027ceb151223bae093b8d0d6d8228434c86ff99f1a06f20515082248018d925429e39006d4e5260cd12df32bb728a10a680be8965d8b5487717c7313082201cf3ffbfc342a0210c21400890a9301d4342ef84d3ee2a541913a1ab225269460a000c0d4995e82dde0f62408b0f19df7e6ab184f002517505509d0070d7d973ceb4f9fb944d280834b55eb3ac81d7650104b43461104210027a74206,0xc20830185db000d3edee06367fc225011242120ff45d7cd77cbfbc97418e7e77543e80f7f1d5047cff406f2c429fe662f2f5c882df5fe45f33e3fbbdb1939e038d1aef3ef9e50db0fa4dba06162b6b286a2d7fccf0ba6fb1243d13cdbf8899a967041efc751ee37f8ade5c478560f0e51e0af0052ffec49855b797ec434e352ee79ad7e3b9ace02bfd7bdf98829616f7692f2014a9fcce0d19721826539119e9af18ad0d5f5faff33fa17449602aeb711ac7f05dba0f3a8469091b98bcf73747cbc65ff1285bc59e889e4ae1f1f897d9ca7dc3ec53061e2f0c440be6100858aa88c01f610690acfb64f44f890a4a001c75c8ef130ad1a759a41b6dc27e74301bdd678aca98a788ebdc9335bebfc7c09a9fd2fb4704ec8ed2f466eb26a080110d740880be260ef9accbf9f90e948ca46ed3dca287c178dade76646d9b34dbbea297869e0e5ce30ef39a521fed11271396a3737f57697bfc7bfb9b9ff10074c73a98545fbf3e956f1900103272031b236e1170c420dae82cb67d121146e27f170e47a9c6148cd69a8e6159419aa8dde9e2f283c81d0004e6be9915432c3e73305a1ced021616a9631563ade76cd61d008adf4b81d4bda669437be1260be51612eab676b470a1f084e560750d96cd49b32326f624da33c81cf4167d394e7a51a97b1de0ed99d5dbd281ee8417102cc6ce4a25a387ddfa385b03ed8a051ef37db9ee,0x43029d620a133a5b30e8400426e857b9f4080947302783900000c0202331b16ac1a739b11284040480485bb8226bbd1c44e2b3b0115a00e3c02536e0a6e0f4bdf22b302096640a08042430a4403f1fdfd0672b1e290119b2e9c1252a664486522002b20308f10e07b16cea321da31a81f945a499c11bea4f9a22a3030b85c115460945192a414d8c900f28197cdb34c04886e81ba389067f208c84485d088ed24115531044529844c0a4603f215577672f21c2b236b6531212c908d3d23d9d5a9ea92ca802ed46be1063f59f8844860010428581060c0cc50523a5dd0df7fbf6fb85e0206821a1d192a940c8b1b95f7a311f03796521030872c9d14ead93f79c1e7d20de4a577110511ac0516f1b160109db18d0418ace09064784ca9aa519813829d580130cf0cb432d920180d605a65d007b138003629e45a9832d2f12c05ca625cef005038364b9ad87304a024c04365126adf489b444f35b34d9a144b8f3833224a2788aa00f280d95814b44f49d251b8c51cc46b1160690e829fb86a6e3a20462e018c4346036008b3910b4e12713fdd148f0ef922106aac500788204c1280820720142a440a4793083e06298d33e2dec01507911c0d1c80f78069e4148118002663a5f8c3b5f217f00032cbbe70407cb0d18344241f5a0202520418491e81c2d4010a420c7a874a510249215b455c28b68e921b110c4ca9e4e54c0bc30,0x24086018d5a9c104cf0688788020b040004b12800c80042c82446ad09a86420888588002a018485a25053041c41010059b0a484aa0a0168020120c42400622520050c917451bc520591b0411e010f403300014e1d014c00102227ac0093b440819da05cd5a4a00684433818132c1ad30c3ca1372b48002a5e50824b8e0883ec208e392d483ad06c008e055e3c369c01037f0130a00121000996b0bf4227834062442a05a82a8420b8a0113b44c0b009a504c34ee0140a9c3bf74e46c000a802c304241105d309001e29c00381631490f41ad027b11ab61328082960082092640204c5c4d93521c223c5484108941d3870400d0068a00004708e406a040e40505c000d81037f032aa28a8208bd08c415c562ca725047100b2109025247137ca180e03014388200254044627b72049505822a0188816401140985274d6d0600780595a600d60a455932452480a345424fb80a6c968883200230824cb0ad00027006700010000090860c0c3227b1c1341219043413803ae40287902020318716944f5d610160703c983d82a04c72e231a4060002a300d11504e489438940101823c5431c26124211927c08496501abd6464c1e03022ab8786200004701112401a23aa903180c0207806201aa0b418d00c0cc1f816a202da5c840301896a1a843f60308040cf6c5bb76001802002086832c312010000004004a90834000009004187],
[0x587dba0572ff64e4cfe729ba3927b27861f9f9c945c12707ddf3a3517d586107f31ca19c9bceebd5ed312071e6f6f2f6f6d8a6f42dd471b1a7be3a0ac0332f84e8616fc7f6e104c8332ed6106af425c5756629a20ea1dbd32ec506f0b423582d986c5fd2cc949459b578303ba14c260b8387c891c4a9973c8e1cf97e39aa72c05465d8771e6262a7c3e09d5bae5667e2858b2251334d3fe7d765883babe7647108c1dda7fc52ff7ef41680a4b4536ac61b5b6cd0f0350cebbe54ccc1566870f4020862060812d13e93deb644c36d7c51e99335b1097fc33f8dc60a9bf49b040503754bf12b0161ae87147c88bd0ae9aa14b4aeb9946db71d03db85fabe1ed4d53e65aa5d193028fca3a3abfe97dbc2f4b1bab8fae8feec9f5e9daf3b5cdd82a52de02ded9486bc9da4d0343ad855a975026f44bfa9c6bca9a2ffa7bcae428bd762834efd7c65729db96be706a73ab7bb0e4ddd43b11e1dc920c063c7d83311e8f5aaf6d7164a89a76bc9dfb320e0d91030d378f6bf05f79e347f46fec573172e77096bb88cfe86f244cc7af7e16905fd2c4813a41ad4ed5a511ae06e1674d09b9249c40c16525a24087722dbba8ff7cea316fb9d26177a1c42ad7ac63dd3c654d332f88b267baf696efb642a0d8fbef7cc5612b76af135250ba75bfb963aefee07dc00175b42086b2bd46188ac939765ff9f51c01cfc87b51d320809627519a0,0xc0008d002b225e9bd9e0d000d9cab77a78a7e4226333d844e841b70a7903dfd2e71a4b2b42bceda3c66d53f12ecf3150a40af33eb13a0015a7e47eaa88568c06fa0b2f5396497853398ee4e52c35bbfc60b7b69f4615ec56c1d2e40b371460704ec1ffadb7978d79e5ec203c36f7ab32b5249b54cfb850560b32c506dfe07333cea518948dce6844d9e065527473e0318c52634982b914ffeca280230796137de595e906b300d57046f5c70c789fe555cde7d56e0ebada5936f4a9f990d724c250110ea24ceae9b824b961077baf099eb9d19b3e07cb6932b5a93a9a85de766f2be067d02912bdf9d80bdbeb71aac6de6e553871fbf18a5a243f580e0d8dd1093c4325b60cb61cd48a4be64c24a1c66e81073f64e69f8ef3b697fc78cffaf2d2dd4cb39cf9cc739fe7f7cebbee9b2c0fe0f4e4d70269f4a782eeb218ff13a255bcce07534c52457f0767c6fc8f3c9ac9365976e36b9b5b98ff7775dda8de86b172d6cc8f7673a4b2ea48a5d74e68b399c001c452dc8bd79cbc99e95a56ae5f1f4a15fec206dc2aee9a1e6482bbf670c8c5c0c3a05bc870bbf506bf386e5994de39fb53a630565c6f4f190189aa87a3e77d2a6c9dae82932df04d7821b455f0c8377a2686828aece852db78d25dc9fe6b45571d6ab49cbc7a026c9483e0392e3f8540ea95584dc884fa959fdc245e8eb36de65d27f9213a54755a8c3a54289ef9,0x875b076877810e08f91ec3618fc81584a4a26804ba2ff844280d4ca3c3a9243819200c81670e140242eca04d9ea4091d8c043100412182e83fdaad0225813200883e2248af760879843743ba2a18522b94d44d4022cb03c0cb0f4657622785405f09ee06577eb46b58824d786883b4ec24fa13c4eb17088970e422dc543cb33a8b882f1450bb4e94745cbaaf318d588401a4972b1f3410018d2e511a281cc78afc302a9023a0042545a8c04015eb9122f8bf455c81459b0f301f91e8eabf9788d250b056fc010a0781438592040204ad94886239ac357b756b1b25080b043694f85d4c8e9c2a929d48e28264aeb71dc4a21c703277e241010404c21101000a390392000742efc0242c942c1348bc684152aa1df130149284a148038056000021cc39e100309042600699dd3069ec0708de80690201cfa54582230ca185f85709de06096dff396d607a3600c852d8b1a4c02a415a8c0105f40225b4740c214f01c83f20c58358718144b87851b3782cea1727035306cc4983820188d3b684686cb111542d79860600a28518e1944821ab51b5b44ea46182820c74801480810449243120509e2f62154005126a8da4f8bac6c90641746b64e18538c67b005201caa7b1269440d04004200051d1e0460c0402704e84387c119f0c2ef82c0ac50e03bb7eaf22c6f98a4442b252381010004e88381122c5c43243bbcdc7c7142aa7c9,0x11a03887007ca0e10400389532100882da1517c7119001abd700290c0c125b648c37c0089850b1e4991253b00059126070150a03565f245e4005c2e84076cc9105109dbd011dc1223ad93840912fe910220b923de01068013410988898508d2d21c401f1a8080290a075ea07926c118080594010242afa63db5990a2a146cc8c204804094e54341a080347604470136c4e754060ecc02aec30c90064c549086110a697655cd828c192551afd2204188d05401a837b4a21e4c5a15c162440e04c096f0f69124ac7d12aa8485131a1a2606c6b8c06b28a000002b0da615869c013d0aab27ef7f44d2011f52d13521cc21308ca860600037874a8821f6c007d6442c0e429c899403d5b13778060074317342e1100080b68202b47f6cc3e883159063145424a03333507b86201c30502ea11196113d98010027a405820110a0560e60128a60080c4989905883831e46502099b97b0845354ea2cd00840a09742d0183240c418cc8558183f50060051805106ebb8788c71109e142c76460909310052444229468630b8564120c3182fa4d8022a426459430c7b3c310345cb3908798646889f18297984c013fa1090223a095131e1106081680b0c2b81ac8864a99621008ed010b305205bc477082c29802010f78b200b0680cc0016d127d1bd3030941803157c0cb650bb1062a4c080e1eeb02480ec5800094808401012042b102000],
[0x4f682d84c67f806bb06d147c461fe31e2e3e2b8320a78afb0649ea36dcc09fc195b84b526688c0a1368b8e0fb077a885ad59769d66446104794c3540153743acd7527d189470d331668521c0abc0406cb01e9c8011c7334005e9088fc4bd5b8be0122b0fba6afa67c00f70220b9d6385a301842179105519324d07459862cfba3c372cef8d1725187f451d68d8819decb651a8701fcc917aea07f5c3925f0ad76f077edc08d7229ac5326571c9bb9b63c8db7f719cfbcef8d5cb817e52edce8a275cd25e61040300ceb17f770e821c1fd3877801208c73fad711bd04c3d7276b2e1fb2e23f0e2640254218ec2aa066cf21bc6132ff002174bc1a28036ecb30628c1fd808a0f907d97d9d90eb9feebbc8d670a26d8974fd0953e058059d524d7840401a087d04b2b2b8f637d9cc6fe8bc6944f17afc42c1062ffc5a07c56e874f9192a6bf062b21fe7ab711dd181762eadca5af8a57fa0dff65c991c6ef0134da86fd3cc337540026902be64e6b5cf88300655737a4b28a2e4aadaffc3c9a4f978734804f6f17fdd9b9b8e29e7cf72ea51fde3bbf4c4f98acfac061d7a1ee351ad10c4c1b38890d818362d407b10eb3ac6e1a2f227b5507a3c85a5caf02206b70fca02adb45f6ba22330ce1180682679bfe4b7008b664e2bafc1149d5849bb37f0e2ccbb3177a0f3e2279c137f5bc61d52333bbc81cd1c0ae0e6d5dec55e53f36,0xc10885a3444d9bf0f8c2b7dcf65ff65d99d78f70cb9fa753b474d7b995c91935c4a6b19d309396b5d6d3543ff533afff4204c32d06d0d8376061375bb5b11f91174669d9f65e5945e59f1dfab9d2130146bbb9f75dda69a1b71b1687ceb41bc7c29af2a5d832296fece81d6af78c96e526dd3c8b613b0581db173492733386b336817dafcf4c44cf5adc3d4a1ed704ca61477c530d5b11f5e78430fbfe7170ead902a2511f55384e06bba9175f75869a2a0f7a10ddcdc06a03d7565602f67f4eff1c96cd2406fb70e6d61daed2aa9c19c0e9dcc23ab23241e82ea82ced4c00612025228e860eb37ff2d0217d573b8fcf296e01f2a14b515125cbc037e67dc50fd9f1a39eff19677fd6750a612ccfa8a190e1e3abc12c0c08b3db66db9b17ea060015aaa06aaeee34aa33f99142f78fbaac01a16e5c15d37865a95caee4d17fe69278176e79206a07baacb8d8b82f3a5e2aad6e17efe62f266350efd023b6a4395f66e5363dd0f9b4a9fdd02ddf706f164060899b4e9e43854f74589eb1f20727865ea5e013c6e5d7629e89ffddef845c5859b1b4a6dd3d79615c9b884c76e85ef1238f9415f21a759b58854221a8b92a3c1cfc01ad19febf3b93beff75a06bdaf9167aeea7e2463fd15d15deab8e13c4e07978bf046582059def54c5959a1699c2c853adac2b77ee3966c44eedca7eef89028983ddfb3e7523d2d9f5636a6068,0x3287249800910c41060c8a24c0800aaa804b0317510841035864382001e6684852804782a947234a610c2184a12b362734a0e028d7a9da190140d001fa0092022d453f0d64436408d8a9a20fc518ac6246a021309100c281100096119d72a1085c06053826b14b122c027407140812383048c430b70604d7102294230a84983eb558048b91eb1f762536055ac12c16612d280d6d219083001699c201806401206f4d79a28088408899046082211344c717281892a08580a0bdc04e86020635f1c1070ddc10d48211e22c8a84d59068d28f9a21927240ff5d90c1e26e7166189832ac038405502c06eb2c9e1660453023f4c45e8a94b22d020230270745140c001983050190c0909143aa3c00010449b68d8cc6395e21037d48ca21540039c60f6fb24d43640e31456d14698e3ca07234523a4c9500300af0d0e4c2555728160bd37c5f2c98b45a0883d81e37664103ab1112d8e04a19803c41aeb22e5e493b5c180850be3aac0cc80020cff2851d20f0b1ba8440b1419140f51b754180158990625901c05cc02680184f109c43141038640709cb138a4f83d83a114054b3f06506cf1092e0c47626acf6329c4971ca198b6d8040d86f688108885102c9b64a4db220a872a02201242f1c4b2416517a122820f076c33e85e0139ba4781f414806090990e4f280752ac7abd0c16b00029801402a0032cf4031fb847ac0ae3802cf,0xf52f8222f78276966cb230412ec7397566a4f0a88a14540809190785cc17f6ac8c6a306d0530dca8995198a9009449d842bd0a1328390668f4b2ee480631447e08b8c0e40b8581612652cd1530e4930c901d5cc04e39314c611041422185e210a0c15c9140819458d02108fdabd704c01836589440bd9308e9ac822ce1ff02c441eeaa047e80c8094a0b621409f3839b506ec1123601028dd064277a2608e84410d205485a7205427a1e1605ec64921c69e5e6c5327834540a2b80f809e080320610a200c393696905c204102b6245c02474c318c9d4002607c403c01ca014a68dc0dc1112b79a80141cc123160cc8a009302768080594ce3e0e850898e8c061c66cace82b062506a041a31d4eb3800040380054a04bf0001c344422006808d10b8470ea11914149c0c81020b0119d43b18d3fabffe1cc011a13b5ba2a43c160688628922788a4161507c1cadf9cac04e387121a91474380022744a0a0e6c88064550449c108f0607e85181140a24740dd8d3b114d114eb82a80001a3e456022c027ac31a31b911f2431b860008a12c6111882307810307c0160ec1b83050da3cef0e14c543441916781ef73bc4665f25463139c0610120213438cdcb415a1124b1780844e05b712d841b820a98e0045179b0dc9200a070b044490060866ff79d1e32c4b49728811d0041a2814eaf0433ede542020240f44140b24281000fc81],
[0x49dfe07882cfc233ff195264101fa0421b8f8f873b81fddfd568aa6796205e6102ee3ba3bf26c5c9806a62454690071ddfe19777100b968c3201bbaaf59d291f922d36a10006a4600f74028120a30eb3824ac2148b150408b5c7801e98d1f448a03d9bc35c4837d76068308436c4237870a400b1233e32ba363a7a43e33b4d3ec414dd580751d1db336933dd71d60821f8448fab5ca14660a0321adbfc8f6f898c13114062a270d566c51e934a80d4b24e3a87005f08b8979aa5caeca40e89cf1122b9b1c5403fcf984200483d3ac200ca1600ebe98b21108c8b17c4085e281a9ab02c57232cb039a03fc7cf91f57e556cb075e202bcc79637661e808e83ba72c1ac75061ac2296d1e7577e0230c2ea825c81f4723ba4e2dffddc489e7e455513c39813cb73a08a065be40007b41c704f01aa8a812891bc7cf791daa7cedae6c4b71778103bca5ed4755c3e8b742014922d31613b7ce5e7800d0bd91d9e3705c1af9a8430bfc011ce8842dc790c0d3d1405d407913ee67ff957e77af0879a0496be2231df30941ee99600b7de289f286f28136a3ddb5a8569fe2fb2be929518aa7203902d34cc4ddfb249a5093d727c1a5246cf15fc33110d375be3226de5e4917db09999e007319f2a2c281eea8f9f97bf9ef2e48810868721807fddef6768b79c2007a43406f68f6c51ffd77f482135a62422090e7e97d4e5f4ed1ab548473,0x88dfeffda0cfd5b32218cda21805487730286f8f5bc82074a861469f82f1410f08e1cd0d5be77d2fe5024ac23532beddb017237019aa94c65e8d3bf5744c679d33349bdcbc632bf3a102f80e4c033ea0f9d69092dfecb9da3fbc552ff75ed187e19b5f832a1d62248364fafe03cd570940105020388b578085b5f9a00aba6bcca2707816cc04daad8e51f3c356f60ea55f54378713a0226320078be30afe651d9cb49dc6b8be371f3f4ac389bc26ea3ce934c52e813bb500df16fde98de4f9bac6bf65bd0071ba1facef2b561e2e3ce8ed90780f08c5015174048b708a552322602c583ce3c69033401f4011c0502819853022cc94bc5d84ea8ca6848c645602c8a9e91ecc3e4e9f6fa478e6bf06cfcdebfbba207f9f7cb36fa7fefbf863ff14d03c57bca5778e23a9b1980a0aa512ddfd6498f890a4d9f315524950c8b844bada89b7a423b3238bcf11c008a4d1300de98812a5a3ce1fe57facf7a43d0a40d5d60b0ca3913b0f34a48c0f8003c08abf4ece71f017fc4ea829a60502197570bb41141d044411d10d58271c63385a93c8b448ec31002f28b35bea909ad7f9d7da1b20281192104499f3fa57ab659408f08d8100af28c7745a17f38e1072841f21001b09e00404f35b362df2b6598563fe93a38b258f31106c0715b3fc1e625e8044bf20018b1645f0d4024400001924b0e58c6b1d83dcaa15a3a47fd323aca49b,0x20830007c6ef865dd0f6788e4c0428c2c948430c59c5cf4a0d2c4a05cd7589052af0f3161a342e44590a55ec80014001dee4920300431e002a8c61600309068e165f154967e4059e2119d1e37edcbec04251013295c6a2f02710ec546840289460da0390060d81c10bb0246a0a207f28e4a374fdd9922854f5184048eed11009b9ba5c3d60774cfc001e900ac086842ca3999d303ca49bab98107a342978c006050b2f56080a7f3a3866801864fc8040d26d1956b7c82c03948db3056e43a08cd8130e03cc910ac53100020231b00c100e11a74204b02f893c0283b7ca8cc27d10a410be93bda55d020cd2239efd7f0cf81c455084380080515acc04219a8633509029677f29402c162266000f20d1a908d818da1a88f24898211fc160e28e894c5d2ea571c8801112111f3c4542c8a42892200205e6d07880a614783af2964824506e97c8faa10bcb048c7918dcea4b584da920148fc7ed2d048006756c03cb6c5d1046453e6c89356db9c285f22448620862665b9b339afff02502730580551ec28f73cefdd00671ba29e393e6c678bbf21f482801e0a3818701500822c9c303d0338687f61121038dc877a684004705cee36c0c13b4eeb8cc1a54d39e1fcf820fbfd840737722902b3439cd34410000611b2e98a0315000005c2510cfe9c843cf4a5c7dfda9c6039c9ee949974c4581ef307b670018670213023e319400d,0xf6209e871f802eda20e6307b3f3a92c8953b6850ac37a2080315221caa2023fded40c00c88103b023a62c131bfed4343e20070d6c080612af46129092382d3f556ca0e210019112e516e42205214804f4db02dc8842050053d0073d80179d57618707f36273d22a91341d4805a2bb8824bf16416e046c87f60847a7b4540043b0169482131f8a1100e3e12fadb7e540e11c10618c0469a1c4774cc1c2d6092610b082739127e80004c58127c28e926f880190883b4071833a4fe20d3731344f6101e455fc314ea20ad43ed8784252900f518e5919a24432d034757c997a2c48d0737a0741ed46e48228202d8860a08ad102d88a216bc73c160bb003190124189f4621581210cfaddba96590c2d21c0060420783ac457c108343ce30669f986ae4a7a0414086107b41a4a82b58eb3f935bf30c594cc3394301271aea97f42919b49a6780c9c601cff5221aa07665214a00e65852da6a203832d03374f088c98e361021e2fc20099f316eaf01aae9f2d2ac0f1f582d801dcc612009df4668aa644980207684b340c52ba6c8480c1011c3045348d42363a862dc07306a691205942070738a22780b84bc4020168043efd39dda98241151cc8b5146a5edd88808017ef922206502b0c25847c4de862540de86e5d6448102561f0f8b342162cc18066ab438f063889b0470e36b213e346c83da26088ca4d07d80317560a3c48e69ae4],
[0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0],
[0x0,0x0,0x0,0x0]
]

def permDigitPlanes : List (List Nat) := [
[0x7effe17ad8dffeff32ffb87f17daeab9535b1f975eb7a6abdd2caac5d12faacbdd32f1dfa19784f8edc960e8417bef7770d18c5f9acbf7e6edfebdec55f964f837b4fd1dfdc1b1471d9f2bc45d1d0ab17d46c266f6f2722ee0e20bcd95bfdba9d18137de5cbe28035f0c18436faefe4db93be401e0e854c8459d92e03b56580c306d743ac08df1e7ccdc7291399227fbcb577abdbfcdc7fb6f21f6219ef3649764d55cb39a2fc51dfa1331fbc8b0a6ebc4989d7c70b2294c5a722a710d086a361fdf3f71fc5b2defde3d7baf87ee6df9614cfbbd7f5abec2dcbaf7fc7dd3eaf63b99a0e22afffac85adf4fed82b26cf8e780763d61429efbf3c31dc3bf7ed391d6fbd3cfa5ce5c49077ca331661f2dd20551670706bd8eb8e485ea54f49fdaad7b361befad16cbaeddb2b6c344635bb9c0d7b282a33f1bf6f5b0184c2cbbee28553d89103f1cf98c6603d91880af179f4af36df17ea6a306fb5afecb70bde63661257d579fa3e9f6a136fbfdea2ffe9bc9ccc510c9882bf82db69d85e0fea6058c0c138327cf636a3be5c61e19764de57bfe4545f47f05c3bc54fe406ff1f9f7de138e82e704def023237a308708d83a2f477ed41bd46f81fd668f6194157fe33237820f600fcc34295cbffda8dc9cc97b84ebe7268a609afbab4b543dc54481de8317163a8f97a839fdcc27f34af87d521391dd0cbdcbe81e737af96f451836,0x33a04000dacec6b2220eb867b71297bb0c97858f3bdc790bfd8f4a0cdcf62a8d1e8870ee421f423377be0dd878840f6160c94886a7383e5b0500ab1ce98f9068805e242f24389af4bc11ab2fc5c851a116fa7d6824d32ba4060f52e2ba911aa1418e2c3e1e6298c20f21c303ae068adca3332405c8c2a2ccf15e92843ee22c3008ea6111208de9c65c3b0580e5c497632145bada244292851c201700981590443c76ab4382d0d4cd9c80bdf1170942a2ca8bdc713bca016833d2edf9acf51706dea110c17c19791fe3a802e0064054cf901e2629b5098e05dc9ae16491012e34e8a480c119104b5b78e0ca0323084903a720f6a200c2586df9be5bc0c188439c0abe031f23f678c0167c222c0b52914872b61d2a4016800050c2ea9b772fcb146f56c142e80a31e06b93cfff31957f2c86cb12c3a00a45c09a368b45cca80a0af737a680bc177bec9e727edf8f8c07d2e1297330094cfc7a80af2bd820adfe00bb144d10a02060c085d3385b8a1f280a92b98710409a0aae412414c5222cb015b24c151c03036380fda4408043f701fa703487cb963a8f821a4cf0f0108b553997205f12ce9c5a322b0b72518222d20a4b498029b2226c2d15428e5bc05c1e3aa232a80211d0c000694d9dd4b5540e02978b01ea569a60aa6711a7541ccc1e18bc022d478799d7abd520575a84ccdc4bf5a00035e0485344b8182e36330aa049,0x44080002770003050000de652bf7aab6ba8f8e4f9b5020b754fa6a66f268dd649ee1078d8e6245604ccb521da56957abdf2b3810180ab40aaf4529ed0b5500111fe44fe1229d1b8441484e10b66b3e11d401424571e3e60d033022ccb03028fb200ee1b4544b56b43e3504b89375130db18a036037c653ca9b749afb882b1bcfe571fe44154282622708a2f6406803a15df9357babc60b188f72382643106a202e6a002bf8a82332bb0fdd6856268b6114b0011f10c6ce55c09d90a00d0202611085bc33b7ec0788882048a98ff1c3c84ccac62bf288df588f7fce630360f3db300213cce401d60a220045015a40a0174ab32740963305e58f022f7812eea707c0a2a941d201a16d3e1cdde696a01737ac18e58c2556c2f7ee7dfa30782baa05d1582052ba824027a09e94401f19484849ff733cfd7833d7c858f81603bd606f51e2f9422054711c61a8191062f58f24509ee06768a3a004da985c44180a477a074642be58fc07b98e892d808c40176437534b6310ebbb907e1366288020c192c5b07040d302b3081d274502e560e3a882b7ddc5146d492cc464f744680ff7d7fb1ca9319fe1e341475bee17f8cc256d04b46d2346046d5228085297088080046c7ed9e04e287bd824406c940aa3080023a07081cf44a29a004c1a90a1aba365297f1315002ff09002108448080cebfbb0400a08020bceaf51209a20a6b70380,0xb9f7eefd804fd0b2ef1f6192c000504c4470718000800608830500a92a97222821003000291938122014a1c24084085c20245608e401038010800411662abb6b2010a04a4904840948a044450104a0a0804300a088188062fcc859300bcb020490714c4aa2808a084102033a5c830c320a013fc2c0108015208844045090410056088391423571942907d005a701a04486004a005010b0e22084479e6d0486104081d2844000c40c446022940057088c430cbc40c1356238376b2247f20e69c62e72c14e4a00922463c6b640500f9e36232518140d7520a750002011803004204898cc3011d80d04159f3836a50089001d4a5824143d210040289009800128f0221420180c180e36c1a32041615e2a44d22d8023bb607109039005cf034045380a8a650440890400500402b1e8621183122004d20287a42002ab05f0d4441e100815003ddbe80c03055be022880088521c210194960102830442a28e4f53180404898401454a084b5026063d519f81b1482cb0df2150442981ed01d217152824701a4de92c294c054218b961000c18030d002030280220727b93018b9750082020035688600c3ca61c4480a00712d2439023109ca14a028016613d40b3393f99838900199a048004899a922810744414d8518f7638af9905e183016952040480c00040ea44400f6301ab08a690610280480d7c1214c605400a0541c109000086],
[0x322860008dced3a0cf06aa1397055049c25017d79784260bd7094ab44a162a0c0f08720027164a336ca731dff5040fe8edc93400a128a34e2300891c699c906b88da046063189a251a014505f19cd0a19401c0612dd2040d02058114b34902f3485d4c7824c1da422f30c63a984389fc080b3403e1c6a393db1c9e47586122ca1bea098545cec9c67fbb05f665e91660b0851a7b3b560a0094803680400082a21852bbdfc2a054291b7c6284000908a45facbc522030c15d8080f6a7890c23002eb01002ff9d8323433c10a0521286e68aa300332c986f170c0ed1420200010598a49f4014114b4418ff8830101080032342b6e2143109c4c62e1bf8c0006595000270001a20aa16d57322680b84026400165c1361308109fa80ec2ce861d2ae4606a153a08a016131268586a80112e21a6141bcdccf012198186a410b041f4569b98041bc945d80178240282e04aab2f096f2161000a0228824834c28624948a246489060600c694a4b17b8410f262039118c49014290ec13a571ceb31d818099ea31645c01c00da121518086840a92f402a2bb0a02245c23f1748c100516793522469342f53b3603104c52b8f4f50d11f1002286486c3f0709629eaa5c9f26483ef1908e24730c0d5add2192d104005a780560581e9b00e7c3adc498ea9ff4fd7e015a21b60523d5000483c360e083e2414c17248f43060000801523802007,0x788a102698138c9dde0047e0c086809f3481e384c77a65c0bf7e9ba817ef7cbd144f95dbabf0c5c88e340b6f34fe05f3212cd209e4617c62c25b0e05879241332f4cffad1dbfb8057dd5fd41b778aefdc4582378e74621d0137f6796fddfa1829d35fe9421ca7b7816d3afa2b362961d1cd9032f72dc44f0079057cd1ce480ad71d75f3d9053789a9d3f81f75d289e1496e3d6b9f9ddc7865732ce34a8b8c87037c9eb6f827270ea233dfed7e003fc5773c1ec130f275fd82d52a970508c80126332b7302e3814f012d139e7deaf73144611935ec5aa00edbdbdfec9cc6dd425f83acceb832ffcc9add4fdbcbf5fe5ee0f7d171f7318fb3ef09343ebcfc7593d771fc795e18074ef96bffd6b4bf2797ad4162db27bd0d7da63d1e1c96a2387b99743bad1ef4ca5ca9b41473df4acbc27bff9ad021b710a73d4a100ea8afbd82084bb902bcc04d004107913872f2adb25afe853d729203047b98fe0d987948b50320326f57709bbde480d7f1ad6c3624c748c76add702b503c938ae2f1b747072d0b43684fce337f3cc755027964e92a3ec2cc9581cf7857df418a0868a318c3850d3222d906e0ddc32168045238d8d139656f4119c40100c7951170a41e4168164c0a64ca2f0cf63b163229888eb8c159d49f47e9c499d0ebae5c04295da7e7f21d961b3c8602973b14a0816b7e29fcf213df900ff7ad1715d22029c5671f36,0xca578eff5ea10717201999a66c17a2fb1eafe2071214005c0940244916ada44db8ed7d8390253e440178e28d0ee91194df1463bed12b58c85284c4e2447d2b14faafab070c03856911a9394424a94aec400002b4a40d467aded95fda48a1f60cc02da58efa6a016ed146e287cdb20acbabb708a0f0157bf0e0886bb89e58eacd09ea3c445e321bb0123c2d79a6a8f0c6fb14acb0f880aafbb9ceed38b21484107591ef603802962b840001f8015811bbe8480e30e481b52e35127461530868a21ea3692c11d9384f854aa44021ac4c38e3cc3e4e15e6cdb0a0002310015de23be8f4d29064e8916aede2f527ee000114360c0ba682ce788d50cc9545c367caf0e18c834621effc080aeda28bde686d3004137dc0da06b030bd4c11cf104e2d39b494c55608014486d1da3306467a4209ce0055eedf129dc692b197a71ce96099750548bddf3cb88f3225b91a84884480ac133a33eea6a2a5d67e5dca57bc9ebf8189872fb506613293743804dadcb8db49d5f4b526be6f15ec5a04912c042872044c1d85a03aae00fb3da8e382fa7353bbb5736c3efa03c4a61fe243ae5c4b8a06e3198f5537c1d178ae1bf9cd8ff7868353119e636b17ff17eacf8d19fda0b7ed81719b1400b310bb805edea880601490098a952671649f670cb2bfeee35c139080c0b647f9f8ccd53bcc6c18113070581c321035c42913c3855bc50c306707,0x8cdf1efd00300400001141c9d3c01804052068180d4000a3d4aa5735e8c108302693044e0e00f0a34c059310a110562b00ed18476a816424fdda6d1f3780db8545415060289c00ce04326401d0503012a101c04050aab042fce28802b01205a59620c031850012884eb1003c228cd41654784bd901c0082815c43040201091016601c20802b8a45e65800284c840261e06c1408743662102022dd05ce569639a80a7401147a809107a3b9803faf78e5884d0218ec4074a526da88890da0683d8015cd41fa6002e801c52ec7986058bc62902e0c0c22412e174341435723808cc145840304acf0420070032040417f2a358aaac0c1c7d35682be28a8910092861202276afa30750351490016141425a06a00c801cbd4072814211e380e031968641892401a1cb07f00c6ca2403921083300be2e102228aa1840090db01054112000aa613c43688003610820201a2dfa0d148848cc841500810c400026ef86a100668dc91048cf708b15b405c41090c7d1020431c4624440c1804910148f4888695811ccc3a3300c180218af7d441a148c410b9002e0151c2940221587d7d2a454f8d0c05c2a00260a94c5a1a8052100698ea67cb4f017fac02822b01001a12091813f8c0b6a084803806421437021493ca38160105825c40510400c2b470042002c8357e06246284800cb68255309ca8b2a0c284d1009c2a84a3561d02a150080],
[0x7b7fd078a8efc424cf17604684e0104d241005984dd420e35c8f1e54e8f000310b2dfc0c1c4e43070db723440aa41a350029493e25213ec685c1e51a2f28b26ce50f840c2c0e3ae85aa13b4190d274fd1c40c010dcc6a016edc98420d2301ca1af8388102900bdcaddc1f20502841cf4873437c8c0a5bc6c30f5314476d6f9056d82e333c82148e314f78f098581732324d57bc917765962362c571ebd00ed9fd1f7eb7785aa581cd040ba64177f9216af44a32cf4c73b2a676dc411de0649680267974dcc83ad8f4b7aeec1ff4d7cf7ad23f965a66e92e5afbbd175803d1c88d07e4cecd829476ac860c007a51009012974fca200c0583ae9ac8205c38a818003365217e9ff5573e4d20a29495869c1a80f9a5c425542c650b02fde8405d2ae4f3f892db61a08e221f807f771635b018fcbb240220aa2987a830ff598f843b02cfbe03effe84d13140df0184cd96584eca813c086250222002c212a40f5f98785054111adae60c255f611cdb73fabffc68e850a460542ec01240053ae21406d785cc485a3197e4ee66ec8e143da91fb3d4336ab2a9a2abe5be09d8c1773bc3dddf1e4566a125eb617c5f1680733d0e8bf4210b4e9e3faec2d83b14832cd3eb083e5ac0b900040019b6a824bf0772d24a1d9ee26b0ba5c810741ad6e1e4c1c123000c0e86fd02f7fd58b48a7d338da0bda10741a25cf66bec2a150e522102487,0x7fff507adedec5a0cf17302cb4379af20b978ba800d4004889a21009186722b910338f0f0c7c8593085551c14fd950c2adc061f7bc87d8606a9e84b17491d0e808b450030886c0c21e13290575412e4c210002350831963ac0e85aee48213300cf82040c33220982c095200228bae331973d74092001515465c809c844980acc4609ac2c0c8e61004a00287a28a8acda5f84a6a58fb410038880e3008071011ca4b1482427204d21a22bebffdf9114cdf51cbe4260c485a4081038008106215c15192030c951a80bd61820087184590f2ba9268ad080c191d0940510f254e65378909e8066dd9c48bac04807230221b0e9e4000c08c254a91de2108512808211018c03df2916d032c22ea10145220d62a404c14a04060022acdd1402165a68d1b213001009284180059032f23330d23b641e51ec7e2008ce0282815488a85a091892699107c8a49c6626593808a8149b009a08324c0400065a481e2260cc979961010b0800036062c7b6399c8903f791830e040800992b3855341486a34d00187000c18b6003e20c7e85861cc476470cf7bf6162fdfd2f19453c8ccc7ede43e006005f430d25d966200a0a210d9625c413d77d96903c83d3013bf085a817be9fe8175d9bf4083b11322af1d470d12528105005e0160a78ca72410bd4bd7340039081965e0eaff5ac0059c8ee98602270100044450141a1108a815ad00d854600,0x38777078a54ed321cf17ec1800056505f35811b736887f43f4183b874209815c8101cce0e1020840162816dd1f8013a0dd3367ae001c691f63010748955402781a400d0061234519ab68802a221e214f56b8fd982c82cdb3cbcd2910d10ac2b9be0da1d141c80d18cc9222008182206c6c4e37dc2e950382a036db204c5007fbd5701a244d22554e069c0878060c22209629139830700a1e8514d37ca30c89dac2cdd6979d5268e0168822142950542c2127c292ca3982a5840c31385af39449ccb0988c5da8d1744766b4907a2508c075f1003320ae4fba0f4fda550334190944125e0dcce80113801f0526245d12000b552e4400805804a0d8f5750064050bc902d4207901b9aae5d35e2142849879889024410070c05c49b22d4d8201d36c420f4053b2623034922b6e8804a5b4c52f4049eddf1cfd2992951cf010412601cb78d6bec3ffd763ac0c46c7715000200516a80bb5dffc5a8851c072d0e058a91815401610361b725226026e550385d50c5d4009510244ea29a6023204115129df11d099a401dc94030bc863a4099a83850118052180f215e3097a3806551272100e24e102251b3c9b6440349d9e27ccd89a909e4260eed2022b5284788bbead4961d5e995f473c7d2fbdc21cdf227264c520429c12a5871e09b01e896b2c1eec09ce8b8ec662d74120b3fb7d7a0e7010fb16420c7cc7a52e28964c3ba18c44e,0x430000024ba0069220088c27af20000a8884840f525400b408d3052224720fa5147633c1157d0f3660ce4908d05d0d4862020211352a12480044c8a72a0f90054535224000043ec550417f0103e90eb2a80302c4205502050204277a02a23c10118c680b04c0a2b60347d1bcdc310099e9f30030d772fef68141e21c98ae8806a270a543a1049e89294bf2840381198bc9acac50a480d38002db0c42400c70051b3809406008b2028c708968322689318ae011dc3584555bd0130061a404a3030a852622b26b3cab2898483180c0f6070a04e54087019c4da0e029008148c5a2846080c03317da683862c8214b459314a62313e09671015f48222978c200a486000026f6941660450809d4c2bfa04784763c86aa61078023074cd011755229819030696a4cd84a9071d690363b1842424029b81280020797e83a8307ccbc58b0618738013c1418101172113abc8dcfff700df22c4010a004d22e1ec4880c81100500072868d9720985911410e86c70009a33847216672f10441103602b64a152a14110400012225239c4010063f6653832c04c88025a582824f1e584382aa0854ddec3a6199ae04bcc88811dd001d223276001088a89150c3fd08e0a82040010849a08720a2080d229800c423001000022086140194484800644b00628c99575181e01000380408bc630e448085001f0d0000a1a220004ed0120302485a02381],
[0xcc579efd52310296201999affbf28fba0ba7e82f325859b428e3555914735e9534e0b2ee4251b9b2722cbd08f8a4455662d442d06a9d18b998da4e06b4bdf9866515f2a308b84496a492887b456805b203b83dc8f0391be2f2ffdad22aa21d04962c2827976280a453b30084b489f61af5c2483df9529ae0a4c26694bc32dc3c226121e9309c96bc480b02914e64ed150310e8166020a3e72a4a4d400479755caca5440007588bd2e8ab8d73fbb0c57802d351df5e8828ae58b209f984fdffbed3df45903008449c98006839804c4d3e311cdeccd7409cc5a034243473182af0645800b118d8093b37007a07ea0f72a6d6a8832c8a8e6465793849c19202caec28a80d21820824c11a0d0187d308f90a2095059e9e06b2820143c018722a0cd220d10546096935524ed3ca4871fee43f241e3c43a22243d8c2f4810604b8592ad30727901b1f3a7cc8239ef59ba57616091b60e80f78fed984cb0af2e71836067b998c210d82102284a5285688cc80915217b2b472bf0e03c04815440b08b85b1201989b203a23901b95a61c4565210e493c8550f52f9f41001fe8f3d7dae9044ad1db4cbc80448be08a03b9c523d0224c8efc95933596803e700f13c1232099a4010c0971d8880369a52f9e5580433a2602fbdc364124ea101416134190260828033f158c09d08300e93f7c14c5244075ac127dc04090e9bb3d7ef219afc148,0xc85f0efd053003122019cd8953c5000485206607130000ab5f1d07274695798d2eb200800501f2a06ca9ba9b1c140fa8cdff705fc3a92a2893da4d0f55844b854dc130c82808900e44724414f288b012a143406170ca144ffec7280292e3dfb5d07dec1b84c092184e10c03eec8af58e60434bd306c0bba3d48cba440e1293c7e6780b1d65bb8d5a670f82e6ad293f5d162940b57b46a382861c70defd697210528f454142a8b43558784083a9f08cb85ee80d9ed401ca73ff6bb8765f02a2d725ccd44e373806e01862eef182458ae02186c0c203a45ffc246c2835733809addcf8d2701ecc432605a0b2160447dba19e0bfecc14bd71c42488bbf94300ac7222322ca0b101b26504b074614ad05a2480104404f940f381ea10e1dc621186ac48882452a1c305704c4e80058821017394216dfede88a311c0f90fb1145450316124103c637c108333082020b405da2d74a5f3de8415a081846620c6ef830008608dcc1068d7120b122405c51090c3d1011530d762464081904913f49d4ca965c1535debe8308c1903b8bb7da7881697c10a1c08e200568358d2700387d4a61578dc803d2235270890e409bc9fa5256f8cb310b672737e9f387a5ecc1bb1a09fcbadd1e92e20f3c280445d020024401cb209701249a5c5017400acabc6a6b174ac1e45a245600a43c6eb2c241001c383080c284f26cd47a8ca3550f5aa106007,0x7120d102e34fe8e8dfe6262830c81042ad9483d0c4a380488b14d0320b867333503a09130a99041880425866f35ba85c20c281379642c084e02510b058a3246ba0ba80f89256aa204ed446d44b13ca4ca8458237db110219050ea26d64e510526e50562021156f51a0bc3d7a20609121040cb40b072d54074b290503638570068b9e8492abcd4001f9e0fd0ff0524cc869aa03e288b9dc607011a283d8831dab820c201c47056c15032c678d08093c85712c9e4301046811a3d54e962100480920122362caf6800066910346789ab2108c211d04085120080345188e9ec6dd020b872d0eab17bc86b0800ad893f0cc5a0157c0537531939324c720be2f11b413175178d07f381f06f02afc5c24d926c55f63da76238b0fe5b6e404a099b258031e63baad5e94cb49282431b1c8521162d920801000c1080f2d4ae148e306db4608d818420080848007f7e1206252a97b9a648d74420403267b803f2528d921d5a26238c14751864de84ac4592d33540465280a4bd840b97c5735faae51eb479d39a2a76458cf5067984211803c24c4204ec0eab088c0649f1d00040c28a808e8012d27600148b8e400180c473272089138a102413d828121c0170170a4505f52925a26648a2304f9362e8309425fb5e190759f66a99edb0408614540340deb6703fc844b301647b42a1480cbe36601f4a242dd851b3025160cd29118c5421c30,0xb1286f87b44ef96c12e67395433fd7f5627371f8a4fbdfa0208380c8197008866585c73175e8372cdb51c475056fb4808d34f4885577911d32e51ab480160d680d640017df604095a8049aaa3cd70f1002bebf4e070c0dc0331055af0f0ee046302f1a44bed7cc81324dcd4191712ec38b08af44284ee3448ae208cf01e90ff831042f255452c830829772f0143f9084d8926701d38d3d04ce00020505926ae27d2015f8207d50e8cbc4a8681621e0030e83c12c0bf896a4402c130820f116a0d845e4a069c446fceaa559a7899350281c98c21a9a91f1568329108b8ce3f697f32b33bff500b199453ff0eb11b8045891380091690eaa440a1948026c925a6d3cc55150c4d0a98123448a102c2585697fe00129d8ec7c6e0caed06ee98c7479929e16915225f40b12b1d8bc1384f48c6908756d5c4562f65586624de3ba86fdb6da6ec20003227cbcd85fd545d7074423da568259695ddf7f2d94190722075a19fab2c8aa808c642e8bebaac6831e0e3ebb3884ad9bb37b87fced49c0b2de802afc2a1014e5f2a844972000dac1cb7b82b761681f68890c248e8877a906e3e46a12bc896dfbdd700072168228c42d34441883420440015ee88c40af5f22df6478c45b8405d7373c4419c0b587fbd6d36e2e60b8c60b22ea8df3ebd1f03310994f622954bd2fb533fd949313ef93343417ef81aaecf510ea246e8e0f54c8ba7f],
[0x8c573efd13001612ed19dbd96312caf6cde7fc679a002648032118a8b69478bc2c970e403c223a2541b0929a82145d0b40345f21c92c850a1c002c0456040901004064c74786d44506107614048ca04db40100f0296da057d6f955964b592256cffecc4ebf43c300e2d2e43befd602aa1e371b4a0153a29bca18c38f4a3901031269c3011b508910210b588ca200f06e84c09418643022820ca0408451110338bdc155eee5029d01292f16854c161ee6ebbc2e33407656b1b10a2866000202ca3480c013321cab04803430e875158b092b2d2639710a0c86088ee45312352378e8b08d50522c4606e7bfb0361000a100dece82c0147f254c8000197d51892f7421842b861cc76a36c32721456ae41a0600188541fd72f1090349dea26e5c245081c9244200a104c1500e84048a3088cbb0f506d282e421698078e211070414de7d84c151239c758c53ac2820a42c8b297005f2141c01a08184a680e64f46c7c104cb8788e06f6c8b493d2e244390c9dbb8953bdd25da9401c2c965cb1175a998c1f6bde9bf20000547b0f50006920c700535316bbfb521b92167614fc6d95101a20219c804d62004075bf6b3b572008312a77d95760e86cd12c1ae0b21b3208a2089041bca2c880d16b23cf462216930dbf914904e05bb4ee4c2a6114190b1f6c97f970f0709f00fc4294cec183d1a88005d4c003140a1504285ebc400976681,0xc57007832300481001156402012aff73e8f8a60a90879a3f43c6f06d68a83448b8cc2acd612c2d436281e0068004263302b1ac80bb4ac3b0d5b674a85544096d79b5d2b22b94172a55ab22a8782511357fa7d8805b779aae7fb2484b012c5ebb00ca1b5704b54506c72c404e2cc46c4707043542e922a389e36b4a30671a539aa9352b832450c4e1c345710c84432322069d12e0842011e1fb870641f7d7a707fcb614b98d831c475af1013e1b8c250885371ce4e0a12866beccd8809f99415d94c9cd104247fd098206ad98e3509e8f75ae6e9720812c82f7fce73733832d8a47e012d8018083332208f04104f7ba34091648a08c24cac83146601516d430ecab28727c627699936545f296850c81b0882790244524054f0632ae1086983c44d0cc000b36230b58e494f4d04b5ad1fa5d62a01237876505004fb01031138fcb26097d3030b636cf8aa2ee757795116a13213892ddb5c7800356312d027c660da57419638b677b2097d2817041080f5355d4901068e90866a026728092050d486f12497b31010908223c69e269780b5013cbb7dff35d3c2982c1a7047d9f51efafcab3426d206188bfb6f6f274b0228468efcbc743f7aac2880a05bd0c320b0a2e1a07b61d848ca444520d6afa60a0aa5ab61cb8790267e1418a21201141a1821613e148b19d218d6c97b7c14d8ed0b25e00068f20adaa8e239cfc6b39da049,0xf220cf8588ffec6812e6238fcfe80508013065d8e4ffd95c23c3840805747c0665faba7e40e5b3aad38487620a16ac1402149179e1f198fd90bada07f02efdece00f92949e62b0f6fa87a9ff08f0c5ec2bbcbd7ad34899d4120050054ee72546187d9e088e55e9e7a309ffc78858709281b5ec26d869be718fcb211f970dfc35088e216bc850da9590e78d893896985e20062e045009e46470ca0e8310e286e35030af58205556d28994a8e29b887592eacbce202f882d4a0801450fa0f55f90eb2b4380e8076a1b7399012620186416921039c484418005a010118a6c8f000c8be5a1d3130562fdcde0f0d9d8ba05ec312c81bbebcce27e4b374806ef1098f83d415a8700ef66800820209a9929f1c873e71aecda8d3f82108ad064e9d4743886b29fad451dbcc907f9c9cef3ce7614960b940120c240802544624f6baac254a61b2641bc030a709cd5d6dd0d8e56c9eb48565003485ffb252d0111071688c5d9fab3e9a705e4442ddad00aa2ef684a62bbbca6aa37926f836ce8c97ac69ec20ae62b3698fd63e3a054329c5ad3255d38481208429a8a8102428cb39022082924e1540e985858a3409015ca6061d89063498340cdf9102cc514812855fc5e4014922a1621d304285f09824b3758f6db162e9a3c305b07a01e35f54758403c1a1f62a902bb90052fec445313ef83140457ee93f0edb43551f5ceb40f50f8bf7f,0x4ad7907a2c810116201904421c25104820000220490420b75c5c5a56c80005390261358103474d000468689135e912b58fcb6a96100664c26745a5b805a820022de0a628201c640014d10340e2231eb11c4042848082242ae1dda018b0b01aa1a602203221a034365da6128067a6840524880029d6b255083135dc10903642c4a010ccd6b48b23e34640226142c867a1587dd9aa88e2c1e3a672fd008c01fd1d8adfca03878aaa2652101419043183010000210d7046a1a852e6bad10d00682f06763761856305a30d286a818ece2cf02586d9272fda73d85f6be9541150d8a7401a122cec29904008400006e84008172411652082001092f0c23281828a8187021a0048e30895513c11dca7d41a2ca10c01c29002110066ed242a10022182c77961093cb632492241003403406b8b2163c0e3ee5e0b0a1e622008020c1041230065d8929f08c91000018108c251218408210982462402045a8234a26091581e22054c310db2028202251045246cb4b55506873040212590041012242028600f80008089230891422642c000a100e2a0fbc1ec31a94244021e1914002ff5bed4dc1da073b3a587c1630168244f86f52e2d5210b71980ebd23f4a6dd6080fa18c4e73d5e91400f3d109e05308400609202180ea06e1c0404062041084ac774601b480044104a6221002b98824100cc93b6010121d024a42a9132150f0a6224100],
[0xbb776ffffcfefb6d12f7f9b044ffe2f4747b758712a786e08000e5f03588d04af99a095da7edb5c880c2caf93e7ba188dd34b5e956cb096092ffd4e20e434fffdf6b19f3d9531b2a1b2f47902c0f4e5ee10502177248d676ddd682e9658ce70ca821d3e5f09e0f4bd02c2b7c00ba5b0b4046efd0000949b404a02fa82d98b3c17ee61e8c7e325538b32c2f6ed8fa289c79168756f089b71adb8c427d63fafa106491fe80780f40380030611aa1feb8313040a39ce531cf526d9c74a0720880b415bcec2e5b4906e3fbdffd57a8a59a08e7c8c2da12a75df2233103b9ecfef69f2757725ea72cf2e08d5d37cc07a7d6fa331e0a1b7dbfe3210505954f2c773a60f5e1adf1c231811d338c885946654e75df7a3d75b9e8feff1ebc11c413fa6c2b968ab6d25bc5c41ead4e13f20e20129b47236dbcff14b376cd5b15e8f857b729515008bfe77c301f055c69285253f9cdd640246ffcb3a1a7f710dd4fdf0a2ebbc6a9b24e5acf995fb266fe2c1c93f0f5046e74c4bbcd693dbdff8d106df24e6024195ecfe4f7dc30bb3aabff9828de25b3bcf3f47ce01360c64e6343ae54e3af6ff0ac0f452db96894e683f88d8d2df5857213d6627b17b2e91c72b51dedfedcf949739d2e073736b21cdcb6087af4dde80570b1ce3fa41ffbab43fffaeb2a83d600c0a450f99df4295fac26b80300f4a81fa9c81db628bcc6f76bc944505eb6,0xb0a84e85e06ec2b7ef0eabea48e02509333865dffec859f7f4ca2645e04bd668b05b7e6cc97031503eb19ecccab01b6172054baf4219ec15d5c1634b935b0b7ed71b2b802a2735b9ab28803a117a65fc6ab8fd997dda6bf419130b44d0102eef68238192c0a96decbd1337844756196e0a863ca4f9b50cb86be7f77bfc4fb43929e2d0c2f87473f31cfc0f1a0605430da7d18f9173546b9d13ef9f38a204f8e74020a23d387ac2db15dcfb141f6ed73c3547d35e9f4f0c2e541667697ef314e2c6b45e8d5c9ed4b06fd2cc01ff7224c0de75c1408f373e6077353202020c10ac50464d5dc3f64f3395023f227e1841041f7c2f268a8c78335fded54480ee48e8e90ed889e92119ebecda0aaa9222c0d97ababeee9801b2d651aa377f9953ff2ce7a6cd6bfe133e27da6b69c8178d3c040f8ba6c3a15bdf10f2757df257512a74cbff66eff8b79ef38ed646c7c151405fc59b2861a1eefcfb84534bd817e839e39cdec6be188d05f0dcca019a7def43642e62f9bc3225dcefbb6e611a8c4178e2cea83814d3335ccedd5b28e3452db48b044316140082aa3da3ea733f8022a03fd8f2a68c5a4c1a357c95a5dae059d2aaf48881084ee97c613c630e00f3e81f3385f6a81091d0c008ffcf9c038fd36e1625f27579807b5e31615d196b56806c0a85e0e8b8e4502df411221793cfe9ee494ffc663ac5cf7afbe9bca4233bb8c7ce,0x9dfb078202110800011005000004001644010200900060b5f091684e09622150216c200383942150c212012c114027520090e018525a5882581650b47242006605180006908c000008010449186b000200240a084962002c7d9042493d9fca1a7dc0c50016094004cc2c006929500c40408000a0192aa2d91ac344c22fac000100841a1120428420c130001a000334904c18501076690632028508010040d1c998751c125a01c0016001480001602904e483c4154323482210482160c0a684c2002110104001040000430400e4e18f12d021854085022867781001480181c0098f2000c9a1c0c2410bd8814810001010810a480000008043002020141090015000a00984018277025702a25486e7801080900034220014c402832910411a344e1454004b222006000400234c2638881b1800200028d042810820a1180000c8220e00012030800003003a0024450401b288012101600020008a482224030210404054219250b0882002503f40410c7b5d415030047060080008001c098504049604285a12f1810090202900003848c900902041a230000e80010190406500c5090c12254029202902ca1a12805230208080311bd2103fa8c0080210a801321a000778409000440050070022ac0030920d9898b44e000054484c2ac02001010906000000309060013d4090824185cca0b00011000300b4300020141e423826281,0x10241102e4910e08c228808254892080437772bf95c2355a933071da5e2dac53dffd082c4ceb2cc6d2e1a4fb108521a8168b2de4a37403e12e0e059d69112201f589067f55ae36ef4af8a399befdffdbf3f22445b95080eae4b4645011849d37f89601cb33d814c38fa4928611960f7c0b6fe2dc483541bc3349f04043a837c955be9210689a1cfa81e3b1600f24b2a181cb48b4e1c45568cfb7aea10c3434e0432d8d726c700a0458aa5c079a9f22b4e918a4d50dd8e51813fd2f5b511e3882aee12fa69101463879621a0a607505221a1242e0c2d08dadaec6dc6c9060f81e04378e0f297808007d84effdefd82075b7df7f1c33be771e77eadf4759adf71f66710064a8c08a8f4d69791969c05d4a6d021998d3107060944948218eb18603beb0dfcf89c8e277c49ac8ca556fc638811a192d907a59d14aa3047b182c309de2c7837dbe38b0407e5390ab8205776ad3de1dafd5cf3d17c55980dc0b1583031665270f33db110c443386c10008048c263cc606d523c138af0578617279f03137248c60df31de95b7f383b700502c9682549d2d2869c7062b038211483000c40309102a04bd3044014d20ad891ea2982618af00541c4a4826054124043170802662bf304f2fb850c413d8cb2cf1406000b19e48171183c50282295c56f069ce8b3f2402acf2a56f711679625f64fb2abf0cfb43d53bdda240bdc6a9d7e],
[0x4488910075212949dde0562e981faffcb70b0a48a17bf954a8f2fd2213e8d5f3d2e438bed782424e9a1d3d212682e09e9ffaa1b62b71d2934aa15243b0fbb4157a85cff19af70191a7dcdcfbfee231efd6bd3d1b8b24cf99052227c76426145a3f8373a571bf57b5a1f9effc614083b0ffc4937dfe0939623bf229f3d101cffec415ba446fca2e88e300587fd57f142095aa39ab1f3f047de95bad65c39f9d6cb76a876edff53be2a5cfcb657e007d543d7742820fccf25fa19c9b89a1f7fd49da3389928324d138a581015e793bc71f5cfb1a6ffcd9e119fbd7cecb1fae3351b7633f8f850321b98222c7e9faedf74fc8f711f1ff3397a1ddfb66befef5f78addcdad297f089daefa0e5dd2b9cbe33ffbe5e1e867dc4c55aa330caf1faa0928201973945accb31d9ad56e4c7dce646c037e593d7d737cc9074c731f63afe0ddbac3b7c298c3ef6cf9ddbed77ff2cc603bde9e2f2bdf5f58213d4835b8d85fed3b7238e77770973dee88ed82cd5c0304ef60c8699eec9a023a03fe2eca8b57ca47f1e65850deb2bc5c874502fee1a31acc36a96d9eaffd19e3bc86fc50875f0202cf68f51c7b618febd24f0e78ddffd550bcee6ab547901ec48f51bd6e08c15cfcde5fe4dffb3feb7f27639e5fabb3e3847f9e8dbf44febe0c7cfa928522f77e03fdbe1c91299094ee04339024b227c675e2dfb7ffb5b8512dda9f1fd06dbd7f,0x8780be870c811101cd00439acce5680c55687a78854406f402e271a006c88474aa443943bb4c7f462154f903a749409e9f3c37267d2681ccba4480e1306ebb133fa0cb644797458951a95541a0f5befec0038294d92cc4783e28053e6148004e07fc41e1c9e953aea1f7e5b9916134b35ecc1bfad11363159a404d33d0a153c074019ec42e723e9c2380fa6dc2e85884dc84c8a2ccb23179a3c72cfee70c77aa99321dfc5d881b32670f8a1c7a609d47291403aea135fbd865a99087f306e9c82a56ed3e834596a328dedc59f1b997174ae3d816c6e5517350a417038265c4c384285f3025039446cf7fb530dd15b31778ee09a0963d35845aa0860cd06568e5e10cf478afd8be2fd98381c2bd4e3636f625e0edff6073bbaf1505a38f6415413089651540e9461591241236fd4a8280703c6d3c5df6b63e408b76b3db5524f52c8b296d5ce00c1351dda10a1e2188c43c0812cff29702855e34d4249fd201fd02ca80a7fdc01d195e89162053dc3d0afbf3fcef3563f551aedb601b361108aa7cf7ec681c288d1560383d63c6887a58be80c01c03c73819e513068ff906aec66c13c0dbb9fba5cff8541c8268def7e595f46c2aa50e811e2f9b519e2926800c4d885d90ce0c3b1f9fb262295a216134e879ee153865db5586ceb0adef7316935161d2a861e60844c492a081433112b26a4d7e183100acf911a4a10404252501,0x81008f8513312e4810e0d9c1eb1a92b688a7e41f1e63801fd5ce863dfb452c2a6c56005e15a9b0afe596a1b80892a73d423588c1e4c82ea4153a791f6b20fd856041925db4449ec6008674c50c780000a147c062a2cf30453010dca19c95e7b501a0561c9e9602a50e4908ff4a1e4e1e02b3cb6010c808ae254cf298ad88c102026cc25813118352a58800853b138a5e0243c4546449b660686a19054df20486252004116005060e5860988293872bbac0e82c30040676138a68222088046b9015dad143b608286490010326060b92df00083ecc98502e01249010a9ecab27142bc9a07202c562a0658030c8e9b28cec122af75df7ffe3680923197a2c193e7036f7739710de4c140e3420f293b96204215d8598bbcafc014348f202e49db696c98836c7a18f84e8246680717b5b095a04ab0690a00921418f1a890aa0069188552a20802014300c01298820280efa295a6ce5940a01a381a540204d0f15b60444acf379c749e08d2590ec0102c0480ac28031e5befc04c1c0498d814bc68f56b91c1b4203fc00204130231c581224cc083c01c254300b2218fe75c3910a491193c1590c7e06268344ebb399d22108190221034083317c00c0b4a36107304151b63a8a063a23442000c01edf302cd8d913848a967ec5a40e79245613408c81648e1e01463209d20829c444496b1bd88d820e9bc2183843458d462b086a605bb0,0x60810000e900100cd00024024e508020c8488608804200354281b14c480509800088080006683810c2b10950c0042a38d012a4e0ba46c62cf1aa10809024280884a548022804a2a56330110308064031500408159a334000c3380009010e3e30e0020110121404a2c92c500225e71a474405098009421080e14184b460932c00b83482c14620d4a1624d5628c885230344514cd037408019024905ab0690128d050296fa5221930312f5607e1c802441d142083a1038d802d017c007a0a805c0508101d0585814734ca8458571001e080a104a360af43300c06c5627300004194245f00052001402a608200140772a0e8c0ac8a0080540094cc900051084100002a0c202d209032c492012c28600022522218344412028258493fe80b01a2c6e5418010e16200712d00250602118a12acd44bac5c68880808c1eeb15b4011472820816c44a0c51370f02028142030c0a4801a4a8014002000a4012080c04048c0464298202014805a48118011102320202a0f0a0001d0845200601aa50100b840e1a40e53008d1ca0884efd86881297b40a028bc30532d401001808408d121895200143827d030cb33d644328f4250c91d46d033436e83e010b608c3846800c4924f580e4087b0b846670004200092c81f9140040305a417600acac8f7a781091e156a949f04840c44220c8082cca0988506440200bc6069010800422076201],
[0xb3a0cf87cacfe87b32ee25ed7fc835421dbce38068bfd9142055e10b8db9dd4afc5681ffdb8d346cd34acee0b15fa41512c6da0f545254d1f424baf498e32d7832a4abbe94712f14f9cd9bfa4a210b026afe3fcfd20d6be834047e692e940a0c0022bba3eebca837026e19c107269503e1c8ac351f78c45c00034034a3865c31c4147573a099f71dc047f083d2d68d8d4b6e62e2c889f4fd61f2aa639e8e1641431808001a55e2d6ce9071782c01670b1283c0a03bca392033f321c825f1de87c4436be16863523b6689037604e8701052541d040141800cd0502b888dc3c42a470920b333c4b4d96d4075cbcbed1e5e35094115eb0cb2f317d17c822dfc586bfe598cf927d914c81808d492b45bb5d8d7e162a49a8f3eb0a5d6c2d171f64d913bb25eac4c55fd1ce399f8fb44de7f24c0829ec321105c862d66914eecaba28086141e0104438260ac71f7df938607c90b614de963de5fdf7f5b7c91b79b20343bb8bc67971593d4a002d00baaf37c6a41e875b6ac302f3bfd7e9a6560eabe1626054e10c3ef62f23c742002396165617ac0fca40848d483dc028a33a92808e2a50d152a310edce9e809388542080a5261488248698a0100d1f61d7055a45e519600027401d384f2608993080d5cded387879a3f21cb40b06a3d51457c4d62099a8229409c8647a32ab4b35aa49b1d7cb5ae93a5ca721c056d4e243adc78d978,0x85009f8710212e5f30e8df8b4bfaaafd152b6e47d223a0fc8175bc72379cfd56eccdfdd399ea3d6cc0eae23c826ff51e52268320dc4b408ad8e458e65a6c2d15f7ebefdb9acbbf6543cc74d40e294efddc4702f7f76cc05c1631a5b94605244e0faeff86f5dfe375b3ce3cfe94711b4b3cb68b68d77dcea48a9963bf9bcdf101abff17739a5182b5b17baf8fb23300e6e83a1c78eca97ff87f5bac275b926529a748202afd0faf1e296744884c2ebdf1f2d82f1d04407e5a734b466101004aab1a96ef72b2ee2da08c214befa1bbb739c04cfb6d7f5a3c4c28eaeecb8deee6fe2bc521527023f6a0878235e8d9e0ac5c568f4333f77fafdec4452d4ebdf73bf2f7d1ab56803f641d0a65f7de96797696055b7fd4bfd9feb3b70dd8a06c8824039cedbfee0495ce8ff04eb7314e4a010ac875a41281733b5efd7a700aa717b1ee5105d9403814f91c618da920802fea04da616d556aa3a3a5f79275ed1f35c6f784eab7ef5ffce71d2958ec0160fc1040e953faf7aeefb515be5beee84982aece24b8bf44d0fc006285706582381260000af57be51cf741a7bce76f43e821f98f4bff88ec5542a0d147d2cfdee249d8b326256f416f879560fec4af6107f04160360826664a0b8cf91fa02edeea2cf1f1b225fa976fd5a61e092c5213618d6c032fe393071a19b20f3b34c400281701b4c05e9b9a1b30adff45e6ab08c4775fb0,0x8c5f3efd1010109320195394d032fff4546b7860a0187fa37e2d3a8478ba8251a1010460e852b9d23e078d0240845a6230e554406a943333195a0758afc0db9217147d0963a14f1aa53a8a2b5504851157f87d0901ba59c2fce20092934a11efd7f109d6f10bc0086c80060074c9c71695004bcf088080416e1654e700110d307601339960fd10564c0352028b2566340001f04d5764219e0f0551bc2f75f37ca4c5d28b9f7889c5f5f74063c0f7c0401613514ccab902a07f6a095edafd359af16ddcdc041457989976fec9823549cf715cc2b9732c92e78caae65770302af0701841b1581a0c1f171d7f17340a68a054887c08080e2400a430c48110644b68ea92810084000289079501216154891a808c21039c74711a411329a50c0987ec48994400a12b3725ee914e09a4a5e5bf3254344303fcf6f84a257ca417f93c7c9224c77cc36b63ffca8a3ef789a1151605a10181bdcb5cd9041be2b277035e607ddfcc9618aa0d12182c2bf790908291a04678946189d683baca755c973838ad16b2ecb37c202f89021cfe7f004d19a4413f21f5fd2d8562da9793f3d7d1f1167b10ca48a64046021f56c6a22748026acc0efc9cb456eac13a401c41c32b208223a5840971dcc80dc4f521b45f24433eec2361db16a123fb909a0a39431c008841617ee4c449ba4300eb1b3414c1c4019ded206fc4cddaec323deed3330d80ce,0x7220e000c8efd4a40206247884c04001435017980dc40608899244e2864673051abec28e3714421721ac334061b0005d201a0c11a12105cca480e0027035b06fe09b80e64d1090e11cd1755583d45000a0018020d454a22c020127402139d400400fe46008e01ad21071c03fe20418d02838240026003a28f1c8a4002240f00d989a40a04204482039b0051564c0584aa1fc8222180200613038230050010482133a3dd0408274190208bd911e080e92c8489c63247279560090cc80810c492500020103ca312867421c100004088216880238548042000b205419201309000888e4004002354b6258ff8820a250800321230082147109ad192e2208438ba01300287a8702ef6c041168764c090c72442007580f63200289b280020c923658282746a00508880082116c01c679421a8080ab02102004002012c8034108044e92249a3000240000803703c0080e08c89bf81a12741220022208a48b0c083cb10682000101e5556ae985d216384a036c6a4b9107411746086c01a503a12a500040984c014c871b4000bc21018066b60c5a38009a1a821048c920400c8410820c6984ef46b6481238b220a1394c0001000103e10021d141102d0190811880d41e3a809a28621a0400c42018826bb0d10c0059889b64391e840487c3a14618403a90500004132b9605a8d7004003c35c39ca22111800368601004000110581926007],
[0x40083000110010800000505080d2d7b5c043162068085f48ab0011b9ba07229d01ad4e2278300a163a951596da80184920201fb6a1354f19c4802211e204900180da00414922f030e000d62f1584e14e8abb3db95454299d0204dc9049793210465e44451342234080d2f23ac3163bd04644035e0935361be08b81c8064c3536198a420289041d0939708d0e21059040264084a10b2448041ca1a1c6d11c8349b500b3e065701cd904c85480250f5a887c2b7ec30a7a5ed18009670e81f79548f420828302925214852410902503a20e9218031818102003000c002102242314bca4004140d24e1790bd8810200d9300880610c614b3599606f4503c4388a61809a4252031203ab40365224c09a4928c008e5b5761614389b20a120300482152856de82804f83a1002056b0caa84acccbea18a9100856c69328c021100044d8ab2004681a003a2ecbb0e0ec73d00a932f1849a5c195d5c7800e5833c88a21e819c1002086048188900402fb2202003200111034315da00061081058092301108c35b81744f0001dbc4c01180068508300077034817a093a402cd01f010204109a2205a40c416201a8c43aa401000028160a9810988a8806d02a22009c25a0123200c24101bf40007523110b4d5202b225d8a01c85e14e16ae592aa100410d9fec49ca8478119b004d50033100cdc0e8805a10822e1033512b0881e06198aa6c9,0x8a57affd3c913fcc10f1db95d73fd7f460637057f63fff08210089d91f272a22651b04b065f6bbbbd30ea729d5b2bdd4edf4b641e1f851f7723b9e15eca2ff82a81e9415d764ae7eb2a7abef6d9e65033fbcbdeaa3181dc2d9c4d8910d0f2146f9a2b64dbe97644b720add4319d9c29ae17bcbd5097825d06f3bce8b291d6ff11aeeaa8e86fe9c39dae855e13a9fb47e3696b55c64096666f884c15d21fa0ef334d57dfaa25514e18bf404e2a4d960aac88b5cf1ebfda7000c0c5538f2fffff0d18bc38cb11f6b3fb4dfb536091d681fbf983bbf30edcdb38b83d1ff6db33a19afb7f39fcfdd28d95dfdf8cdb4bf16e83a188a9f694ea25aa277c9c36c931b793ce157a644efc5a023a5281d6b2da9a95bf79f33dafdfc4e192ad920eddc341284f89eff575dbddb27bbed0e62e666bf0140dd2dde44e9e0af1566bd7bea9d5ff7c8c67f473ff3ff9adb9efd5dde37dbaf407e1a9f79fff9aded8353e716f74ef9fbbbc9a727fc063b7cfa76b6a0eddfe4a63e85e999d64782c8fc9d67fedea1daf53b97b4ecbff2a75eeafd9adf9f74f97d33fb7e3895480097e4f796755b4827217a0b8479418a935656f2ade42d14eb5b93d7cf9806ffc32cc3adcff5e0c779d3739f35d7372ec4914ffd372bd2df5e2e8bdcb63122af9ef2e6bdcaea58985be269e7f3ffb858ec4f7f357fc716049fefb1e7f8301104764fcfde595afa79,0x80000260000696ed08886800001000230000275b0000a000004169ac0352a81380830d0a10441120706a88e869014960084a0e120fcc0044c520b012130203053020e2081c604840206410810b1a12880302842810a22029035a4c28100a002002c02b02003608102611380f260c29427310902132448810a106004e2600092060c4a2a2243529294ca214446181834b504192a09243800225805af408780148060024408a80084050171c2d678e2d810411dd914740b454b7a0f0760880260cd4262f124aac842cd2cc11ddc0a2200427e10003271c60533120040040d8aa440acc2ca9f29d0010000a020605d21386520a0414f1513b21c89348018b600400042e6feb075147f08a8844060206855e388622210180650624075a132208d11160286a5ef04a92480e304008008800e5a2aad2a0008b16e0f904a0545408324944082e40b4940301520100d2598856141328acc034a004d2c21ecc88cc80120600050048cc70a9d11104503d2010641428035a4050691004110112040560210009104883021c565dcb0961013ed00306c0d412015032f105a069082920a484c810b210618ca44c9405a01080100023be2000214aa0050038638e12b282000901c800028a008012a0061c402082080421d075408824d8456100002826916201a08040f94e4008d801b2e480006c28fa28106c0a104204a8c83001200d920080,0xf5a0ef85d37ff87bffee73b173daeab6d8fff9c080a386035e29e6845318d847f4298452a2a8b0e8c52088663106f63610f584584ec021a8b93a594e01e56dfcf20bf9b7f7d901260f9e00d04c04c00041044042dbab5261123f02e1b76e3dff59fc1bf6dc5fc8412e280e45b459f2261008ff4300ce9a37ce0430af41abf1065d87132931d8e056d427558158724f152103060644593cf87d8812a503f794206c00b68d3a05c1113f072317c088205603f4802014302e03989a4cc60c004a96313ad9106c949000d32511ae527911f9c26d1edc51400206748826abfcab277023452d12500020a6671d37d893a265ea55c8a45b690ea64500050cb23e74de65f4e389181ef82e4ad71e013820af6052814339059eea7f9850d9f4717eefef04c68ad684a907856dcc4083b0c65310f81a14040201fc34610562f848a703e64c1c34414180c0248c46a9c802a22652208a45c4613a8303a32d12c98137580e64e2eefedf97008d54e84bea280b830c0af0d1789dbb8e98adebeefc4f589bafd025b66a2e1cff40259810369e192008c54c3d8744d4252514c3261a4bc088497a12e10d0c06c01aa408da17cb307b0a5a10046f48151d7861d0551d3335685e4a3020a214e02fcc2c245ea3be0a78d4d94a749eb5261b3f1a98ab47535100abe46b7f170c181ff5a3286400caa823d045204fd5c50838ca420456ba3862455a30],
[0x3f7f407aeddec5a5cf1726230f253809b41809f0c584001f5d7d227f4c9fff61964cf301947ccdf46c734245546d46eabf0b20c89e86a0640b1f8dfd4d4b42fb9a3a5bca228deb6f1d7b7514b3337ea0c941c2650db65603edefff7e9a01f1fbe181cd984609fe7e7f4415ba39f94d651ab174a0d6e6c5165f2d1c7ff2fd22c3899b9dffc767c2e33ff775e6a8a9aad2ff3dcf4597d6581a91d75e387e6508b34b9f681d78a2672f7d47638fc0d909cdd7bc9c40e105d5d9af74dc117a02227503483a7e6ff7b84372caa6685ab4bfe1e7e3218244a743bc07c11f16f050dd4b189edf2cbdfa98401ac20f245f52e9b569d36d6e9e710d5b6606ae3991672496c216fa565c37c12eecfbffebf4f01ef75e22bab2250100775eadf5e7ff43fb7fde26e939ffb24aa7bd2c91b30e299351e934c13c5f7a9407384b7df2db452bc5087919ff5fa80c9367d2610a607cbaf294a4c1b7e4a2002652507f0e586da07ac04743be5056675bdb7f15dd7d7fb3d5bc66cc684471f9fc3f3762faa405c1a77da825cff003dd4efa4a8fffa03ef285b7ca5a94e1576096bd991a086ff406ba152e36b3f3ebbf75583404667fdef70dbb777dbe7cde6bb307b9c0c6bad7bebfcf7ff1fbee287bd8ad4ee041aa56040c9271156389fe9a55130d19ecbb7fad65397f57ea6af00ffb13dbc8a7db70c3f3ca506e52168dcb475311c1c1afb50306,0x440821024710395e30e80630a00d5802c8c49850c423a64356388bfe6b00010258218f9f25a3848bad5f792306ebf2aa8d03a7f838c2a3260b3e11b82b01d48108207456f7ca2a03004644813a158a4f9d05c29603a396112038f34fddeee9f31051725b0a956311bc1e3e795d7944157a45c01206b955032f15194b210f02c6d4150c2efd42046ba7c4786c191bcbb1d93b544d93cdc480c01111c144ee90a34248929be027a120755f010ae0873843243022a21030c411983210468c04813329783232876611641115111e22d0a3c6008405b3618a431b0c56fcea6fc7c1671709b3226423b084e21f00f832f7b6f84487b4597d3187338123203e3e12b5021567746114c082540518d57025a516a6854c025125bb0d294e5d38779a87bb3fd0207ab9addeca7b74241440aa1100d05276c93e7cec04272fa8e8082706c545042cd9c08040410061a40102b822b82012c584ae5030010473029c85880878db446676d8c2789e0daa08c7a06a201a2a288808519950b9d04691ea29d296279019a7626a1cc6807b5860571cbd204ac582cb4c8340c5502066881d80792d1290110e51a12361a74a8f38d40738e62fdf20b46f4a8cd46952d05c7ca41e08c04c583ed3e47e2ffffe365060211208b0c9482400001904830098a24c80a12b81e7677d9240382060842af4a0496b02d1f5825389c20fbfe25404c29029e6c51eb6,0xb6a85f858deee96cdfe625cedced084883306b8809f7801488f6955381610593635630d215c4790ea80d896114b2e8838fdea8876a4016409e20f00230989d6c4885421a90c800811e551981fa6014a2204600035a2ca4491026ad13041414140fa03201a1b418b711c908c46204b132fdc0bc39f60a096a30402850d1209acac4156854259b66bcc2005072159a440c927e2aa14f3f2401c47a2f41888f110c8b3a0c2407a76b36a403fe657a00275c157480812482994f82409a01810c81a902014051c921902b4229039e5502452700a30042cc92e119f0c80da81d8a014517413e9206e521e80f4272e968e57e4df1e9d175e30cb6805ca922b2bc1a5ce6367904a83d009002c8035596b1935162a144409c9c8c3e82a8910609069045022bd35790004d855a19d0028331085b60009c5f2c5c2304890700004e28aa8383081331801cc00c104400501a38a264a902fe854a0034018325c82021a7c1100a21a8b860021192e46683d189c1cf62009b02b7acbe250229916c9a26eacb0f4e0101ca0843f5e33c20952400f840270af4022820880f7c53790b848bd086062084ce44ff98a3592fe881298c5ab5ff5411546e6b90059012c7af50e62d24df4d5e045fe4d42b3fe3092ee10250dcddf101d4043211cb5c800a255dc7dd668564361d161910a007202a042082a03f290e501ec7950a3180011d562018c8671930,0x1003002301014132008101c00d2f7b1774b160860587f43f68a7a8478e880d8899a4921ea0a84c116f256822a590a20101155611493b933819f03f99b52409292ae3d2169333bf2a30aaa2a0447eb4d7fba7f1c54c2599c051100acf1480ba96e5081f6512a25c08cb53100052a7a458734400e28a1445544f715a026c63c391882348a9a00014714702d18cc640bbb6c01b16e88e0509d198130a012700b4da46434839d5088d99098886a9b8f5401a00362021bb80824398665de2df3145afd193aa004526b1cb09410402ae070c8d65c23b9b10982028f07e244e244fe3a600600cdab06d71f801d4513010a00b28c34240a08c2489aba1c540401650308c98e83d6423743f837548a28044485997eaa7b6d003503fcf426289a0179820574358828f7127aa4e6995d389585649cd54990c3019c50ee38261814c4a924089266ae03200363ec8a543fd5c3d81549c11b004179ca5c7c521bd5b81026e6b1df144516102d693005d02a62a430514407684010418823962c92040010707009660a84368c0032c3c0e7529e4553cdae02fcd7d754f88ba1846493702823519b332028404f0cc2502702ca400008008a6a88800068bae9211050ac1140c000222060ac1221d4c015527110f4ed82232acc030089861021bef19a021020090a8bc000a8548619901c1170d3100480e631b5a10060d1487a14e8880f223618c4c8],
[0x85809e8723210613ed08cdc070203d06b8acea0f7a4859e376be3706ca488174a0138f63c96935413642cc1e0bd9533750e70b2f5c1a6e997d4563fb89e62b1677e1e90a20a72fd8e1e8a06a424b8f5e6afa7f9ca8abe9d91b30202ad0d2ecbd367c0193c1e825988c873304d635a02f547e1bdf0eb54eafa16777284c8ec532a171d6b2b9b9345b444cfa0907254f8f486905f0e8f0fbfd233db1feab0cfd49c22882053f58a9c436d39e0c7361d275a177439d9f0f2603d64f036e7ff1fc8be8b6fffd94eafcf42dc2ce19feeb31f05475fd44cb753e6877612e01806cd5e204424c1de3079535a7003510a54d3a1056fdfe4008cc749e1adae5f4106c0c6beb1a86fefd1e77cbe492dd2426baf49b7eb1e6689e43f176e56f37590111a785f9e94c6ef6537ff4e2437839d7d72d645f9cae0381b9ff1feab79ca0d4512032cb667f2ec0b79673c87d87c7f179406d0d2da909e3dffeddde9374f0b7d598b5389ccf1f1d9173905590000335a054244773739f32076593ec5a12361c49797c371398300b381cd7015a3c63611bd48b4ec14c9600d5fe169f927e3be82aa8d6d9dda16c0b0882ccb8ed299d923902aaf60ced090ba5fd4038538f407328010003f28c62d1f8c8d3d2e32f4a6d266b3625d2ee1fe1a15d310018042b678dc16f009dfae9ca466a5c0232f7d80cadcd398dac742fc30afebea0ac2432b68fc648,0x7bfff07abbefd024021734503c32c7b2ecd7958828cc5f177ede56f6f0c0051501f70721764d05051ec14456a1791a3d02d31c19161367d96585e7aa87a4226f6061826969301498f8e1d76a5667af00a2f97f0c80c7a987efdaa4a8b1fa14b1b65d407411420ebe5ce502bcd3a58e05048824af1f865a2f81e6f4d0a2b0c436911044d053a972666504a005c7e566884cfd430393e498662c7eda9a7c148f5cefbdde8147726ace56d0bc0812564b110463c001ee3b7113a7e5039e5afb7c69f86231ef4ee15217c76eb6c00e8e9af83d181e5c987622aa774909148058ff12305a406dea2cd375285d0214cd48c81629337d409e3301042a5ae0b9030ba60f0a9221d852182fa43f94dce7d4deee4d2c8901992322016f47e623cd0039c3af5b436004b28271220b457abbd9ff3feddba90211028dcc6f000f8df29844479a92f27e3ee72ba27f8d21efcf6350e9a95dac8984df685e5e5a81b43e68132f163e154831455b0acb14a73fef1453f7b55617076257ef65ba45b51734bc78517fe30a84f12f195d89220a99616009fcab7bb7c9523460cdee1ef411742f5a49f1b6cd2d66ff82bee15c8fa32d57030209c96a909d2143fbc001800153520d3f90a7ff8c690bf440d5c0fd83be45570f26cd838aaeefeea52f83d71b7e3a45c3ed509c68a5c0cfff70039b9b7e949ccfb92db13a27d68f56033b195fd3b6aa81ce,0x438020020e801100000000112725400348c494004004260000010998041008a80420c10d254e0f2141f26081144d04808d00749817230342028488a408020200082004064d043a0d5431030020850e031c00024504410404080fd1380b2a0a00100208490ea0a00a0204d101382329c14a4100900060f5140091880400c602c456008d278422ad090257a0e201a8d9a1d8041048808050018084005a20090201505019e28000102808304009244000031a8020a0b175816004013a00760082040c00222c2143032320ce943001c230000280053328bd61365812c1609041c403c420d2403500d240687f822205055210a0001880080008729700980042808100002c047900d0805001c182000c0604a0d62082314033002a0c54c95263440093302408384450481039009476001002824043c9ec7c058026380387a1d8405501240088ad6460411310700128140423c06400520ad0100004522494088022401800000000a0201800120012207220380a08a20402011161105490005125348030a04d400844008d5264c8486183885a71b2c0448b824010006469080028ad128125021183c13d8158b30c500108862544a15000021888011e0318708c1804813cc90051900404331680145020800000044a08000000200001e782a0acaa6b1091d80245a04de04843d512a0480000103088012000204004441810102404006001,0xc57017855202bc8ddf1da27131f8fbd80030a67b23bd948ab20840917277a035c167a7c58b0023cf310062fce92edc2ede0e3a7897cd8114a205e06c48904064895409596eac014a20498be6d88a1ec22bc3dfb2f348fbbc0e05ec74c45f452c9d0960c1e174101e34aee4708d083e893079347c95f29f36b0a2f8b7f798ff3016d2a840dce9884ca1808ea301fb44817822cb02c190e06c889e585919680743d81c36c225515e1adc747f4411070fe79ff5e714e8896eb8018112f01fb3640f2a18090319cd0588511212e71154d093bb9024a5480cd90a090049b0cbf235debf1bf8306de2cbdd2a0c8df32a825484ac482f56182dee145d349f7fd10569c1dc5098139c192a2c26e23154aa1d92a01d0454244cccd00a80bd4237cde2950805c53d20824b34902dbea4c82a4e46dbe16516dfee26dc19754621d23aa88dfff8107d19b9fbeecda8e1ed725a6463b2344fe320d4dfd58a1ed0a5360e83fc939733ac8a2078406ea2de8168b0cc9fbb1848a099e9c9a021200fd8f58cf97c043f633b1f8d6a2a55b2494009ae50750c534115837afa7dc039ce07c4654430002c01a0504f3411408f21f3abdf5ff94501fffdf462d169fc4af42afee9be0e77893539dd5fb3f287f036d968729b2c3167e15c806007fea0c70e69285b2f57e2fffbb0f95299084fc0d1fb43cf6164455e2c5b7e972b112e6cbeede59dfbe79],
[0x81800f8506102dc810e00780e80d05030aa4e078a56bd91422d6c00b25430706625b44b04298f09b931c9d23ed12b0c0af1ee04166d4c83d723a1201a214df82881a123c967844fae476a0abab70f10023febd0a07199de03a1a78252c46c94611fe32288a7550fd20390cc1b849645222b9c8a63f0a03059f42cc1385e326f8ce9608dc367722149ab085705a5ec11f36aac006440b3405d057889b2ce710e60a2e241800d722e647ac8c1397ce610a800370639a4980a40ee1df9ed6ff15d5e94840cc0124785014538706005210079892248288b6613950c4188eff830c05430df3334ef6289775003ada5dfa4def1829c91fe3ccea0c3877e2022c91586f3e5d529e02f6eaf018c0569e91138028a1ce188a988a3d00195201338eb415502cc4d691012db6c90e216939b19ca5163408456d5cc1cc001507e4bab3429857868a766c4063826388a206e70b0a101b877a0d8281485df92dc1231107258148defab1e08219e6243fd9c05312c04d0ab2993aa6f832d447c248ea3957c61eb7eaa66a3e18e48da1c4193afdfd1f364c80098e12c110ca6a582201b7918e0648002c5339b8e105137c3c94c76ae62f54ca98826b94300072c02cf0f6cd62c16d5f927be625d337e8c4854041b78dd2df0426015a11f10365187454a9c2364a0827e06cb1f6766a483ac6535967c737062ffea3e0da701401bd5e852ad96a99f8,0x70205100c77ee97bffee202533cd35439a9c81a021bbd9002801f4092939d8fbd73ac070c281cae9d30206e53516a4809dd8a05f01f41231a23a5a578ad346fcda0f39b494754f3fab2e8abae880510063bc3d4b5e015fa128045b532ea4df180e019ba26f3c984902a8cb45140bf5e08d08f48d284eb972140268244362beff0986b92d45aac904d23705f25f7ed519b38262c6103b8c9dd18d0239b6e2814cd806a7441fd7d8f0ca80637680cf601e1be7e0209f8d88c79cb2f7d876f9161ec569088c6980c05c73d3852650624020daf704c209b7e134a000228c6c8b0929836d7ea31fe621bb6022c5e906aa04eb854098df61009a41349ddeb26f74940ddc4988803be190dad0cb02180881c17853eab824408e0e9019c2c55c71f648f8261792904924b34cf6d9c98c0494f474aa0051af5d11d0891de596ed74ebe201ae94062dc0a306639c7056d5a7865769a757d6e3a1ce5d7a297f49b130e80928ff303c46b20d8174f243c04adb034c6a18e04018ca144e2e792699574cebb77907448216c0d7efa4988d0aff9be91777c408b6ae4b08a4fca3218b3c010c066a01e215d5a0bd5d3434ac914918bd2d16d81882624059903ed26f6cbe7ccadf6559007794a5f3b721e0abd102cdd997ef065e1429003a5cf17c79e5ea963abb7c8a1e69f8d9764de3fce613daa4a23446bdb2e5e5ecb61846744a343f5858f8ff,0x4080000101004162008500393129ffc00030a00210879e0202048501c0008800e8d3e205302c2a65b0515042320540200e8116029b04033685a0a14a088d080858a742504ba0077a202b02bd48071fd17b83d58002419b8202085826002c100580300263ca211409370e2010408ce90183c4345c8452010541201c0300025302b830208488888a050205f884c451c32a490d82f1b0609851e81a4040570e2443542a34282f891c96afb0012c4a9d042ac93632e0a48124858aac5c981f71776d36c849020906ff09d3048a9a001052e9a1ee2a977081041082ee441622522f4b02c002140020111c2228020000a21a3cc8400aa084204c8d27c4a84d08203890988030686e640b1120401082900800a0086595044504000b003c80c626c002a24088100010833825601ed0c2084243e0a54200300226a5040a40311041011b8b685c7019803ebecda0c0ee58f2d3204a1815a8009695c78082701982006ef83fa100d00a8a0600001502982420c0f2a0988801004880006000015058308b000525c001e0000008884a0469c06930056403fa3695eb7850c22a400f45101f54c6a32c8906412040223625a400000d0a2468cec20805c006d3cd0ac194248001aa084201261d888005b0121d43521220a260a60881610202a1550aa1001005e1a2c83bb44831fb00cc5e053100490160265a0007fe587b0ba20a80e17108da44f,0xfeffdffdbbcfeaeddff7bfcc6c3aaab3bfbfe9d7deb7a0f40074b94bb1abd75ae160ca1c80d7395988138af8d222e957720689b6484896c61c61b4411e702d783754cf9b92c32f0019cd0bd01f3a045f5c468013af39e053d5e478954cb40a5ea7a0938dd31f6d37f0883cc01ac70b6ad7c7bc38372914ca0a31c3f3e957480fe4757072a955773988d80a1b93b3e925027e33d9673de77a6f724a618a9a7dbba6dd481e9d2d6b0ea14772646836b76c353493dc70822105e34422300408c8a914874f51d82f858bca296bdffc7e69196569df2d7a58bcc8dbfbdfde0c963bd83713ad9e88d928cabf407dcdd8f53e4c73dd5355eb0ebe32a58135773e7e9f62f7d5dd29f909154bea475f93d2db29d3895927c29e9fbc5601f10eb28c8854100bb71eef16558c1fa1ba06c3447a5b4901d6be80a37113d9fd50f04e2bbbea6c595891d207dc751c64a7f81870f305b60af6a5092eb6a383a558626bd7f166e705ebb0e71fbe97f6682ef9dda5f3a2d5e4467dace8b99669fb6eee2ae0a74f9f8da9fe81f3ed737e6357e4023944a1203d761dc734ad7173d98fef4bc679f926cf1dbf6ad44458bdc71be6b7f75808f03d467ed46f868680eb371361a7a57fe13645066dc02b0ceb16aabe9dcadefdf1a1f5fff7e7cb7a9a6b2d5b555dcca166937d921c3889d7343b0d2ceff36b290c924ed78a0b31a8bd5fe7dae8c9f51db0],
[0x408021022630395e30e8061c282d40026bc490788573a6bfd7da8ec6636425a243e1059128e3cf898568623705ebbaa08f0bf6d091e63126237f51ab531246844d653614f74cc48b42660884aaf79e111506c2a6038314200919211b95efe5e37850b65a081554bd3c0fcdc75c796085a989c0a2369e79617e7cf81b81298acdf71cac4c16622a668680a2703e1a5af0d8bb350c80cb8d80c65e199b20e26aa61a6e11fba08db62393348cfa9ae6a59348480d2d85b584a65c0790567a080033290d342c85f407c838e7dd878b9040c00c86c4f3a3add37aff6bf8ee6dcbd8afcbe3f38eed01b5ae60bfc0fb7cf204fd84312d99e3008200a809a2026e13911714635048c0c183012db1fcb69c274521ff6880a940be0d6e4d7c39288985b245d0501291f326c02b54f814049319c0927948716e5ccc82b647a1eeaf77fad47724eef8ee4060419332f01130c4d35444265b1612d02001047bae94810002515a456676f8aabc8e243e89c260d6401c4e3eaa0a33cb25f7d04690eab95d9666f398e663229cd4bf21008f5a7dfac8fbde8289580b4348486d64299504280fb6d478dea1b59bf9c34157bcd50f68c72d7e8c1103634411795ffa5c5cae0c92c0465de0dbe43407f7fc84d04023028b90cd782c6000c16007c59ce6f0aaa2331091676040b375666850ee7680496b06f1371a43a3c83a7847eb5d62910ce6727bb1,0xf877fffda14ffe6cdff7e9d7cbc8504ce27071b75fb386b4824190d1a9315cb267e432123880782ec114a17e18a6ad15422cdc90604ddd84d4e13c14263abd6825448294dd4460454c9438d1883e90b008068042fa0ca043d1c48d15077ec014f6701a40ad34bc2553c819c16284383a8fb2bf6af06e94cb70a10214fd34590e7564e3438310d2b180cbd2911012680682522b10603b6f636262cf8701836f9b89835094058d4a1b880036650137a32e83a4a13d41b63aadc00d8a27a00c6bac2287c701f89aaec86e857927dc0f6c162523f9140e51bcc7832110991cb3118443132c9e91c9248c451f70ffe8b0044d93580375e3cce25a50610b73ae1bdce4344d5a06dcce4f13e9030897f38d39c1db7d86b59aedffcc00b0c602e18454c223fb1fef563d8c8a10b2a080e06ad8c13d80b64082872bb9e7d0004e60bac7a24d5900921bdc9c802659d01068df26640a56ec401621a383a5c8806b4756b00605a9b1618f8ae8e66137c22ce7ef889f5cacb3aebd20026981ec89435293cf0a191edaa12fed726743d7b0001852a9400d402020a91a2274611be58b96f0ac24e813e4d8508a58a76461b0b0d510d870360212f59ba08681eeb5b32225237fc31441060f90270425093a8e6970faddf16bd4fe34f04b19c489a751415090e5e44e9e05593600053b290d4ca7f33f380e520fd798187004ab8f6751c848e219b0,0x3ff76178c8def8fbffff263214c86d0954581df8e4efdfa0a2b7e1a201dad3c2d80870b0e69c80d9b2981c72f006e84a30c286400cd40375887a964184cb44fb975a79fad3f175b2bd5fc7ba4b54e1b2cbffbd8a5f705ba6e4f42263274c094ac1d27be3401dead3613b1d7875c9f4607240f417cf3a84154e43c42771f73430b897119bb0cd648df9f35704dbd7251125ae4a060419559e539146e14eeb70f30ab9789c5a5fe1d561cfab17f6b8e8440317f1ce7b7849987bf24dcf24f3b457e35c0ed24a37c4977a8d7b5fd074bf01fb75c190c70310ce50e43fbaff9204e4071d2d63113a6ad51a5d0ddc13ffbfeaede3503b7d318f134a15648bbcf4708ede75fc388e300affd14a575960578ade73e23a2f25a90f99138304b29de258c00e26bba94df4bb1dc72549bb9da4b7b5303da81303f65230756e7058ef17ae648a9f37513f8b0ee0efd266cd932399d6d36905ed35da5d7a2113eb97f8692160fa733cc65ad29f5fecefd63f293fa1b1b264cc5889409c6e2ba7fa6e70bb3684eea326f73cc740f7fee0979e7d25082c75488e16e107fc1a99d0023c47f2a02f4c3c862228c83c3c801004662758d83375eefed43c9e02a1fd452c72e6477ee212092a7debdf8cee6d9ba1218f5d96cbec77756b499e9b709afb414419542e8857613e08b09007a33aed3bb7f7e207c467f3cdffca3298a8266bc4fad14d9878,0x80000260003050000880838052542398c86073308595c21442058000ca4448b480822cc0148401b8334098ea00180dfc831a082188a1902010240d8c402109a8a0b0c042b9b39e128802ef02a514c42f83d3920414d9c2b0ad1144881c008200f05806a68156c9010228381008508088600a519010380b02a0b708c0026f04cea18544eab122052288d6a212c8440b010c1713b06821d9147293a2e048a440002a2201af206e6449840800d4855a2740b4e328a4980000665d72853f11420c8e008cc110852500142860029220000d4d2040208b66d300305020002051001188e526d84224611e08207206c0849050214db02828040841614c7c400e70018cb18800040e0a18828a1288a9210903988927cd000028054b87201050004013a2c00c05212003346ba034909049c25240701412ddd11d5008a1595a210412101c74006aee0771263882406c741502000c5a02193a1eafc7880116150300318abb8100826900001101240018356400a0e0dd140221032400678021095840850361604511440009d88852a08e38409b240c00222a408808603fa496230010c060b21223191b0210501782c1851caae27c4c099802a02600432020852c448588114cf44718015d03300d2054d000d0622061402000b80f00035001c1ca882ae080a2000e8a2c0704a5400821758048014028db02225d5853d15b19805131028854e]
]

theorem planesOK : cyclicBigPlaneOKOfRaw full rawBigPlanes permDigitPlanes colorPlanes = true := by
  decide +kernel

end CycRawPlaneW


/-! inlined semantic instance -/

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