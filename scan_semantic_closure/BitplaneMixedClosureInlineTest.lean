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

#print axioms count4_mod_correct
#print axioms count4_correct_of_le
#print axioms count4_correct_of_length_le_15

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

def pass4 (full : Nat) (cc mb : Vec4) (hit : Nat) : Nat :=
  gt4 full cc mb ||| (eq4 full cc mb &&& bn full hit)

theorem pass4_correct {width lane : Nat} (hl : lane < width) (cc mb : Vec4) (hit : Nat) :
    laneBit (pass4 (fullMask width) cc mb hit) lane =
      decide (val4 cc lane > val4 mb lane ∨
        (val4 cc lane = val4 mb lane ∧ laneBit hit lane = false)) := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  simp [pass4, laneBit_lor, laneBit_land, laneBit_bn, hf, gt4_correct hl, eq4_correct hl]

#print axioms gt4_correct
#print axioms eq4_correct
#print axioms pass4_correct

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

#print axioms maxLineConsistent_of_validation

theorem exists_laneBit_true_of_foldOr_eq_full {width lane : Nat} (hl : lane < width)
    (ams : List Nat) (h : foldOr ams = fullMask width) :
    ∃ a ∈ ams, laneBit a lane = true := by
  have hlane : laneBit (foldOr ams) lane = true := by
    rw [h]
    exact laneBit_fullMask hl
  rw [laneBit_foldOr] at hlane
  exact List.any_eq_true.mp hlane

#print axioms exists_laneBit_true_of_foldOr_eq_full

#print axioms laneBit_foldOr
#print axioms takePlane_correct
#print axioms countVal_icPlanes_eq
#print axioms laneBit_lineInterPlane
#print axioms baseVecOfInters_correct
#print axioms scanPassPlane_correct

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

/-- The scan's size-plus-tied-intersection test is exactly maximality of the inserted
line in the extended family, with no appeal to linearity or canonicalization. -/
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

theorem exists_maximalSI (H : Finset (Finset V)) (hn : H.Nonempty) :
    ∃ x, MaximalSI H x := by
  obtain ⟨a, haH, hmaxcard⟩ := Finset.exists_max_image H (fun m : Finset V => m.card) hn
  let T := H.filter (fun m => m.card = a.card)
  have hTnon : T.Nonempty := by
    refine ⟨a, ?_⟩
    simp [T, haH]
  obtain ⟨x, hxT, hmaxcnt⟩ := Finset.exists_max_image T (fun m => interCount H m) hTnon
  have hxH : x ∈ H := (Finset.mem_filter.mp hxT).1
  have hxcard : x.card = a.card := (Finset.mem_filter.mp hxT).2
  refine ⟨x, hxH, ?_, ?_⟩
  · intro m hm
    have hmle : m.card ≤ a.card := hmaxcard m hm
    omega
  · intro m hm hcard
    have hmT : m ∈ T := by
      simp [T, hm]
      omega
    exact hmaxcnt m hmT

#print axioms pass_iff_maximalSI_insert
#print axioms exists_maximalSI

#print axioms interCount_insert_self
#print axioms interCount_insert_other

end SizeInterMaximality


namespace SizeInterPassAlgebra

/-- Exact algebraic form of the tied-size intersection comparison.

`base i` is the intersection count of an existing tied line, `mb` is their maximum,
`cc` is the candidate intersection count, and `ic i` says whether line `i` intersects
the candidate.  The left-hand side is the literal line-by-line comparison.  The right-hand
side is the single-maximum form used by the bit-sliced kernel certificate. -/
theorem tied_pass_iff_single_maximum {n : Nat}
    (base : Fin n → Nat) (ic : Fin n → Bool) (tied : Fin n → Prop)
    [DecidablePred tied] (mb cc : Nat)
    (hmax : ∀ i, tied i → base i ≤ mb)
    (hexists : ∃ i, tied i ∧ base i = mb) :
    (∀ i, tied i → cc ≥ base i + (if ic i then 1 else 0)) ↔
      cc ≥ mb ∧ (cc ≠ mb ∨ ¬ ∃ i, tied i ∧ base i = mb ∧ ic i = true) := by
  constructor
  · intro hline
    constructor
    · rcases hexists with ⟨i, hti, hbi⟩
      have hi := hline i hti
      by_cases hic : ic i = true
      · have hii : (if ic i then 1 else 0) = 1 := by simp [hic]
        rw [hbi, hii] at hi
        omega
      · have hii : (if ic i then 1 else 0) = 0 := by
          simp [hic]
        rw [hbi, hii] at hi
        omega
    · by_cases hcc : cc = mb
      · right
        rintro ⟨i, hti, hbi, hic⟩
        have hi := hline i hti
        have hii : (if ic i then 1 else 0) = 1 := by simp [hic]
        rw [hbi, hii] at hi
        omega
      · left
        exact hcc
  · intro h i hti
    rcases h with ⟨hccmb, hstrict⟩
    have hbi : base i ≤ mb := hmax i hti
    by_cases hic : ic i = true
    · have hii : (if ic i then 1 else 0) = 1 := by simp [hic]
      rw [hii]
      by_cases hb : base i = mb
      · cases hstrict with
        | inl hne =>
            have hgt : cc > mb := by omega
            rw [hb]
            omega
        | inr hn =>
            exact False.elim (hn ⟨i, hti, hb, hic⟩)
      · have hlt : base i < mb := by omega
        omega
    · have hii : (if ic i then 1 else 0) = 0 := by simp [hic]
      rw [hii]
      omega

#print axioms tied_pass_iff_single_maximum

end SizeInterPassAlgebra


namespace SizeInterListModel

variable {V : Type} [DecidableEq V]
open SizeInterMaximality

def interIndicator (m L : Finset V) : Nat :=
  if m ≠ L ∧ Intersects m L then 1 else 0

def interCountList (lines : List (Finset V)) (L : Finset V) : Nat :=
  (lines.map fun m => interIndicator m L).sum

theorem interCountList_eq_interCount
    (lines : List (Finset V)) (F : Finset (Finset V)) (L : Finset V)
    (hnd : lines.Nodup) (hset : lines.toFinset = F) :
    interCountList lines L = interCount F L := by
  unfold interCountList interCount
  rw [← hset]
  exact (List.sum_toFinset (fun m => interIndicator m L) hnd).symm

/-- Finite list-indexed form of the tied-size comparison used by the scan. -/
def IndexedTiedPass (lines : List (Finset V)) (x : Finset V) : Prop :=
  ∀ i (hi : i < lines.length), (lines[i]).card = x.card →
    interCountList lines x ≥
      interCountList lines lines[i] + (if Intersects lines[i] x then 1 else 0)

theorem indexedTiedPass_iff_tiedPass
    (lines : List (Finset V)) (F : Finset (Finset V)) (x : Finset V)
    (hnd : lines.Nodup) (hset : lines.toFinset = F) :
    IndexedTiedPass lines x ↔ TiedPass F x := by
  constructor
  · intro h m hmF hcard
    have hmList : m ∈ lines := by
      rw [← List.mem_toFinset, hset]
      exact hmF
    rcases (List.mem_iff_getElem.mp hmList) with ⟨i, hi, rfl⟩
    have hiPass := h i hi hcard
    rw [interCountList_eq_interCount lines F x hnd hset,
      interCountList_eq_interCount lines F lines[i] hnd hset] at hiPass
    exact hiPass
  · intro h i hi hcard
    have hmF : lines[i] ∈ F := by
      rw [← hset]
      exact List.mem_toFinset.mpr (List.getElem_mem hi)
    have ht := h lines[i] hmF hcard
    rw [interCountList_eq_interCount lines F x hnd hset,
      interCountList_eq_interCount lines F lines[i] hnd hset]
    exact ht

open SizeInterPassAlgebra

/-- Repackage the list-indexed comparison in `Fin n` form and apply the exact
single-maximum algebra.  The maximum witnesses are supplied by the bitplane validation
layer; this theorem performs the semantic reindexing. -/
theorem indexedTiedPass_iff_single_maximum
    (lines : List (Finset V)) (x : Finset V) (mb : Nat)
    (hmax : ∀ i : Fin lines.length,
      (lines[i]).card = x.card → interCountList lines lines[i] ≤ mb)
    (hexists : ∃ i : Fin lines.length,
      (lines[i]).card = x.card ∧ interCountList lines lines[i] = mb) :
    IndexedTiedPass lines x ↔
      interCountList lines x ≥ mb ∧
        (interCountList lines x ≠ mb ∨
          ¬ ∃ i : Fin lines.length,
            (lines[i]).card = x.card ∧ interCountList lines lines[i] = mb ∧
              Intersects lines[i] x) := by
  let base : Fin lines.length → Nat := fun i => interCountList lines lines[i]
  let ic : Fin lines.length → Bool := fun i => decide (Intersects lines[i] x)
  let tied : Fin lines.length → Prop := fun i => (lines[i]).card = x.card
  have hline :
      (∀ i : Fin lines.length, tied i →
        interCountList lines x ≥ base i + (if ic i then 1 else 0)) ↔
      interCountList lines x ≥ mb ∧
        (interCountList lines x ≠ mb ∨
          ¬ ∃ i : Fin lines.length, tied i ∧ base i = mb ∧ ic i = true) :=
    tied_pass_iff_single_maximum base ic tied mb (interCountList lines x) hmax hexists
  have hline' :
      (∀ i : Fin lines.length, tied i →
        interCountList lines x ≥ base i + (if ic i then 1 else 0)) ↔
      interCountList lines x ≥ mb ∧
        (interCountList lines x ≠ mb ∨
          ¬ ∃ i : Fin lines.length,
            (lines[i]).card = x.card ∧ interCountList lines lines[i] = mb ∧
              Intersects lines[i] x) := by
    simpa [base, ic, tied] using hline
  rw [← hline']
  constructor
  · intro h i hti
    have hh := h i.val i.isLt hti
    by_cases hix : Intersects lines[i] x
    · have hic : ic i = true := decide_eq_true hix
      simp [base, ic, tied, hic]
      exact hh
    · have hic : ic i = false := decide_eq_false hix
      simp [base, ic, tied, hic]
      exact hh
  · intro h i hi hcard
    let ii : Fin lines.length := ⟨i, hi⟩
    have hh := h ii hcard
    by_cases hix : Intersects lines[i] x
    · have hic : ic ii = true := decide_eq_true hix
      simp [base, ic, tied, ii, hic] at hh
      exact hh
    · have hic : ic ii = false := decide_eq_false hix
      simp [base, ic, tied, ii, hic] at hh
      exact hh

#print axioms indexedTiedPass_iff_single_maximum

#print axioms indexedTiedPass_iff_tiedPass

end SizeInterListModel


namespace BitplaneLaneGeometry

open BitplaneScanLogic BitplaneCount4 SizeInterMaximality

/-- The line represented by one row of vertex planes at one bit lane. -/
def laneLine (lv : List Nat) (lane : Nat) : Finset (Fin 13) :=
  Finset.univ.filter (fun v => laneBit (lv.getD v.val 0) lane = true)

theorem mem_laneLine (lv : List Nat) (lane : Nat) (v : Fin 13) :
    v ∈ laneLine lv lane ↔ laneBit (lv.getD v.val 0) lane = true := by
  simp [laneLine]

/-- Vertex indices of a finset, in the exact format used by generated candidate lists. -/
noncomputable def vertValList (x : Finset (Fin 13)) : List Nat :=
  x.toList.map Fin.val

/-- Lane-level OR over candidate vertex planes is exactly geometric intersection with the
lane's line, when the candidate list is the vertex list of `x`. -/
theorem icValFor_vertValList_eq_intersects
    (lv : List Nat) (lane : Nat) (x : Finset (Fin 13)) :
    icValFor lv (vertValList x) lane = true ↔ Intersects (laneLine lv lane) x := by
  unfold icValFor vertValList Intersects
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨v, hv, hbit⟩
    rw [List.mem_map] at hv
    rcases hv with ⟨a, ha, hva⟩
    have haL : a ∈ laneLine lv lane := by
      rw [mem_laneLine]
      subst hva
      exact hbit
    exact ⟨a, Finset.mem_inter.mpr ⟨haL, Finset.mem_toList.mp ha⟩⟩
  · intro h
    rcases h with ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    apply List.any_eq_true.mpr
    refine ⟨a.val, ?_, ?_⟩
    · rw [List.mem_map]
      exact ⟨a, Finset.mem_toList.mpr ha.2, rfl⟩
    · exact (mem_laneLine lv lane a).mp ha.1

open SizeInterListModel

def intersectsCountList (lines : List (Finset (Fin 13))) (x : Finset (Fin 13)) : Nat :=
  (lines.map fun m => if Intersects m x then 1 else 0).sum

/-- The bitplane count of candidate-intersection planes is exactly the number of lane
lines intersecting `x`. -/
theorem countBoolVal_icVals_eq_intersectsCount
    (lineVertexPlanes : List (List Nat)) (lane : Nat) (x : Finset (Fin 13)) :
    countBoolVal (icVals lineVertexPlanes (vertValList x) lane) =
      intersectsCountList (lineVertexPlanes.map fun lv => laneLine lv lane) x := by
  induction lineVertexPlanes with
  | nil => rfl
  | cons lv lvs ih =>
      change bval (icValFor lv (vertValList x) lane) +
          countBoolVal (icVals lvs (vertValList x) lane) =
        (if Intersects (laneLine lv lane) x then 1 else 0) +
          intersectsCountList (lvs.map fun lv => laneLine lv lane) x
      rw [ih]
      have hh := icValFor_vertValList_eq_intersects lv lane x
      by_cases hix : Intersects (laneLine lv lane) x
      · have hb : icValFor lv (vertValList x) lane = true := hh.mpr hix
        simp [hb, hix]
        rfl
      · have hb : icValFor lv (vertValList x) lane = false := by
          cases hbv : icValFor lv (vertValList x) lane
          · rfl
          · exact False.elim (hix (hh.mp hbv))
        simp [hb, hix]
        rfl

theorem intersectsCount_eq_interCountList_of_notMem
    (lines : List (Finset (Fin 13))) (x : Finset (Fin 13)) (hx : x ∉ lines) :
    intersectsCountList lines x = interCountList lines x := by
  induction lines with
  | nil => rfl
  | cons m ms ih =>
      have hxm : x ≠ m := by
        intro h
        exact hx (by simp [h])
      have hxms : x ∉ ms := by
        intro h
        exact hx (by simp [h])
      change (if Intersects m x then 1 else 0) + intersectsCountList ms x =
        (if m ≠ x ∧ Intersects m x then 1 else 0) + interCountList ms x
      rw [ih hxms]
      have hmx : m ≠ x := fun h => hxm h.symm
      by_cases hix : Intersects m x
      · simp [hix, hmx]
      · simp [hix, hmx]

theorem zip_map_same {α β γ} (f : α → β) (g : α → γ) : ∀ l : List α,
    (l.map f).zip (l.map g) = l.map (fun x => (f x, g x))
  | [] => rfl
  | x :: xs => by simp [zip_map_same f g xs]

theorem any_zip_map_same {α} (f : α → Nat) (g : α → Nat) (p : Nat → Nat → Bool) :
    ∀ l : List α,
    (((l.map f).zip (l.map g)).any fun q => p q.1 q.2) =
      l.any (fun x => p (f x) (g x)) := by
  intro l
  rw [zip_map_same, List.any_map]
  rfl

/-- If argmax planes are aligned line-by-line with the input planes, `hitMaxVal` is simply
the row-list existential “this line intersects the candidate and is marked argmax”. -/

theorem any_zip_map_same_pair {α β γ} (f : α → β) (g : α → γ) (p : β × γ → Bool) :
    ∀ l : List α,
    (((l.map f).zip (l.map g)).any p) =
      l.any (fun x => p (f x, g x)) := by
  intro l
  rw [zip_map_same, List.any_map]
  rfl

theorem hitMaxVal_aligned (lineVertexPlanes : List (List Nat)) (cand : List Nat)
    (amOf : List Nat → Nat) (lane : Nat) :
    hitMaxVal (icPlanes' lineVertexPlanes cand)
        (lineVertexPlanes.map amOf) lane =
      lineVertexPlanes.any (fun lv =>
        icValFor lv cand lane && laneBit (amOf lv) lane) := by
  unfold hitMaxVal icPlanes'
  rw [any_zip_map_same_pair]
  apply List.any_congr rfl
  intro lv
  rw [laneBit_icPlaneFor]

/-- Semantic interpretation of aligned hit planes: a hit is exactly a line that both
intersects the candidate and satisfies the per-line argmax predicate. -/
theorem hitMaxVal_aligned_iff_exists
    (lineVertexPlanes : List (List Nat)) (lane : Nat) (x : Finset (Fin 13))
    (amOf : List Nat → Nat) (P : List Nat → Prop)
    (ham : ∀ lv ∈ lineVertexPlanes,
      (laneBit (amOf lv) lane = true) ↔ P lv) :
    hitMaxVal (icPlanes' lineVertexPlanes (vertValList x))
        (lineVertexPlanes.map amOf) lane = true ↔
      ∃ lv ∈ lineVertexPlanes, Intersects (laneLine lv lane) x ∧ P lv := by
  rw [hitMaxVal_aligned]
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨lv, hlv, hboth⟩
    rw [Bool.and_eq_true] at hboth
    rcases hboth with ⟨hic, hambit⟩
    exact ⟨lv, hlv,
      (icValFor_vertValList_eq_intersects lv lane x).mp hic,
      (ham lv hlv).mp hambit⟩
  · intro h
    rcases h with ⟨lv, hlv, hinter, hp⟩
    apply List.any_eq_true.mpr
    refine ⟨lv, hlv, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(icValFor_vertValList_eq_intersects lv lane x).mpr hinter,
      (ham lv hlv).mpr hp⟩

theorem exists_laneLine_mem_iff_fin
    (lineVertexPlanes : List (List Nat)) (lane : Nat) (P : Finset (Fin 13) → Prop) :
    (∃ lv ∈ lineVertexPlanes, P (laneLine lv lane)) ↔
      ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
        P ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) := by
  constructor
  · intro h
    rcases h with ⟨lv, hlv, hp⟩
    rcases List.mem_iff_getElem.mp hlv with ⟨i, hi, rfl⟩
    have himap : i < (lineVertexPlanes.map fun lv => laneLine lv lane).length := by
      simpa using hi
    refine ⟨⟨i, himap⟩, ?_⟩
    have hm : ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]'himap) =
        laneLine lineVertexPlanes[i] lane := List.getElem_map _
    change P ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]'himap)
    rw [hm]
    exact hp
  · intro h
    rcases h with ⟨i, hp⟩
    have hi : i.val < lineVertexPlanes.length := by
      simpa using i.isLt
    refine ⟨lineVertexPlanes[i.val], List.getElem_mem hi, ?_⟩
    have hm : ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) =
        laneLine lineVertexPlanes[i.val] lane := List.getElem_map _
    rwa [hm] at hp

#print axioms exists_laneLine_mem_iff_fin

#print axioms hitMaxVal_aligned_iff_exists

#print axioms hitMaxVal_aligned


theorem intersects_symm (a b : Finset (Fin 13)) :
    Intersects a b ↔ Intersects b a := by
  constructor
  · intro h
    rcases h with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1⟩⟩
  · intro h
    rcases h with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1⟩⟩

/-- Pairwise intersection bitplanes over all 13 vertices reflect exact geometric
intersection of the two lane lines. -/
theorem lineInterVal_range13_eq_intersects
    (lv1 lv2 : List Nat) (lane : Nat) :
    lineInterVal lv1 lv2 (List.range 13) lane = true ↔
      Intersects (laneLine lv1 lane) (laneLine lv2 lane) := by
  unfold lineInterVal Intersects
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨v, hv, hboth⟩
    rw [Bool.and_eq_true] at hboth
    rcases hboth with ⟨hb1, hb2⟩
    have hvlt : v < 13 := List.mem_range.mp hv
    let a : Fin 13 := ⟨v, hvlt⟩
    have ha1 : a ∈ laneLine lv1 lane := by
      rw [mem_laneLine]
      exact hb1
    have ha2 : a ∈ laneLine lv2 lane := by
      rw [mem_laneLine]
      exact hb2
    exact ⟨a, Finset.mem_inter.mpr ⟨ha1, ha2⟩⟩
  · intro h
    rcases h with ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    apply List.any_eq_true.mpr
    refine ⟨a.val, List.mem_range.mpr a.isLt, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(mem_laneLine lv1 lane a).mp ha.1, (mem_laneLine lv2 lane a).mp ha.2⟩

def interPlanesFor (lineVertexPlanes : List (List Nat)) (lv : List Nat) : List Nat :=
  lineVertexPlanes.map fun lv2 => lineInterPlane lv lv2 (List.range 13)

/-- The bitplane count of pairwise intersection planes is exactly the number of lane
lines intersecting the selected lane line (including the selected line itself). -/
theorem countVal_interPlanesFor_eq_intersectsCount
    (lineVertexPlanes : List (List Nat)) (lv : List Nat) (lane : Nat) :
    countVal (interPlanesFor lineVertexPlanes lv) lane =
      intersectsCountList (lineVertexPlanes.map fun lv2 => laneLine lv2 lane)
        (laneLine lv lane) := by
  induction lineVertexPlanes with
  | nil => rfl
  | cons lv2 lvs ih =>
      change bval (laneBit (lineInterPlane lv lv2 (List.range 13)) lane) +
          countVal (interPlanesFor lvs lv) lane =
        (if Intersects (laneLine lv2 lane) (laneLine lv lane) then 1 else 0) +
          intersectsCountList (lvs.map fun lv3 => laneLine lv3 lane) (laneLine lv lane)
      rw [ih]
      have hb := laneBit_lineInterPlane lv lv2 (List.range 13) lane
      have hh := lineInterVal_range13_eq_intersects lv lv2 lane
      by_cases hix : Intersects (laneLine lv2 lane) (laneLine lv lane)
      · have hv : lineInterVal lv lv2 (List.range 13) lane = true := hh.mpr ((intersects_symm _ _).mpr hix)
        have hp : laneBit (lineInterPlane lv lv2 (List.range 13)) lane = true := by
          rw [hb]
          exact hv
        simp [hp, hix]
        rfl
      · have hv : lineInterVal lv lv2 (List.range 13) lane = false := by
          cases hv0 : lineInterVal lv lv2 (List.range 13) lane
          · rfl
          · exact False.elim (hix ((intersects_symm _ _).mp (hh.mp hv0)))
        have hp : laneBit (lineInterPlane lv lv2 (List.range 13)) lane = false := by
          rw [hb]
          exact hv
        simp [hp, hix]
        rfl

#print axioms countVal_interPlanesFor_eq_intersectsCount

#print axioms lineInterVal_range13_eq_intersects

#print axioms countBoolVal_icVals_eq_intersectsCount
/-- `intersectsCountList` counts the target line itself, while `interCountList` excludes it.
For a nodup line list their difference is exactly the self-intersection indicator. -/
theorem intersectsCountList_eq_interCountList_add_self
    (lines : List (Finset (Fin 13))) (L : Finset (Fin 13))
    (hmem : L ∈ lines) (hnd : lines.Nodup) :
    intersectsCountList lines L =
      interCountList lines L + (if Intersects L L then 1 else 0) := by
  induction lines with
  | nil => cases hmem
  | cons m ms ih =>
      have hndm : m ∉ ms := (List.nodup_cons.mp hnd).1
      have hndms : ms.Nodup := (List.nodup_cons.mp hnd).2
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hlms
      ·
        have hnot : L ∉ ms := hndm
        have htail := intersectsCount_eq_interCountList_of_notMem ms L hnot
        change (if Intersects L L then 1 else 0) + intersectsCountList ms L =
          ((if L ≠ L ∧ Intersects L L then 1 else 0) + interCountList ms L) +
            (if Intersects L L then 1 else 0)
        rw [htail]
        simp
        omega
      · have hne : m ≠ L := by
          intro h
          exact hndm (h.symm ▸ hlms)
        have hrec := ih hlms hndms
        change (if Intersects m L then 1 else 0) + intersectsCountList ms L =
          ((if m ≠ L ∧ Intersects m L then 1 else 0) + interCountList ms L) +
            (if Intersects L L then 1 else 0)
        have hhead : (if m ≠ L ∧ Intersects m L then 1 else 0) =
            (if Intersects m L then 1 else 0) := by
          simp [hne]
        rw [hhead, hrec]
        omega

/-- Removing the unique target line turns inclusive intersection counting into exactly
`interCountList`. -/
theorem intersectsCount_erase_eq_interCountList
    (lines : List (Finset (Fin 13))) (L : Finset (Fin 13))
    (hmem : L ∈ lines) (hnd : lines.Nodup) :
    intersectsCountList (lines.erase L) L = interCountList lines L := by
  induction lines with
  | nil => cases hmem
  | cons m ms ih =>
      have hndm : m ∉ ms := (List.nodup_cons.mp hnd).1
      have hndms : ms.Nodup := (List.nodup_cons.mp hnd).2
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hlms
      · have hnot : L ∉ ms := hndm
        have htail := intersectsCount_eq_interCountList_of_notMem ms L hnot
        simp [List.erase_cons_head, htail]
        change interCountList ms L =
          (if L ≠ L ∧ Intersects L L then 1 else 0) + interCountList ms L
        simp
      · have hne : m ≠ L := by
          intro h
          exact hndm (h.symm ▸ hlms)
        have hrec := ih hlms hndms
        have hhead : (if m ≠ L ∧ Intersects m L then 1 else 0) =
            (if Intersects m L then 1 else 0) := by
          simp [hne]
        simp [List.erase_cons_tail, hne]
        change (if Intersects m L then 1 else 0) + intersectsCountList (ms.erase L) L =
          (if m ≠ L ∧ Intersects m L then 1 else 0) + interCountList ms L
        rw [hrec, hhead]

def interPlanesExcludingIdx (lineVertexPlanes : List (List Nat))
    (i : Fin lineVertexPlanes.length) : List Nat :=
  (lineVertexPlanes.eraseIdx i.val).map fun lv2 =>
    lineInterPlane (lineVertexPlanes[i]) lv2 (List.range 13)

#print axioms intersectsCount_erase_eq_interCountList

#print axioms intersectsCountList_eq_interCountList_add_self

#print axioms intersectsCount_eq_interCountList_of_notMem

#print axioms icValFor_vertValList_eq_intersects

end BitplaneLaneGeometry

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

inductive NTree where
  | leaf (x : Nat)
  | node (l r : NTree)

def lookupTree : Nat → NTree → Nat → Nat
  | 0, NTree.leaf x, _ => x
  | d+1, NTree.node l r, i => lookupTree d (if i.testBit d then r else l) i
  | _, _, _ => 0

def checkType1 (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  blocks.all (· < 8192) && E19Atomic.modCertOK 13 blocks packed ov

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

/-- Type1 tag, stored at bit127; type0 rows never use bits above 120. -/
def terminalEntryType1 (e : Nat) : Bool := decide (((e >>> 127) &&& 1) = 1)
def terminalEntryT1Index (e : Nat) : Nat := (e >>> 1) &&& 8191

def terminalRowDenseOK (term1At : Nat → Nat × List (Nat × Nat × Nat))
    (e : Nat) (bs : List Nat) : Bool :=
  terminalEntryValid e &&
    if terminalEntryType1 e then
      let r := term1At (terminalEntryT1Index e)
      checkType1 bs r.1 r.2
    else
      E19AtomicMask.termRowOK 13 (terminalEntryW e) bs (terminalEntryPacked e)

def terminalNodeDenseOK (target : Nat) (core : List Nat)
    (extOfNode : Nat → List Nat) (candAt termEntryAt : Nat → Nat)
    (term1At : Nat → Nat × List (Nat × Nat × Nat)) (i : Nat) : Bool :=
  let t := extOfNode i
  let bs := core ++ t.map candAt
  let exact := decide (popc (supBits bs) = target)
  let e := termEntryAt i
  if exact then terminalRowDenseOK term1At e bs else decide (e = 0)

def scanTerminalListT1 (target : Nat) (core : List Nat)
    (extOfNode : Nat → List Nat) (candAt termEntryAt : Nat → Nat)
    (term1At : Nat → Nat × List (Nat × Nat × Nat)) (inds : List Nat) : Bool :=
  inds.all (terminalNodeDenseOK target core extOfNode candAt termEntryAt term1At)

def scanTerminalNodesT1 (target : Nat) (core : List Nat)
    (extOfNode : Nat → List Nat) (candAt termEntryAt : Nat → Nat)
    (term1At : Nat → Nat × List (Nat × Nat × Nat)) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, limit, i =>
    if limit ≤ i then true else
    let t := extOfNode i
    let bs := core ++ t.map candAt
    let exact := decide (popc (supBits bs) = target)
    let e := termEntryAt i
    if exact then
      terminalRowDenseOK term1At e bs &&
        scanTerminalNodesT1 target core extOfNode candAt termEntryAt term1At fuel limit (i+1)
    else
      decide (e = 0) && scanTerminalNodesT1 target core extOfNode candAt termEntryAt term1At fuel limit (i+1)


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

namespace E19FastSatTarget

open E19AtomicMask E19Sat E19E2E E19SatTarget

def bits (x pos len : Nat) : Nat := (x >>> pos) &&& ((1 <<< len) - 1)
def permFastAt (permChunks : List (List Nat)) (i : Nat) : Nat :=
  (permChunks.getD (i/16) []).getD (i%16) 0

def attemptOKFast (core candL : List Nat) (permCount : Nat) (permChunks : List (List Nat)) (mem : List Nat → Bool)
    (bs : List Nat) (b : Nat) (wt : Nat × List Nat) : Bool :=
  decide (wt.1 < permCount) && mem wt.2 &&
    setEqB ((b :: bs).map (applyMaskPos 13 (permFastAt permChunks wt.1))) (blocksOf core candL wt.2)

def checkNodeTargetFast (target : Nat) (core candL : List Nat) (permCount : Nat) (permChunks : List (List Nat))
    (mem : List Nat → Bool) (bs ext : List Nat) (cst : Nat) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], _ => true
  | bc :: cs, ws =>
    if quickLegal ext cst bc then
      if quickViable target bs cst bc then
        match ws with
        | w :: ws' => attemptOKFast core candL permCount permChunks mem bs bc.1 w &&
          checkNodeTargetFast target core candL permCount permChunks mem bs ext cst cs ws'
        | [] => false
      else checkNodeTargetFast target core candL permCount permChunks mem bs ext cst cs ws
    else checkNodeTargetFast target core candL permCount permChunks mem bs ext cst cs ws

def satOKTargetFast (target : Nat) (core candL : List Nat) (candC : List (Nat × Nat))
    (permCount : Nat) (permChunks : List (List Nat)) (mem : List Nat → Bool)
    (nodes : List (List Nat × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    wfBlocks (blocksOf core candL nw.1) &&
      checkNodeTargetFast target core candL permCount permChunks mem (blocksOf core candL nw.1)
        (nw.1.map (fun a => candL.getD a 0)) (costL (blocksOf core candL nw.1)) candC nw.2

end E19FastSatTarget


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
  | empty =>
      simp [encode]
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
        change hm < 2 ^ 16 at hmb16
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
  have base := atomic_chain chkpre row0 hrow0 hrow0empty (by omega) b hbM hM ws hlen wsize worder wlinear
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


open Finset E19Atomic

namespace E19AtomicMask

open Finset


/-! ### Bit-level relabeling -/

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

/-! ### Semantic permutation from `permOK` -/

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


/-!
Terminal bridge: proofcert type0 (round-robin `(p u + p v) % n` + block colors)
reduced to the already-proved `modCertOK → colorOK → colored` chain by relabeling
the state with the vertex permutation `p` (encoded with `pos w i`, 5 bits/vertex).
-/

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

/-! ### `colored` is invariant under vertex relabeling -/

def Colored {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ c : Finset (Fin n) → Fin n, ∀ A B, eligible F A → eligible F B → A ≠ B →
    (A ∩ B).Nonempty → c A ≠ c B

theorem colored_of_image {n : ℕ} (e : Fin n ≃ Fin n) (F : Finset (Finset (Fin n)))
    (h : Colored (F.image (Finset.map e.toEmbedding))) : Colored F := by
  classical
  obtain ⟨c, hc⟩ := h
  have elig : ∀ A, eligible F A → eligible (F.image (Finset.map e.toEmbedding)) (A.map e.toEmbedding) := by
    intro A hA
    rcases hA with hA | ⟨h2, hlin⟩
    · exact Or.inl (mem_image_of_mem _ hA)
    · refine Or.inr ⟨by rw [card_map]; exact h2, ?_⟩
      intro U hU
      obtain ⟨U0, hU0, rfl⟩ := mem_image.mp hU
      rw [← map_inter, card_map]
      exact hlin U0 hU0
  refine ⟨fun A => c (A.map e.toEmbedding), ?_⟩
  intro A B hA hB hne hmeet
  exact hc _ _ (elig A hA) (elig B hB) (fun h => hne (map_injective _ h))
    (by rw [← map_inter]; exact hmeet.map)

/-! ### Type0 terminal row checker and its soundness -/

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

theorem termRow_sound {n w packed : ℕ} (hn : 0 < n) {blocks : List ℕ}
    (hrow : termRowOK n w blocks packed = true) :
    Colored (blocks.toFinset.image (decode n)) := by
  simp only [termRowOK, Bool.and_eq_true] at hrow
  obtain ⟨⟨⟨hp, _⟩, hb'⟩, hm⟩ := hrow
  have hc := row_colored_groups hn _ _ hb' (modCert_colorOK hm)
  rw [image_relabel hn hp] at hc
  exact colored_of_image _ _ hc

/-- Generic: an untrusted oracle producing `packed`, rechecked. -/
theorem termRow_sound_oracle {n w : ℕ} (hn : 0 < n) {blocks : List ℕ}
    (oracle : ℕ → List ℕ → Option ℕ)
    (h : (match oracle w blocks with
          | some packed => termRowOK n w blocks packed
          | none => false) = true) :
    Colored (blocks.toFinset.image (decode n)) := by
  cases ho : oracle w blocks with
  | none => rw [ho] at h; exact absurd h (by simp)
  | some packed => rw [ho] at h; exact termRow_sound hn h

end E19AtomicMask


/-!
Concrete saturation checker ⇒ `legalStepProp`-shaped abstract step.

* Node keys `t : List ℕ` (candidate indices); `stateOf t` is the decoded finset of
  `core ++ t.map cand`.  No parse correctness: `mem` is ANY membership function and the
  catalog is *defined* as `{t // mem t}`; the only requirement is that every member node
  was checked (`hmem`).
* Witnesses `(w, t')` are untrusted (decoded from any bitstream); each is rechecked by
  `permOK` + set equality of the relabeled block list with `t'`'s block list.
* No core-automorphism check is needed: set equality already includes the core.
-/

open Finset E19Atomic E19AtomicMask

namespace E19Sat

abbrev img (e : Fin 13 ≃ Fin 13) (W : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  W.image (Finset.map e.toEmbedding)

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
  rw [← card_map, h, popc_eq_sum, Finset.card_filter]

def stateOf (core candL t : List ℕ) : Finset (Finset (Fin 13)) :=
  (blocksOf core candL t).toFinset.image (decode 13)

theorem satOK_append (core candL : List ℕ) (candC : List (ℕ × ℕ)) (perms : List ℕ)
    (mem : List ℕ → Bool) (a b : List (List ℕ × List (ℕ × List ℕ))) :
    satOK core candL candC perms mem (a ++ b) =
      (satOK core candL candC perms mem a && satOK core candL candC perms mem b) := by
  simp [satOK, List.all_append]

/-! ### Semantic legality -/

def costF (W : Finset (Finset (Fin 13))) : ℕ := ∑ U ∈ W, costof U.card

def Legal (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Prop :=
  3 ≤ B.card ∧ B.card ≤ 5 ∧ (∀ U ∈ W, (B ∩ U).card ≤ 1) ∧ costF W + costof B.card ≤ 23

theorem costF_img (e : Fin 13 ≃ Fin 13) (W : Finset (Finset (Fin 13))) :
    costF (img e W) = costF W := by
  unfold costF img
  rw [sum_image (fun x _ y _ h => map_injective _ h)]
  simp [card_map]

theorem legal_img {e : Fin 13 ≃ Fin 13} {W : Finset (Finset (Fin 13))} {B : Finset (Fin 13)}
    (h : Legal W B) : Legal (img e W) (B.map e.toEmbedding) := by
  obtain ⟨h3, h5, hlin, hc⟩ := h
  refine ⟨by rw [card_map]; exact h3, by rw [card_map]; exact h5, ?_, ?_⟩
  · intro U hU
    obtain ⟨U0, hU0, rfl⟩ := mem_image.mp hU
    rw [← map_inter, card_map]; exact hlin U0 hU0
  · rw [costF_img, card_map]; exact hc

/-! ### Bit-level bridge -/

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

theorem checkNode_sound {core candL perms : List ℕ} {mem : List ℕ → Bool} {bs ext : List ℕ}
    {cst : ℕ} : ∀ (cs : List (ℕ × ℕ)) (ws : List (ℕ × List ℕ)),
      checkNode core candL perms mem bs ext cst cs ws = true →
      ∀ bc ∈ cs, quickLegal ext cst bc = true →
        ∃ w, attemptOK core candL perms mem bs bc.1 w = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hl
    unfold checkNode at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hl] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons w ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨w, h.1⟩
    · by_cases hc : quickLegal ext cst c = true
      · rw [if_pos hc] at h
        cases ws with
        | nil => exact absurd h (by simp)
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          exact ih ws' h.2 b hb' hl
      · rw [if_neg hc] at h
        exact ih ws h b hb' hl

theorem quickLegal_of_legalBits {core ext : List ℕ} {b : ℕ}
    (h : legalBits (core ++ ext) b = true) :
    quickLegal ext (costL (core ++ ext)) (b, costof (popc b)) = true := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_append] at h
  simp only [quickLegal, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h.1.2.2, h.2⟩

theorem setEqL_toFinset {xs ys : List ℕ} (h : setEqL xs ys = true) : xs.toFinset = ys.toFinset := by
  simp only [setEqL, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  ext x; simp only [List.mem_toFinset]
  exact ⟨h.1 x, h.2 x⟩

theorem testBit_setBits : ∀ (xs : List ℕ) (x : ℕ), (setBits xs).testBit x = decide (x ∈ xs)
  | [], x => by simp [setBits]
  | b :: bs, x => by
    rw [setBits, Nat.testBit_or, testBit_setBits bs x, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : x = b
    · simp [h]
    · have h' : b ≠ x := fun e => h e.symm
      simp [h, h']

theorem setEqB_toFinset {xs ys : List ℕ} (h : setEqB xs ys = true) : xs.toFinset = ys.toFinset := by
  exact setEqL_toFinset h

/-! ### Main: checker ⇒ abstract saturation step -/

theorem sat_step {core candL : List ℕ} {candC : List (ℕ × ℕ)} {perms : List ℕ}
    {mem : List ℕ → Bool} {nodes : List (List ℕ × List (ℕ × List ℕ))}
    (hsat : satOK core candL candC perms mem nodes = true) (hc : candL = candList core)
    (hcc : candC = candCost candL) (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ ws, (t, ws) ∈ nodes)
    (t : List ℕ) (ht : mem t = true) (e : Fin 13 ≃ Fin 13)
    (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13))
    (hW : stateOf core candL t = img e W) (hL : Legal W B) :
    ∃ t', mem t' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      stateOf core candL t' = img e' (insert B W) := by
  classical
  obtain ⟨ws, hws⟩ := hmem t ht
  have hnode := List.all_eq_true.mp hsat _ hws
  simp only [Bool.and_eq_true] at hnode
  obtain ⟨hwf, hchk⟩ := hnode
  set bs := blocksOf core candL t with hbs
  have hL1 : Legal (bs.toFinset.image (decode 13)) (B.map e.toEmbedding) := by
    have := legal_img (e := e) hL
    rw [← hW] at this; exact this
  have hlb := legalBits_of_legal hwf hL1
  have hin : encode (B.map e.toEmbedding) ∈ candL := by
    rw [hc]; exact mem_candList (legalBits_core hlb)
  have hinC : (encode (B.map e.toEmbedding), costof (popc (encode (B.map e.toEmbedding)))) ∈ candC := by
    rw [hcc]; exact List.mem_map.mpr ⟨_, hin, rfl⟩
  obtain ⟨⟨pid, t'⟩, hatt⟩ := checkNode_sound candC ws hchk _ hinC (quickLegal_of_legalBits hlb)
  simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨hpid, hm'⟩, hse⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by norm_num : 0 < 13) hp with hg
  refine ⟨t', hm', e.trans g, ?_⟩
  have h1 : stateOf core candL t' =
      (((encode (B.map e.toEmbedding)) :: bs).toFinset.image (decode 13)).image
        (Finset.map g.toEmbedding) := by
    unfold stateOf
    rw [← setEqB_toFinset hse, image_relabel]
  rw [h1, List.toFinset_cons, image_insert, decode_encode]
  have h2 : bs.toFinset.image (decode 13) = img e W := hW
  rw [h2]
  ext X
  simp only [img, mem_image, mem_insert]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rcases hY with rfl | ⟨Z, hZ, rfl⟩
    · exact ⟨B, Or.inl rfl, by rw [Finset.map_map]; rfl⟩
    · exact ⟨Z, Or.inr hZ, by rw [Finset.map_map]; rfl⟩
  · rintro ⟨Z, hZ, rfl⟩
    rcases hZ with rfl | hZ
    · exact ⟨Z.map e.toEmbedding, Or.inl rfl, by rw [Finset.map_map]; rfl⟩
    · exact ⟨Z.map e.toEmbedding, Or.inr ⟨Z, hZ, rfl⟩, by rw [Finset.map_map]; rfl⟩

end E19Sat


namespace BitplaneMaskBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4
open E19Atomic E19AtomicMask E19Sat

/-- If every vertex plane agrees bitwise with a 13-bit mask at a lane, the lane line is
exactly the decoded mask.  This is the input-consistency bridge generated bitplane
certificates must supply. -/
theorem laneLine_eq_decode_of_bitwise
    (lv : List Nat) (lane mask : Nat)
    (hmask : ∀ v : Fin 13,
      laneBit (lv.getD v.val 0) lane = mask.testBit v.val) :
    laneLine lv lane = decode 13 mask := by
  ext v
  rw [mem_laneLine]
  simp [decode]
  exact hmask v

/-- A cardinality consequence of mask input consistency. -/
theorem laneLine_card_eq_popc_of_bitwise
    (lv : List Nat) (lane mask : Nat)
    (hmask : ∀ v : Fin 13,
      laneBit (lv.getD v.val 0) lane = mask.testBit v.val) :
    (laneLine lv lane).card = popc mask := by
  rw [laneLine_eq_decode_of_bitwise lv lane mask hmask, card_decode]

/-- Pointwise mask consistency lifts a whole row of vertex planes to the corresponding
list of decoded masks. -/
theorem laneLines_eq_decode_map_of_forall₂
    (lineVertexPlanes : List (List Nat)) (masks : List Nat) (lane : Nat)
    (hmask : List.Forall₂ (fun lv mask => ∀ v : Fin 13,
      laneBit (lv.getD v.val 0) lane = mask.testBit v.val) lineVertexPlanes masks) :
    (lineVertexPlanes.map fun lv => laneLine lv lane) = masks.map (decode 13) := by
  induction hmask with
  | nil => rfl
  | cons hvh htail ih =>
      simp [laneLine_eq_decode_of_bitwise _ _ _ hvh, ih]

theorem decode13_injective_of_lt8192 {a b : Nat} (ha : a < 8192) (hb : b < 8192)
    (h : decode 13 a = decode 13 b) : a = b := by
  have henc := congrArg encode h
  have ha' : a < 2 ^ 13 := by norm_num at ha ⊢; exact ha
  have hb' : b < 2 ^ 13 := by norm_num at hb ⊢; exact hb
  rw [encode_decode ha', encode_decode hb'] at henc
  exact henc

theorem nodup_decode13_map_of_nodup (masks : List Nat) (hnd : masks.Nodup)
    (hb : ∀ m ∈ masks, m < 8192) :
    (masks.map (decode 13)).Nodup := by
  apply (List.nodup_map_iff_inj_on hnd).mpr
  intro x hx y hy hxy
  exact decode13_injective_of_lt8192 (hb x hx) (hb y hy) hxy

theorem toFinset_decode13_map (masks : List Nat) :
    (masks.map (decode 13)).toFinset = masks.toFinset.image (decode 13) := by
  ext x
  simp

#print axioms decode13_injective_of_lt8192
#print axioms nodup_decode13_map_of_nodup
#print axioms toFinset_decode13_map

#print axioms laneLines_eq_decode_map_of_forall₂

#print axioms laneLine_eq_decode_of_bitwise
#print axioms laneLine_card_eq_popc_of_bitwise

end BitplaneMaskBridge


namespace BitplaneScanSemanticBridge

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic BitplaneLaneGeometry
open SizeInterMaximality SizeInterListModel

/-- Lane-level semantic soundness of the reflected size/intersection scan.

`lineVertexPlanes` is the bitplane input for the parent lines; the semantic parent list at
this lane is obtained by `laneLine`.  The argmax/hit interpretation and maximum witnesses
are exactly the once-per-batch facts validated separately by the certificate. -/
theorem tiedPass_of_scanPassPlane_lane
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (ams : List Nat) (mb : Vec4)
    (x : Finset (Fin 13))
    (hxnot : x ∉ lineVertexPlanes.map fun lv => laneLine lv lane)
    (hlen : (lineVertexPlanes.map fun lv => laneLine lv lane).length ≤ 15)
    (hmax : ∀ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card →
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) ≤ val4 mb lane)
    (hexists : ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane)
    (hhit : hitMaxVal (icPlanes' lineVertexPlanes (vertValList x)) ams lane = true ↔
      ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
        ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
          interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
            ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane ∧
          Intersects ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) x)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x)) ams mb) lane = true) :
    IndexedTiedPass (lineVertexPlanes.map fun lv => laneLine lv lane) x := by
  let lines : List (Finset (Fin 13)) := lineVertexPlanes.map fun lv => laneLine lv lane
  let cand : List Nat := vertValList x
  let ics : List Nat := icPlanes' lineVertexPlanes cand
  have hcount0 : countVal ics lane = countBoolVal (icVals lineVertexPlanes cand lane) :=
    countVal_icPlanes_eq lineVertexPlanes cand lane
  have hcount1 : countBoolVal (icVals lineVertexPlanes cand lane) =
      intersectsCountList lines x :=
    countBoolVal_icVals_eq_intersectsCount lineVertexPlanes lane x
  have hcount2 : intersectsCountList lines x = interCountList lines x :=
    intersectsCount_eq_interCountList_of_notMem lines x hxnot
  have hcount : countVal ics lane = interCountList lines x := by
    rw [hcount0, hcount1, hcount2]
  have hlics : ics.length ≤ 15 := by
    unfold ics icPlanes'
    simpa [lines] using hlen
  have hform := scanPassPlane_correct hl ics ams mb hlics
  rw [hpass] at hform
  have hor : countVal ics lane > val4 mb lane ∨
      (countVal ics lane = val4 mb lane ∧ hitMaxVal ics ams lane = false) :=
    of_decide_eq_true hform.symm
  have hright :
      interCountList lines x ≥ val4 mb lane ∧
        (interCountList lines x ≠ val4 mb lane ∨
          ¬ ∃ i : Fin lines.length,
            lines[i].card = x.card ∧ interCountList lines lines[i] = val4 mb lane ∧
              Intersects lines[i] x) := by
    rw [← hcount]
    rcases hor with hgt | ⟨heq, hnohit⟩
    · constructor
      · omega
      · left
        omega
    · constructor
      · omega
      · right
        intro hex
        rcases hex with ⟨i, hti, hbase, hinter⟩
        have hittrue : hitMaxVal ics ams lane = true := by
          apply hhit.mpr
          exact ⟨i, hti, hbase, hinter⟩
        rw [hittrue] at hnohit
        contradiction
  have hm := (indexedTiedPass_iff_single_maximum lines x (val4 mb lane) hmax hexists).mpr hright
  exact hm

/-- Stronger aligned version: hit interpretation is derived from per-line argmax-plane
correctness rather than assumed as a zip-level fact. -/
theorem tiedPass_of_scanPassPlane_lane_aligned
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (amOf : List Nat → Nat) (mb : Vec4)
    (x : Finset (Fin 13))
    (hxnot : x ∉ lineVertexPlanes.map fun lv => laneLine lv lane)
    (hlen : (lineVertexPlanes.map fun lv => laneLine lv lane).length ≤ 15)
    (hmax : ∀ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card →
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) ≤ val4 mb lane)
    (hexists : ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane)
    (ham : ∀ lv ∈ lineVertexPlanes,
      (laneBit (amOf lv) lane = true) ↔
        (laneLine lv lane).card = x.card ∧
          interCountList (lineVertexPlanes.map fun lv2 => laneLine lv2 lane)
            (laneLine lv lane) = val4 mb lane)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x))
        (lineVertexPlanes.map amOf) mb) lane = true) :
    IndexedTiedPass (lineVertexPlanes.map fun lv => laneLine lv lane) x := by
  let lines : List (Finset (Fin 13)) := lineVertexPlanes.map fun lv => laneLine lv lane
  have hhit0 := hitMaxVal_aligned_iff_exists lineVertexPlanes lane x amOf
    (fun lv => (laneLine lv lane).card = x.card ∧
      interCountList lines (laneLine lv lane) = val4 mb lane) ham
  have hhit_mem :
      hitMaxVal (icPlanes' lineVertexPlanes (vertValList x))
          (lineVertexPlanes.map amOf) lane = true ↔
        ∃ lv ∈ lineVertexPlanes,
          (Intersects (laneLine lv lane) x ∧
            ((laneLine lv lane).card = x.card ∧
              interCountList lines (laneLine lv lane) = val4 mb lane)) := by
    exact hhit0
  have hhit_fin := (exists_laneLine_mem_iff_fin lineVertexPlanes lane
    (fun line => Intersects line x ∧
      (line.card = x.card ∧ interCountList lines line = val4 mb lane)))
  have hhit :
      hitMaxVal (icPlanes' lineVertexPlanes (vertValList x))
          (lineVertexPlanes.map amOf) lane = true ↔
        ∃ i : Fin lines.length,
          lines[i].card = x.card ∧ interCountList lines lines[i] = val4 mb lane ∧
            Intersects lines[i] x := by
    rw [hhit_mem]
    constructor
    · intro h
      have hf := hhit_fin.mp h
      rcases hf with ⟨i, hinter, hcard, hbase⟩
      exact ⟨i, hcard, hbase, hinter⟩
    · intro h
      rcases h with ⟨i, hcard, hbase, hinter⟩
      apply hhit_fin.mpr
      exact ⟨i, hinter, hcard, hbase⟩
  exact tiedPass_of_scanPassPlane_lane hl lineVertexPlanes
    (lineVertexPlanes.map amOf) mb x hxnot hlen hmax hexists hhit hpass

/-- Completeness direction of the same scan reflection: semantic tied-pass implies the
scan-pass bit.  This is the direction needed for no-omission of the certificate scan. -/
theorem scanPassPlane_true_of_indexedTiedPass
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (ams : List Nat) (mb : Vec4)
    (x : Finset (Fin 13))
    (hxnot : x ∉ lineVertexPlanes.map fun lv => laneLine lv lane)
    (hlen : (lineVertexPlanes.map fun lv => laneLine lv lane).length ≤ 15)
    (hmax : ∀ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card →
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) ≤ val4 mb lane)
    (hexists : ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane)
    (hhit : hitMaxVal (icPlanes' lineVertexPlanes (vertValList x)) ams lane = true ↔
      ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
        ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
          interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
            ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane ∧
          Intersects ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) x)
    (htied : IndexedTiedPass (lineVertexPlanes.map fun lv => laneLine lv lane) x) :
    laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x)) ams mb) lane = true := by
  let lines : List (Finset (Fin 13)) := lineVertexPlanes.map fun lv => laneLine lv lane
  let cand : List Nat := vertValList x
  let ics : List Nat := icPlanes' lineVertexPlanes cand
  have hcount0 : countVal ics lane = countBoolVal (icVals lineVertexPlanes cand lane) :=
    countVal_icPlanes_eq lineVertexPlanes cand lane
  have hcount1 : countBoolVal (icVals lineVertexPlanes cand lane) =
      intersectsCountList lines x :=
    countBoolVal_icVals_eq_intersectsCount lineVertexPlanes lane x
  have hcount2 : intersectsCountList lines x = interCountList lines x :=
    intersectsCount_eq_interCountList_of_notMem lines x hxnot
  have hcount : countVal ics lane = interCountList lines x := by
    rw [hcount0, hcount1, hcount2]
  have hright :=
    (indexedTiedPass_iff_single_maximum lines x (val4 mb lane) hmax hexists).mp htied
  have hor : countVal ics lane > val4 mb lane ∨
      (countVal ics lane = val4 mb lane ∧ hitMaxVal ics ams lane = false) := by
    rw [hcount]
    rcases hright with ⟨hge, horig⟩
    rcases horig with hne | hnohit
    · left
      omega
    · by_cases heq : interCountList lines x = val4 mb lane
      · right
        constructor
        · exact heq
        · cases hit : hitMaxVal ics ams lane
          · rfl
          · exfalso
            exact hnohit (hhit.mp hit)
      · left
        omega
  have hlics : ics.length ≤ 15 := by
    unfold ics icPlanes'
    simpa [lines] using hlen
  have hform := scanPassPlane_correct hl ics ams mb hlics
  rw [hform]
  simp [hor]

/-- Aligned completeness version: hit interpretation is again derived from per-line
argmax-plane correctness. -/
theorem scanPassPlane_true_of_indexedTiedPass_aligned
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (amOf : List Nat → Nat) (mb : Vec4)
    (x : Finset (Fin 13))
    (hxnot : x ∉ lineVertexPlanes.map fun lv => laneLine lv lane)
    (hlen : (lineVertexPlanes.map fun lv => laneLine lv lane).length ≤ 15)
    (hmax : ∀ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card →
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) ≤ val4 mb lane)
    (hexists : ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane)
    (ham : ∀ lv ∈ lineVertexPlanes,
      (laneBit (amOf lv) lane = true) ↔
        (laneLine lv lane).card = x.card ∧
          interCountList (lineVertexPlanes.map fun lv2 => laneLine lv2 lane)
            (laneLine lv lane) = val4 mb lane)
    (htied : IndexedTiedPass (lineVertexPlanes.map fun lv => laneLine lv lane) x) :
    laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x))
        (lineVertexPlanes.map amOf) mb) lane = true := by
  let lines : List (Finset (Fin 13)) := lineVertexPlanes.map fun lv => laneLine lv lane
  have hhit0 := hitMaxVal_aligned_iff_exists lineVertexPlanes lane x amOf
    (fun lv => (laneLine lv lane).card = x.card ∧
      interCountList lines (laneLine lv lane) = val4 mb lane) ham
  have hhit_mem :
      hitMaxVal (icPlanes' lineVertexPlanes (vertValList x))
          (lineVertexPlanes.map amOf) lane = true ↔
        ∃ lv ∈ lineVertexPlanes,
          (Intersects (laneLine lv lane) x ∧
            ((laneLine lv lane).card = x.card ∧
              interCountList lines (laneLine lv lane) = val4 mb lane)) := by
    exact hhit0
  have hhit_fin := (exists_laneLine_mem_iff_fin lineVertexPlanes lane
    (fun line => Intersects line x ∧
      (line.card = x.card ∧ interCountList lines line = val4 mb lane)))
  have hhit :
      hitMaxVal (icPlanes' lineVertexPlanes (vertValList x))
          (lineVertexPlanes.map amOf) lane = true ↔
        ∃ i : Fin lines.length,
          lines[i].card = x.card ∧ interCountList lines lines[i] = val4 mb lane ∧
            Intersects lines[i] x := by
    rw [hhit_mem]
    constructor
    · intro h
      have hf := hhit_fin.mp h
      rcases hf with ⟨i, hinter, hcard, hbase⟩
      exact ⟨i, hcard, hbase, hinter⟩
    · intro h
      rcases h with ⟨i, hcard, hbase, hinter⟩
      apply hhit_fin.mpr
      exact ⟨i, hinter, hcard, hbase⟩
  exact scanPassPlane_true_of_indexedTiedPass hl lineVertexPlanes
    (lineVertexPlanes.map amOf) mb x hxnot hlen hmax hexists hhit htied

#print axioms scanPassPlane_true_of_indexedTiedPass_aligned

#print axioms scanPassPlane_true_of_indexedTiedPass

#print axioms tiedPass_of_scanPassPlane_lane_aligned

#print axioms tiedPass_of_scanPassPlane_lane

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

theorem permFamily_insert (π : Equiv.Perm V) (F : Finset (Finset V)) (x : Finset V) :
    permFamily π (insert x F) = insert (permLine π x) (permFamily π F) := by
  simp [permFamily]

theorem permLine_inter (π : Equiv.Perm V) (a b : Finset V) :
    permLine π a ∩ permLine π b = permLine π (a ∩ b) := by
  unfold permLine
  rw [Finset.image_inter a b π.injective]

theorem intersects_permLine_iff (π : Equiv.Perm V) (a b : Finset V) :
    Intersects (permLine π a) (permLine π b) ↔ Intersects a b := by
  unfold Intersects
  rw [permLine_inter]
  constructor
  · intro h
    rcases h with ⟨y, hy⟩
    rw [permLine, Finset.mem_image] at hy
    rcases hy with ⟨x, hx, hxy⟩
    exact ⟨x, hx⟩
  · intro h
    rcases h with ⟨x, hx⟩
    exact ⟨π x, Finset.mem_image_of_mem π hx⟩

theorem interCount_permLine (π : Equiv.Perm V) (F : Finset (Finset V)) (L : Finset V) :
    interCount (permFamily π F) (permLine π L) = interCount F L := by
  unfold interCount permFamily
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro m hm
    have hinj := permLine_injective π
    by_cases hne : m = L
    · subst hne
      simp
    · have hne2 : permLine π m ≠ permLine π L := by
        intro h
        exact hne (hinj h)
      have hi := intersects_permLine_iff π m L
      by_cases hint : Intersects m L
      · have hint2 : Intersects (permLine π m) (permLine π L) := (intersects_permLine_iff π m L).mpr hint
        simp [hne, hne2, hint, hint2]
      · have hint2 : ¬ Intersects (permLine π m) (permLine π L) := by
          intro h
          exact hint ((intersects_permLine_iff π m L).mp h)
        simp [hne, hne2, hint, hint2]
  · intro x hx y hy hxy
    exact permLine_injective π hxy

theorem maximalSI_permLine (π : Equiv.Perm V) (H : Finset (Finset V)) (x : Finset V) :
    MaximalSI H x ↔ MaximalSI (permFamily π H) (permLine π x) := by
  constructor
  · intro hx
    rcases hx with ⟨hxH, hsz, hcnt⟩
    constructor
    · exact Finset.mem_image_of_mem (permLine π) hxH
    constructor
    · intro M hM
      rw [mem_permFamily] at hM
      rcases hM with ⟨m, hm, rfl⟩
      rw [permLine_card, permLine_card]
      exact hsz m hm
    · intro M hM hcard
      rw [mem_permFamily] at hM
      rcases hM with ⟨m, hm, rfl⟩
      rw [interCount_permLine, interCount_permLine]
      apply hcnt m hm
      rw [permLine_card, permLine_card] at hcard
      exact hcard
  · intro hx
    rcases hx with ⟨hxH, hsz, hcnt⟩
    rw [mem_permFamily] at hxH
    rcases hxH with ⟨x0, hx0H, hx0eq⟩
    have hx_eq : x0 = x := permLine_injective π hx0eq
    subst x0
    constructor
    · exact hx0H
    constructor
    · intro m hm
      have hpm : permLine π m ∈ permFamily π H := Finset.mem_image_of_mem (permLine π) hm
      have hz := hsz (permLine π m) hpm
      rw [permLine_card, permLine_card] at hz
      exact hz
    · intro m hm hcard
      have hpm : permLine π m ∈ permFamily π H := Finset.mem_image_of_mem (permLine π) hm
      have hcardp : (permLine π m).card = (permLine π x).card := by
        rw [permLine_card, permLine_card, hcard]
      have hz := hcnt (permLine π m) hpm hcardp
      rw [interCount_permLine, interCount_permLine] at hz
      exact hz

#print axioms interCount_permLine
#print axioms maximalSI_permLine

#print axioms intersects_permLine_iff

theorem permLine_comp (π σ : Equiv.Perm V) (L : Finset V) :
    permLine (π * σ) L = permLine π (permLine σ L) := by
  ext v
  simp [permLine]

theorem permLine_symm_left (π : Equiv.Perm V) (L : Finset V) :
    permLine π (permLine π.symm L) = L := by
  ext v
  simp [permLine]

theorem permLine_symm_right (π : Equiv.Perm V) (L : Finset V) :
    permLine π.symm (permLine π L) = L := by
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

theorem permFamily_symm_left (π : Equiv.Perm V) (F : Finset (Finset V)) :
    permFamily π (permFamily π.symm F) = F := by
  rw [← permFamily_comp]
  change permFamily (π * π⁻¹) F = F
  rw [mul_inv_cancel]
  rw [permFamily_one]

theorem permFamily_symm_right (π : Equiv.Perm V) (F : Finset (Finset V)) :
    permFamily π.symm (permFamily π F) = F := by
  rw [← permFamily_comp]
  change permFamily (π⁻¹ * π) F = F
  rw [inv_mul_cancel]
  rw [permFamily_one]

#print axioms permFamily_symm_left

end PermutationAction


namespace BiglineFamilyBasic

variable {V : Type} [DecidableEq V]
open PermutationAction

/-- Pair-completion cost of one big line: triples cost 2, quadruples 5, quintuples 9. -/
def lineCost (L : Finset V) : Nat :=
  L.card * (L.card - 1) / 2 - 1

def familyCost (F : Finset (Finset V)) : Nat :=
  F.sum lineCost

/-- The linear-space pairwise intersection condition. -/
def LinearFamily (F : Finset (Finset V)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1

/-- Big lines in the dense Erdős-19 enumeration have sizes three through five. -/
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

/-- Base validity predicate for the dense big-line enumeration: size-three-to-five lines,
pairwise intersections at most one, and total pair-completion cost within budget 23.
Support lower bounds and colorability are terminal/target properties, not hereditary scan
validity. -/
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

theorem validBigline_insert (F : Finset (Finset V)) (x : Finset V)
    (hxnot : x ∉ F)
    (hxsz : 3 ≤ x.card ∧ x.card ≤ 5)
    (hv : ValidBigline F)
    (hpair : ∀ m ∈ F, (x ∩ m).card ≤ 1)
    (hcost : lineCost x + familyCost F ≤ 23) :
    ValidBigline (insert x F) := by
  rcases hv with ⟨hsz, hlin, hfcost⟩
  constructor
  · intro L hL
    rw [Finset.mem_insert] at hL
    rcases hL with rfl | hL
    · exact hxsz
    · exact hsz L hL
  constructor
  · intro a ha b hb hne
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | haF <;> rcases hb with rfl | hbF
    · exact absurd rfl hne
    · exact hpair b hbF
    · rw [Finset.inter_comm]
      exact hpair a haF
    · exact hlin a haF b hbF hne
  · rw [familyCost_insert F x hxnot]
    exact hcost

theorem lineCost_ge_two_of_size_range (L : Finset V) (h3 : 3 ≤ L.card) (h5 : L.card ≤ 5) :
    2 ≤ lineCost L := by
  unfold lineCost
  have hsub : 2 ≤ L.card - 1 := by omega
  have hsq : 3 * 2 ≤ L.card * (L.card - 1) := by
    exact Nat.mul_le_mul h3 hsub
  have hdiv : 3 ≤ L.card * (L.card - 1) / 2 := by
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hsq
  omega

theorem two_mul_card_le_familyCost (F : Finset (Finset V)) (h : SizeRange F) :
    2 * F.card ≤ familyCost F := by
  unfold familyCost
  calc
    2 * F.card = ∑ _L ∈ F, 2 := by
      rw [Finset.sum_const]
      simp [Nat.nsmul_eq_mul]
      omega
    _ ≤ ∑ L ∈ F, lineCost L := by
      apply Finset.sum_le_sum
      intro L hL
      exact lineCost_ge_two_of_size_range L (h L hL).1 (h L hL).2

theorem card_le_eleven_of_validBigline (F : Finset (Finset V)) (h : ValidBigline F) :
    F.card ≤ 11 := by
  rcases h with ⟨hsz, _hlin, hcost⟩
  have h2 := two_mul_card_le_familyCost F hsz
  omega

#print axioms card_le_eleven_of_validBigline

#print axioms validBigline_insert

#print axioms validBigline_erase
#print axioms validBigline_permFamily_iff

#print axioms familyCost_permFamily
#print axioms linearFamily_permFamily_iff
#print axioms sizeRange_permFamily_iff

end BiglineFamilyBasic


namespace SizeInterScanSemantics

variable {V : Type} [DecidableEq V]
open BiglineFamilyBasic SizeInterMaximality

/-- Exact semantic condition evaluated by the DVFECSI01 scan for a candidate insertion:
candidate size in range, absence from the parent, pair-conflict legality, remaining cost,
and size/intersection maximality.  The concrete kernel circuit may compute these facts in
any equivalent way; this definition is the semantic contract it must reflect. -/
structure ScanInsertionOK (Fset : Finset (Finset V)) (x : Finset V) : Prop where
  notMem : x ∉ Fset
  sizeOk : 3 ≤ x.card ∧ x.card ≤ 5
  pairLegal : ∀ m ∈ Fset, (x ∩ m).card ≤ 1
  costOk : lineCost x + familyCost Fset ≤ 23
  sizeMax : SizeDominates Fset x
  tiedPass : TiedPass Fset x

/-- The scan predicate is strong enough to prove both required insertion-side facts:
the child remains a valid big-line family and the inserted line is size/intersection
maximal in that child. -/
theorem valid_and_maximal_of_scanInsertionOK
    {Fset : Finset (Finset V)} {x : Finset V}
    (hparent : ValidBigline Fset) (h : ScanInsertionOK Fset x) :
    ValidBigline (insert x Fset) ∧ MaximalSI (insert x Fset) x := by
  constructor
  · exact validBigline_insert Fset x h.notMem h.sizeOk hparent h.pairLegal h.costOk
  · exact (pass_iff_maximalSI_insert Fset x h.notMem).mp ⟨h.sizeMax, h.tiedPass⟩

/-- Conversely, every valid maximal insertion would be discovered by the scan predicate.
Thus the reflected bitplane certificate does not depend on a weaker or stronger filter. -/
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

theorem scanInsertionOK_iff_valid_and_maximal
    {Fset : Finset (Finset V)} {x : Finset V}
    (hparent : ValidBigline Fset) (hxnot : x ∉ Fset) :
    ScanInsertionOK Fset x ↔
      ValidBigline (insert x Fset) ∧ MaximalSI (insert x Fset) x := by
  constructor
  · exact valid_and_maximal_of_scanInsertionOK hparent
  · rintro ⟨hv, hm⟩
    exact scanInsertionOK_of_valid_and_maximal hparent hxnot hv hm

/-- Candidates strictly larger than every existing line have no tied-size comparisons at
all, so the arithmetic pass is vacuous once the non-arithmetic scan facts are known. -/
theorem scanInsertionOK_of_no_tied
    {Fset : Finset (Finset V)} {x : Finset V}
    (hxnot : x ∉ Fset)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost Fset ≤ 23)
    (hsizeMax : SizeDominates Fset x)
    (hnoTied : ∀ m ∈ Fset, m.card ≠ x.card) :
    ScanInsertionOK Fset x := by
  exact {
    notMem := hxnot
    sizeOk := hsizeOk
    pairLegal := hpairLegal
    costOk := hcostOk
    sizeMax := hsizeMax
    tiedPass := by
      intro m hm hcard
      exact False.elim (hnoTied m hm hcard)
  }

#print axioms scanInsertionOK_of_no_tied

theorem lineCost_ge_two_of_size_range {V : Type} [DecidableEq V] (x : Finset V)
    (h3 : 3 ≤ x.card) (h5 : x.card ≤ 5) : 2 ≤ lineCost x := by
  have hc : x.card = 3 ∨ x.card = 4 ∨ x.card = 5 := by omega
  rcases hc with h | h | h <;> simp only [lineCost] <;> rw [h] <;> omega

/-- Cost-22/23 families are terminal for the scan: every legal insertion costs at
least 2, so no semantic scan insertion can remain within the cap 23. -/
theorem not_scanInsertionOK_of_familyCost_ge22
    {V : Type} [DecidableEq V] {Fset : Finset (Finset V)} {x : Finset V}
    (hcostF : 22 ≤ familyCost Fset) :
    ¬ ScanInsertionOK Fset x := by
  intro h
  have hx := lineCost_ge_two_of_size_range x h.sizeOk.1 h.sizeOk.2
  have hle := h.costOk
  omega

#print axioms not_scanInsertionOK_of_familyCost_ge22

#print axioms scanInsertionOK_iff_valid_and_maximal

#print axioms valid_and_maximal_of_scanInsertionOK

end SizeInterScanSemantics


namespace BitplaneScanInsertionBridge

open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 BitplaneLaneGeometry BitplaneScanSemanticBridge
open SizeInterListModel SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic

/-- Finset-level consequence of one reflected scan-pass lane: the lane's bitplane
success implies the semantic tied-pass comparison for the represented family. -/
theorem tiedPass_of_scanPassPlane_lane_aligned_finset
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (amOf : List Nat → Nat) (mb : Vec4)
    (lines : List (Finset (Fin 13))) (Fset : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hlines : lines = lineVertexPlanes.map fun lv => laneLine lv lane)
    (hxnot : x ∉ lines)
    (hlen : lines.length ≤ 15)
    (hnd : lines.Nodup) (hset : lines.toFinset = Fset)
    (hmax : ∀ i : Fin lines.length,
      (lines[i]).card = x.card → interCountList lines lines[i] ≤ val4 mb lane)
    (hexists : ∃ i : Fin lines.length,
      (lines[i]).card = x.card ∧ interCountList lines lines[i] = val4 mb lane)
    (ham : ∀ lv ∈ lineVertexPlanes,
      (laneBit (amOf lv) lane = true) ↔
        (laneLine lv lane).card = x.card ∧
          interCountList lines (laneLine lv lane) = val4 mb lane)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x))
        (lineVertexPlanes.map amOf) mb) lane = true) :
    TiedPass Fset x := by
  subst lines
  have hi := tiedPass_of_scanPassPlane_lane_aligned hl lineVertexPlanes amOf mb x
    hxnot hlen hmax hexists ham hpass
  exact (indexedTiedPass_iff_tiedPass _ Fset x hnd hset).mp hi

/-- Package the reflected arithmetic comparison with the separately reflected size,
legality, cost, and size-maximality facts into the exact scan-insertion contract. -/
theorem scanInsertionOK_of_scanPassPlane_lane_aligned
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (amOf : List Nat → Nat) (mb : Vec4)
    (lines : List (Finset (Fin 13))) (Fset : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hlines : lines = lineVertexPlanes.map fun lv => laneLine lv lane)
    (hxnotFinset : x ∉ Fset)
    (hxnot : x ∉ lines)
    (hlen : lines.length ≤ 15)
    (hnd : lines.Nodup) (hset : lines.toFinset = Fset)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost Fset ≤ 23)
    (hsizeMax : SizeDominates Fset x)
    (hmax : ∀ i : Fin lines.length,
      (lines[i]).card = x.card → interCountList lines lines[i] ≤ val4 mb lane)
    (hexists : ∃ i : Fin lines.length,
      (lines[i]).card = x.card ∧ interCountList lines lines[i] = val4 mb lane)
    (ham : ∀ lv ∈ lineVertexPlanes,
      (laneBit (amOf lv) lane = true) ↔
        (laneLine lv lane).card = x.card ∧
          interCountList lines (laneLine lv lane) = val4 mb lane)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x))
        (lineVertexPlanes.map amOf) mb) lane = true) :
    ScanInsertionOK Fset x := by
  exact {
    notMem := hxnotFinset
    sizeOk := hsizeOk
    pairLegal := hpairLegal
    costOk := hcostOk
    sizeMax := hsizeMax
    tiedPass := tiedPass_of_scanPassPlane_lane_aligned_finset hl lineVertexPlanes amOf mb
      lines Fset x hlines hxnot hlen hnd hset hmax hexists ham hpass
  }

#print axioms tiedPass_of_scanPassPlane_lane_aligned_finset
#print axioms scanInsertionOK_of_scanPassPlane_lane_aligned

end BitplaneScanInsertionBridge


namespace BitplaneMaskLaneInput

open BitplaneLaneGeometry BitplaneMaskBridge BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

/-- Input-consistency bundle for one lane of generated vertex planes.  The plane rows
are aligned with concrete 13-bit masks; every vertex bit is required to agree. -/
structure LaneInput where
  lane : Nat
  lineVertexPlanes : List (List Nat)
  masks : List Nat
  maskConsistent : List.Forall₂ (fun lv mask => ∀ v : Fin 13,
    laneBit (lv.getD v.val 0) lane = mask.testBit v.val) lineVertexPlanes masks
  masksBounded : ∀ m ∈ masks, m < 8192
  masksNodup : masks.Nodup

namespace LaneInput

def lines (I : LaneInput) : List (Finset (Fin 13)) :=
  I.lineVertexPlanes.map fun lv => laneLine lv I.lane

def Fset (I : LaneInput) : Finset (Finset (Fin 13)) :=
  I.masks.toFinset.image (decode 13)

theorem lines_eq_decode_map (I : LaneInput) :
    I.lines = I.masks.map (decode 13) :=
  laneLines_eq_decode_map_of_forall₂ I.lineVertexPlanes I.masks I.lane I.maskConsistent

theorem lines_nodup (I : LaneInput) : I.lines.Nodup := by
  rw [lines_eq_decode_map]
  exact nodup_decode13_map_of_nodup I.masks I.masksNodup I.masksBounded

theorem lines_toFinset (I : LaneInput) : I.lines.toFinset = I.Fset := by
  rw [lines_eq_decode_map, toFinset_decode13_map]
  rfl

/-- Packaged scan-input bridge: once arithmetic/maximum witnesses and the separate
size/legality/cost/size-max facts are supplied, input consistency no longer appears as
an additional hypothesis. -/
theorem scanInsertionOK_of_scanPassPlane_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (mb : Vec4) (x : Finset (Fin 13))
    (hxnotFinset : x ∉ I.Fset)
    (hxnot : x ∉ I.lines)
    (hlen : I.lines.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hsizeMax : SizeDominates I.Fset x)
    (hmax : ∀ i : Fin I.lines.length,
      (I.lines[i]).card = x.card → interCountList I.lines I.lines[i] ≤ val4 mb I.lane)
    (hexists : ∃ i : Fin I.lines.length,
      (I.lines[i]).card = x.card ∧ interCountList I.lines I.lines[i] = val4 mb I.lane)
    (ham : ∀ lv ∈ I.lineVertexPlanes,
      (laneBit (amOf lv) I.lane = true) ↔
        (laneLine lv I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv I.lane) = val4 mb I.lane)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map amOf) mb) I.lane = true) :
    ScanInsertionOK I.Fset x :=
  scanInsertionOK_of_scanPassPlane_lane_aligned hl I.lineVertexPlanes amOf mb
    I.lines I.Fset x rfl hxnotFinset hxnot hlen I.lines_nodup I.lines_toFinset
    hsizeOk hpairLegal hcostOk hsizeMax hmax hexists ham hpass

#print axioms LaneInput.lines_eq_decode_map
#print axioms LaneInput.lines_nodup
#print axioms LaneInput.lines_toFinset
#print axioms LaneInput.scanInsertionOK_of_scanPassPlane_lane

end LaneInput
end BitplaneMaskLaneInput


namespace BitplaneUniformScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

/-- Uniform-size scan integration.  If every represented existing line has the same
cardinality as the candidate, once-per-batch maximum/argmax validations are enough to
derive all maximum hypotheses and the per-line hit specification.  This is exactly the
situation of the dominant pure-triple scan classes. -/
theorem LaneInput.scanInsertionOK_of_uniform_scanPassPlane_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (baseOf : List Nat → Vec4) (mb : Vec4) (x : Finset (Fin 13))
    (hxnotFinset : x ∉ I.Fset)
    (hxnot : x ∉ I.lines)
    (hlen : I.lines.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hsizeMax : SizeDominates I.Fset x)
    (huniform : ∀ lv ∈ I.lineVertexPlanes, (laneLine lv I.lane).card = x.card)
    (hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseOf lv) I.lane =
        interCountList I.lines (laneLine lv I.lane))
    (hmaxcons : ∀ lv ∈ I.lineVertexPlanes,
      maxLineConsistent (baseOf lv) mb (amOf lv) I.lane)
    (hfull : foldOr (I.lineVertexPlanes.map amOf) = fullMask width)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map amOf) mb) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hmax : ∀ i : Fin I.lines.length,
      (I.lines[i]).card = x.card → interCountList I.lines I.lines[i] ≤ val4 mb I.lane := by
    intro i _htie
    have himap : i.val < (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).length := by
      simpa [LaneInput.lines] using i.isLt
    have hm := List.getElem_map (fun lv => laneLine lv I.lane)
      (l := I.lineVertexPlanes) (i := i.val) (h := himap)
    have hi0 : i.val < I.lineVertexPlanes.length := by
      simpa using himap
    have hlv : I.lineVertexPlanes[i.val] ∈ I.lineVertexPlanes := List.getElem_mem hi0
    have hcons := hmaxcons _ hlv
    have hbase := hbasecorrect _ hlv
    change interCountList (I.lineVertexPlanes.map fun lv => laneLine lv I.lane)
        ((I.lineVertexPlanes.map fun lv => laneLine lv I.lane)[i.val]'himap) ≤ val4 mb I.lane
    rw [hm]
    change interCountList I.lines (laneLine (I.lineVertexPlanes[i.val]) I.lane) ≤ val4 mb I.lane
    rw [← hbase]
    exact hcons.1
  have hexists : ∃ i : Fin I.lines.length,
      (I.lines[i]).card = x.card ∧ interCountList I.lines I.lines[i] = val4 mb I.lane := by
    have ha := exists_laneBit_true_of_foldOr_eq_full hl (I.lineVertexPlanes.map amOf) hfull
    rcases ha with ⟨a, ha_mem, ha_bit⟩
    rw [List.mem_map] at ha_mem
    rcases ha_mem with ⟨lv, hlv, rfl⟩
    have hcons := hmaxcons lv hlv
    have hbaseeq : val4 (baseOf lv) I.lane = val4 mb I.lane := (hcons.2).mp ha_bit
    have hbasecorr := hbasecorrect lv hlv
    have hcard := huniform lv hlv
    have hmemP : ∃ lv2 ∈ I.lineVertexPlanes,
        ((laneLine lv2 I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv2 I.lane) = val4 mb I.lane) := by
      exact ⟨lv, hlv, hcard, by rw [← hbasecorr, hbaseeq]⟩
    have hf := (exists_laneLine_mem_iff_fin I.lineVertexPlanes I.lane
      (fun line => line.card = x.card ∧ interCountList I.lines line = val4 mb I.lane)).mp hmemP
    rcases hf with ⟨i, hcardi, hbasei⟩
    exact ⟨i, hcardi, hbasei⟩
  have ham : ∀ lv ∈ I.lineVertexPlanes,
      (laneBit (amOf lv) I.lane = true) ↔
        (laneLine lv I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv I.lane) = val4 mb I.lane := by
    intro lv hlv
    have hcard := huniform lv hlv
    have hcons := hmaxcons lv hlv
    have hbasecorr := hbasecorrect lv hlv
    constructor
    · intro hb
      exact ⟨hcard, by rw [← hbasecorr]; exact (hcons.2).mp hb⟩
    · intro hboth
      apply (hcons.2).mpr
      rw [hbasecorr]
      exact hboth.2
  exact LaneInput.scanInsertionOK_of_scanPassPlane_lane I hl amOf mb x
    hxnotFinset hxnot hlen hsizeOk hpairLegal hcostOk hsizeMax hmax hexists ham hpass

#print axioms LaneInput.scanInsertionOK_of_uniform_scanPassPlane_lane

end BitplaneUniformScanBridge


namespace BitplaneEraseIdxBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 SizeInterListModel SizeInterMaximality

/-- Index-excluding pairwise intersection planes reflect exactly the semantic
`interCountList` of the selected line.  This is the kernel-friendly form: no lane-wise
subtraction or borrow chain is needed. -/
theorem countVal_interPlanesExcludingIdx_eq_interCountList
    (lineVertexPlanes : List (List Nat)) (i : Fin lineVertexPlanes.length) (lane : Nat)
    (hnd : (lineVertexPlanes.map fun lv => laneLine lv lane).Nodup) :
    countVal (interPlanesExcludingIdx lineVertexPlanes i) lane =
      interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
        ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) := by
  let lines := lineVertexPlanes.map fun lv => laneLine lv lane
  have hi : i.val < lines.length := by
    simpa [lines] using i.isLt
  have hcount := countVal_interPlanesFor_eq_intersectsCount
    (lineVertexPlanes.eraseIdx i.val) (lineVertexPlanes[i]) lane
  have hmaperase : (lines.eraseIdx i.val) = (lineVertexPlanes.eraseIdx i.val).map (fun lv => laneLine lv lane) := by
    rw [List.eraseIdx_map]
  have hmem : lines[i] ∈ lines := by
    exact List.getElem_mem hi
  have herasecnt := intersectsCount_erase_eq_interCountList lines lines[i] hmem hnd
  have heraseidx : lines.erase lines[i] = lines.eraseIdx i.val :=
    List.Nodup.erase_getElem hnd i.val hi
  have hselected : lines[i] = laneLine (lineVertexPlanes[i]) lane := by
    exact List.getElem_map _
  change countVal (interPlanesExcludingIdx lineVertexPlanes i) lane =
    interCountList lines lines[i]
  rw [← herasecnt]
  rw [heraseidx, hmaperase]
  rw [hselected]
  exact hcount

/-- 4-bit packed base vector for index-excluding intersection planes is exactly the
semantic line intersection count at each lane. -/
theorem baseVec_interPlanesExcludingIdx_eq_interCountList
    (lineVertexPlanes : List (List Nat)) (i : Fin lineVertexPlanes.length) (lane : Nat)
    (hlen : lineVertexPlanes.length ≤ 15)
    (hnd : (lineVertexPlanes.map fun lv => laneLine lv lane).Nodup) :
    val4 (baseVecOfInters (interPlanesExcludingIdx lineVertexPlanes i)) lane =
      interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
        ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) := by
  have hlenp : (interPlanesExcludingIdx lineVertexPlanes i).length ≤ 15 := by
    unfold interPlanesExcludingIdx
    rw [List.length_map, List.length_eraseIdx]
    have hi := i.isLt
    simp [hi]
    omega
  rw [baseVecOfInters_correct _ lane hlenp]
  exact countVal_interPlanesExcludingIdx_eq_interCountList lineVertexPlanes i lane hnd

#print axioms baseVec_interPlanesExcludingIdx_eq_interCountList

#print axioms countVal_interPlanesExcludingIdx_eq_interCountList

end BitplaneEraseIdxBridge


namespace BitplaneDerivedMax

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic

/-- Lane-wise mux on 4-bit vectors: lanes with `sel` one choose `a`, lanes with zero choose `b`. -/
def select4 (full sel : Nat) (a b : Vec4) : Vec4 :=
  let n := bn full sel
  ⟨(sel &&& a.b0) ||| (n &&& b.b0),
   (sel &&& a.b1) ||| (n &&& b.b1),
   (sel &&& a.b2) ||| (n &&& b.b2),
   (sel &&& a.b3) ||| (n &&& b.b3)⟩

theorem val4_select4 {full sel lane : Nat} (a b : Vec4)
    (hf : laneBit full lane = true) :
    val4 (select4 full sel a b) lane =
      (if laneBit sel lane then val4 a lane else val4 b lane) := by
  simp [select4, val4, laneBit_land, laneBit_lor, laneBit_bn hf]
  cases hs : laneBit sel lane <;>
  cases a0 : laneBit a.b0 lane <;>
  cases a1 : laneBit a.b1 lane <;>
  cases a2 : laneBit a.b2 lane <;>
  cases a3 : laneBit a.b3 lane <;>
  cases b0 : laneBit b.b0 lane <;>
  cases b1 : laneBit b.b1 lane <;>
  cases b2 : laneBit b.b2 lane <;>
  cases b3 : laneBit b.b3 lane <;> simp [bval]

/-- Lane-wise maximum of two packed 4-bit vectors. -/
def max4 (full : Nat) (a b : Vec4) : Vec4 :=
  select4 full (gt4 full a b) a b

theorem val4_max4 {width lane : Nat} (hl : lane < width) (a b : Vec4) :
    val4 (max4 (fullMask width) a b) lane =
      max (val4 a lane) (val4 b lane) := by
  unfold max4
  rw [val4_select4 _ _ (laneBit_fullMask hl), gt4_correct hl]
  by_cases h : val4 a lane > val4 b lane
  · simp [h, max_eq_left (Nat.le_of_lt h)]
  · have hb : val4 b lane ≥ val4 a lane := by omega
    simp [h, max_eq_right hb]

/-- Folded lane-wise maximum of a list of packed 4-bit vectors. -/
def max4List (full : Nat) : List Vec4 → Vec4
  | [] => zero4
  | x :: xs => max4 full x (max4List full xs)

/-- Semantic lane-wise maximum of a list of packed vectors. -/
def maxValList : List Vec4 → Nat → Nat
  | [], _ => 0
  | x :: xs, lane => max (val4 x lane) (maxValList xs lane)

theorem val4_max4List {width lane : Nat} (hl : lane < width) : ∀ xs : List Vec4,
    val4 (max4List (fullMask width) xs) lane = maxValList xs lane
  | [] => by
      simp [max4List, maxValList, val4_zero4]
  | x :: xs => by
      simp [max4List, maxValList, val4_max4 hl, val4_max4List hl xs]

theorem le_maxValList_of_mem (xs : List Vec4) (x : Vec4) (lane : Nat)
    (h : x ∈ xs) : val4 x lane ≤ maxValList xs lane := by
  induction xs generalizing x with
  | nil => cases h
  | cons z zs ih =>
      rcases List.mem_cons.mp h with rfl | htail
      · change val4 x lane ≤ max (val4 x lane) (maxValList zs lane)
        exact Nat.le_max_left _ _
      · have hz := ih x htail
        change val4 x lane ≤ max (val4 z lane) (maxValList zs lane)
        exact le_trans hz (Nat.le_max_right _ _)

theorem exists_eq_maxValList_of_mem (xs : List Vec4) (lane : Nat)
    (hne : xs ≠ []) : ∃ x ∈ xs, val4 x lane = maxValList xs lane := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
      by_cases hzs : zs = []
      · subst hzs
        exact ⟨z, by simp, by simp [maxValList]⟩
      · rcases ih hzs with ⟨y, hy, hym⟩
        by_cases hxy : val4 z lane ≥ maxValList zs lane
        · refine ⟨z, by simp, ?_⟩
          change val4 z lane = max (val4 z lane) (maxValList zs lane)
          exact (max_eq_left hxy).symm
        · have hyx : maxValList zs lane > val4 z lane := by omega
          refine ⟨y, by simp [hy], ?_⟩
          change val4 y lane = max (val4 z lane) (maxValList zs lane)
          exact hym.trans (max_eq_right (Nat.le_of_lt hyx)).symm

/-- The derived bitwise maximum is a valid per-line maximum witness for every member vector. -/
theorem maxLineConsistent_derived {width lane : Nat} (hl : lane < width)
    (bcs : List Vec4) {bc : Vec4} (hbc : bc ∈ bcs) :
    maxLineConsistent bc (max4List (fullMask width) bcs)
      (eq4 (fullMask width) bc (max4List (fullMask width) bcs)) lane := by
  constructor
  · rw [val4_max4List hl]
    exact le_maxValList_of_mem bcs bc lane hbc
  · rw [eq4_correct hl]
    constructor
    · intro hbit
      exact of_decide_eq_true hbit
    · intro heq
      simp [heq]

#print axioms val4_select4
#print axioms val4_max4
#print axioms val4_max4List
#print axioms maxLineConsistent_derived

end BitplaneDerivedMax


namespace BitplaneDerivedBase

open BitplaneCount4 BitplaneScanLogic BitplaneLaneGeometry SizeInterListModel

/-- Kernel-computable per-row intersection planes in the exact order used by the
semantic `interPlanesExcludingIdx` bridge. -/
def rowInterPlanes (rows : List (List Nat)) (i : Nat) : List Nat :=
  (rows.eraseIdx i).map fun lv2 =>
    lineInterPlane (rows.getD i []) lv2 (List.range 13)

def rowBaseVec (rows : List (List Nat)) (i : Nat) : Vec4 :=
  count4 (rowInterPlanes rows i)

def baseVecs (rows : List (List Nat)) : List Vec4 :=
  (List.range rows.length).map fun i => rowBaseVec rows i

def baseVecOfRow (rows : List (List Nat)) (lv : List Nat) : Vec4 :=
  (baseVecs rows).getD (rows.idxOf lv) zero4

theorem rowInterPlanes_eq_interPlanesExcludingIdx
    (rows : List (List Nat)) (i : Fin rows.length) :
    rowInterPlanes rows i.val = interPlanesExcludingIdx rows i := by
  unfold rowInterPlanes interPlanesExcludingIdx
  rw [List.getD_eq_getElem rows [] i.isLt]
  rfl

/-- The internally derived base-count function has exactly the semantic line
intersection count required by the uniform scan bridge. -/
theorem basecorrect_derived (rows : List (List Nat)) (lane : Nat)
    (hlen : rows.length ≤ 15)
    (hnd : (rows.map fun lv => laneLine lv lane).Nodup) :
    ∀ lv ∈ rows,
      val4 (baseVecOfRow rows lv) lane =
        interCountList (rows.map fun lv2 => laneLine lv2 lane) (laneLine lv lane) := by
  intro lv hlv
  let i := rows.idxOf lv
  have hi : i < rows.length := (List.idxOf_lt_length_iff).mpr hlv
  have hgetrow : rows[i] = lv := List.getElem_idxOf hi
  have hlenbs : i < (baseVecs rows).length := by
    simp [baseVecs, i, hi]
  have hgetbase : (baseVecs rows).getD i zero4 = rowBaseVec rows i := by
    rw [List.getD_eq_getElem _ _ hlenbs]
    simp [baseVecs, i, hi]
  change val4 ((baseVecs rows).getD i zero4) lane = _
  rw [hgetbase]
  rw [rowBaseVec, rowInterPlanes_eq_interPlanesExcludingIdx rows ⟨i, hi⟩]
  let fi : Fin rows.length := ⟨i, hi⟩
  let lines := rows.map fun lv2 => laneLine lv2 lane
  have hgetrowfin : rows[fi] = lv := hgetrow
  have hfiLines : fi.val < lines.length := by
    simpa [lines, fi] using hi
  have hselected : (lines[fi]'hfiLines) = laneLine (rows[fi]) lane := List.getElem_map _
  rw [hgetrowfin] at hselected
  have hmain := BitplaneEraseIdxBridge.baseVec_interPlanesExcludingIdx_eq_interCountList
    rows fi lane hlen hnd
  change val4 (baseVecOfInters (interPlanesExcludingIdx rows fi)) lane =
    interCountList lines (lines[fi]'hfiLines) at hmain
  rw [hselected] at hmain
  exact hmain

#print axioms rowInterPlanes_eq_interPlanesExcludingIdx
#print axioms basecorrect_derived

end BitplaneDerivedBase


namespace BitplaneDerivedUniformScan

open BitplaneDerivedBase BitplaneDerivedMax BitplaneCount4 BitplaneCompare4
open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanLogic SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

/-- Derived maximum vector for one batch of plane rows. -/
def mbDerived (full : Nat) (rows : List (List Nat)) : Vec4 :=
  max4List full (baseVecs rows)

/-- Derived argmax plane for one row of the batch. -/
def amDerived (full : Nat) (rows : List (List Nat)) (lv : List Nat) : Nat :=
  eq4 full (baseVecOfRow rows lv) (mbDerived full rows)

theorem baseVecOfRow_mem_baseVecs (rows : List (List Nat)) {lv : List Nat}
    (hlv : lv ∈ rows) : baseVecOfRow rows lv ∈ baseVecs rows := by
  let i := rows.idxOf lv
  have hi : i < rows.length := (List.idxOf_lt_length_iff).mpr hlv
  have hlenbs : i < (baseVecs rows).length := by
    simp [baseVecs, i, hi]
  have hgetbase : baseVecOfRow rows lv = (baseVecs rows)[i]'hlenbs := by
    unfold baseVecOfRow
    rw [List.getD_eq_getElem _ _ hlenbs]
  rw [hgetbase]
  exact List.getElem_mem hlenbs

/-- Maximum consistency is completely derived from the batch rows; it is not a
trusted input witness. -/
theorem maxLineConsistent_amDerived {width lane : Nat} (hl : lane < width)
    (rows : List (List Nat)) {lv : List Nat} (hlv : lv ∈ rows) :
    maxLineConsistent (baseVecOfRow rows lv)
      (mbDerived (fullMask width) rows)
      (amDerived (fullMask width) rows lv) lane := by
  unfold mbDerived amDerived
  exact maxLineConsistent_derived hl (baseVecs rows)
    (baseVecOfRow_mem_baseVecs rows hlv)

/-- Uniform-size scan integration with internally derived base counts, maximum,
and argmax planes.  The only remaining batch-level validation inputs are the
full-coverage equality and the actual scan-pass bit. -/
theorem LaneInput.scanInsertionOK_of_derivedUniformScan_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13))
    (hxnotFinset : x ∉ I.Fset)
    (hxnot : x ∉ I.lines)
    (hlen : I.lineVertexPlanes.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hsizeMax : SizeDominates I.Fset x)
    (huniform : ∀ lv ∈ I.lineVertexPlanes, (laneLine lv I.lane).card = x.card)
    (hfull : foldOr (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes)) =
      fullMask width)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes))
        (mbDerived (fullMask width) I.lineVertexPlanes)) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlen
  have hndrows : (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).Nodup := by
    change I.lines.Nodup
    exact I.lines_nodup
  exact BitplaneUniformScanBridge.LaneInput.scanInsertionOK_of_uniform_scanPassPlane_lane I hl
    (amDerived (fullMask width) I.lineVertexPlanes)
    (baseVecOfRow I.lineVertexPlanes)
    (mbDerived (fullMask width) I.lineVertexPlanes)
    x hxnotFinset hxnot hlenlines hsizeOk hpairLegal hcostOk hsizeMax huniform
    (basecorrect_derived I.lineVertexPlanes I.lane hlen hndrows)
    (fun lv hlv => maxLineConsistent_amDerived hl I.lineVertexPlanes hlv)
    hfull hpass

#print axioms baseVecOfRow_mem_baseVecs
#print axioms maxLineConsistent_amDerived
#print axioms LaneInput.scanInsertionOK_of_derivedUniformScan_lane

end BitplaneDerivedUniformScan


namespace BitplaneCardinality

open BitplaneCount4 BitplaneCompare4 BitplaneLaneGeometry


theorem countP_eq_sum_bval {α} (p : α → Bool) : ∀ xs : List α,
    List.countP p xs = (xs.map fun x => bval (p x)).sum
  | [] => rfl
  | x :: xs => by
      simp [List.countP_cons, countP_eq_sum_bval p xs]
      cases p x <;> simp [bval]
      omega

/-- Canonical 13 vertex planes for one row, ordered as `Fin 13`. -/
def vertexPlanesFin (lv : List Nat) : List Nat :=
  (List.finRange 13).map fun v => lv.getD v.val 0

theorem countVal_vertexPlanesFin_eq_countP (lv : List Nat) (lane : Nat) :
    countVal (vertexPlanesFin lv) lane =
      List.countP (fun v => laneBit (lv.getD v.val 0) lane) (List.finRange 13) := by
  rw [countP_eq_sum_bval]
  rfl


/-- The number of one-bits in the 13 vertex planes is exactly the cardinality of the
lane line. -/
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

/-- Packed lane-wise cardinality vector of one row. -/
def cardVecOfPlanes (lv : List Nat) : Vec4 := count4 (vertexPlanesFin lv)

theorem cardVecOfPlanes_correct (lv : List Nat) (lane : Nat) :
    val4 (cardVecOfPlanes lv) lane = (laneLine lv lane).card := by
  unfold cardVecOfPlanes
  have hlen : (vertexPlanesFin lv).length ≤ 15 := by simp [vertexPlanesFin]
  rw [count4_correct_of_length_le_15 _ lane hlen]
  exact countVal_vertexPlanesFin_eq_card_laneLine lv lane

/-- Constant 4-bit vector equal to `n` on all lanes below `width`. -/
def constVec4 (width n : Nat) : Vec4 :=
  ⟨if n % 2 = 1 then fullMask width else 0,
   if (n / 2) % 2 = 1 then fullMask width else 0,
   if (n / 4) % 2 = 1 then fullMask width else 0,
   if (n / 8) % 2 = 1 then fullMask width else 0⟩

theorem val4_constVec4 {width lane n : Nat} (hl : lane < width) (hn : n < 16) :
    val4 (constVec4 width n) lane = n := by
  have hf : (fullMask width).testBit lane = true := laneBit_fullMask hl
  interval_cases n <;> norm_num [constVec4, val4, hf, laneBit, bval]

/-- Lane-wise size-tie plane between a row and a constant candidate size. -/
def sizeTiePlane (width : Nat) (lv : List Nat) (size : Nat) : Nat :=
  eq4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size)

theorem sizeTiePlane_correct {width lane size : Nat} (hl : lane < width)
    (hs : size < 16) (lv : List Nat) :
    laneBit (sizeTiePlane width lv size) lane =
      decide ((laneLine lv lane).card = size) := by
  unfold sizeTiePlane
  rw [eq4_correct hl, cardVecOfPlanes_correct, val4_constVec4 hl hs]

#print axioms countVal_vertexPlanesFin_eq_card_laneLine
#print axioms cardVecOfPlanes_correct
#print axioms val4_constVec4
#print axioms sizeTiePlane_correct

end BitplaneCardinality


namespace BitplaneTiedScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic BitplaneCardinality
open E19Atomic E19AtomicMask E19Sat

/-- Combined lane-wise argmax plane for mixed sizes: the line must both have candidate
size and attain the maximum base count among tied lines. -/
def tiedArgmaxPlane (width : Nat) (lv : List Nat) (size : Nat) (base mb : Vec4) : Nat :=
  (eq4 (fullMask width) base mb) &&& sizeTiePlane width lv size

theorem laneBit_tiedArgmaxPlane_correct {width lane size : Nat} (hl : lane < width)
    (hs : size < 16) (lv : List Nat) (base mb : Vec4) :
    laneBit (tiedArgmaxPlane width lv size base mb) lane = true ↔
      (val4 base lane = val4 mb lane ∧ (laneLine lv lane).card = size) := by
  unfold tiedArgmaxPlane
  rw [laneBit_land, Bool.and_eq_true]
  constructor
  · intro h
    rcases h with ⟨heq, htie⟩
    rw [eq4_correct hl] at heq
    rw [sizeTiePlane_correct hl hs] at htie
    exact ⟨of_decide_eq_true heq, of_decide_eq_true htie⟩
  · intro h
    constructor
    · rw [eq4_correct hl]
      simp [h.1]
    · rw [sizeTiePlane_correct hl hs]
      simp [h.2]

/-- Per-line consistency requirement for mixed-size argmax planes. -/
def tiedMaxLineConsistent (base mb : Vec4) (am lane : Nat) (line : Finset (Fin 13))
    (size : Nat) : Prop :=
  (line.card = size → val4 base lane ≤ val4 mb lane) ∧
    (laneBit am lane = true ↔ val4 base lane = val4 mb lane ∧ line.card = size)

/-- Kernel-checkable validation of a mixed-size argmax plane: base never exceeds the
proposed maximum, and the supplied argmax plane is bitwise identical to the combined
base-equality/size-tie circuit. -/
theorem tiedMaxLineConsistent_of_validation {width lane size : Nat} (hl : lane < width)
    (hs : size < 16) (lv : List Nat) (base mb : Vec4) (am : Nat)
    (hgt : gt4 (fullMask width) base mb = 0)
    (hxor : (am ^^^ tiedArgmaxPlane width lv size base mb) = 0) :
    tiedMaxLineConsistent base mb am lane (laneLine lv lane) size := by
  have hgtlane := laneBit_false_of_eq_zero _ lane hgt
  rw [gt4_correct hl base mb] at hgtlane
  have hle : val4 base lane ≤ val4 mb lane := by
    by_contra hn
    have hg : val4 base lane > val4 mb lane := by omega
    simp [hg] at hgtlane
  have hbits := laneBit_eq_of_xor_eq_zero am (tiedArgmaxPlane width lv size base mb) lane hxor
  have hcorrect := laneBit_tiedArgmaxPlane_correct hl hs lv base mb
  constructor
  · intro _
    exact hle
  · constructor
    · intro ham
      have hb : laneBit (tiedArgmaxPlane width lv size base mb) lane = true := by
        rw [← hbits, ham]
      exact hcorrect.mp hb
    · intro hsem
      have hb : laneBit (tiedArgmaxPlane width lv size base mb) lane = true :=
        hcorrect.mpr hsem
      rw [hbits]
      exact hb

/-- Mixed-size scan integration.  Unlike the uniform pure-triple version, no cardinality
homogeneity is assumed: size-tie information is carried by the argmax planes. -/
theorem LaneInput.scanInsertionOK_of_tied_scanPassPlane_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (baseOf : List Nat → Vec4) (mb : Vec4) (x : Finset (Fin 13))
    (hxnotFinset : x ∉ I.Fset)
    (hxnot : x ∉ I.lines)
    (hlen : I.lines.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hsizeMax : SizeDominates I.Fset x)
    (hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseOf lv) I.lane =
        interCountList I.lines (laneLine lv I.lane))
    (htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseOf lv) mb (amOf lv) I.lane (laneLine lv I.lane) x.card)
    (hfull : foldOr (I.lineVertexPlanes.map amOf) = fullMask width)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map amOf) mb) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hmax : ∀ i : Fin I.lines.length,
      (I.lines[i]).card = x.card → interCountList I.lines I.lines[i] ≤ val4 mb I.lane := by
    intro i _htie
    have himap : i.val < (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).length := by
      simpa [LaneInput.lines] using i.isLt
    have hm := List.getElem_map (fun lv => laneLine lv I.lane)
      (l := I.lineVertexPlanes) (i := i.val) (h := himap)
    have hi0 : i.val < I.lineVertexPlanes.length := by
      simpa using himap
    have hlv : I.lineVertexPlanes[i.val] ∈ I.lineVertexPlanes := List.getElem_mem hi0
    have hcons := htiedcons _ hlv
    have hbase := hbasecorrect _ hlv
    change interCountList (I.lineVertexPlanes.map fun lv => laneLine lv I.lane)
        ((I.lineVertexPlanes.map fun lv => laneLine lv I.lane)[i.val]'himap) ≤ val4 mb I.lane
    rw [hm]
    change interCountList I.lines (laneLine (I.lineVertexPlanes[i.val]) I.lane) ≤ val4 mb I.lane
    rw [← hbase]
    exact hcons.1 (by
      have hmtie : (laneLine (I.lineVertexPlanes[i.val]) I.lane).card = x.card := by
        rw [← hm]
        exact _htie
      exact hmtie)
  have hexists : ∃ i : Fin I.lines.length,
      (I.lines[i]).card = x.card ∧ interCountList I.lines I.lines[i] = val4 mb I.lane := by
    have ha := exists_laneBit_true_of_foldOr_eq_full hl (I.lineVertexPlanes.map amOf) hfull
    rcases ha with ⟨a, ha_mem, ha_bit⟩
    rw [List.mem_map] at ha_mem
    rcases ha_mem with ⟨lv, hlv, rfl⟩
    have hcons := htiedcons lv hlv
    have hbaseeq : val4 (baseOf lv) I.lane = val4 mb I.lane ∧ (laneLine lv I.lane).card = x.card :=
      (hcons.2).mp ha_bit
    have hbasecorr := hbasecorrect lv hlv
    have hmemP : ∃ lv2 ∈ I.lineVertexPlanes,
        ((laneLine lv2 I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv2 I.lane) = val4 mb I.lane) := by
      exact ⟨lv, hlv, hbaseeq.2, by rw [← hbasecorr, hbaseeq.1]⟩
    exact (exists_laneLine_mem_iff_fin I.lineVertexPlanes I.lane
      (fun line => line.card = x.card ∧ interCountList I.lines line = val4 mb I.lane)).mp hmemP
  have ham : ∀ lv ∈ I.lineVertexPlanes,
      (laneBit (amOf lv) I.lane = true) ↔
        (laneLine lv I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv I.lane) = val4 mb I.lane := by
    intro lv hlv
    have hcons := htiedcons lv hlv
    have hbasecorr := hbasecorrect lv hlv
    constructor
    · intro hb
      have hboth := (hcons.2).mp hb
      exact ⟨hboth.2, by rw [← hbasecorr]; exact hboth.1⟩
    · intro hboth
      apply (hcons.2).mpr
      constructor
      · rw [hbasecorr]
        exact hboth.2
      · exact hboth.1
  exact LaneInput.scanInsertionOK_of_scanPassPlane_lane I hl amOf mb x
    hxnotFinset hxnot hlen hsizeOk hpairLegal hcostOk hsizeMax hmax hexists ham hpass

#print axioms laneBit_tiedArgmaxPlane_correct
#print axioms tiedMaxLineConsistent_of_validation
#print axioms LaneInput.scanInsertionOK_of_tied_scanPassPlane_lane

end BitplaneTiedScanBridge


namespace BitplaneLegalityBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 SizeInterMaximality

/-- Conflict planes reflect exactly the existence of a represented lane line containing
both vertices. -/
theorem conflictVal_iff_exists_laneLine
    (lineVertexPlanes : List (List Nat)) (u v : Fin 13) (lane : Nat) :
    conflictVal lineVertexPlanes u.val v.val lane = true ↔
      ∃ lv ∈ lineVertexPlanes, u ∈ laneLine lv lane ∧ v ∈ laneLine lv lane := by
  unfold conflictVal
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨lv, hlv, hboth⟩
    rw [Bool.and_eq_true] at hboth
    exact ⟨lv, hlv, (mem_laneLine lv lane u).mpr hboth.1, (mem_laneLine lv lane v).mpr hboth.2⟩
  · intro h
    rcases h with ⟨lv, hlv, hu, hv⟩
    apply List.any_eq_true.mpr
    refine ⟨lv, hlv, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(mem_laneLine lv lane u).mp hu, (mem_laneLine lv lane v).mp hv⟩

/-- Specification of the unordered candidate-pair list used by the generated scan. -/
def PairListComplete (pairs : List (Nat × Nat)) (x : Finset (Fin 13)) : Prop :=
  ∀ u v : Fin 13, u ∈ x → v ∈ x → u ≠ v →
    (u.val, v.val) ∈ pairs ∨ (v.val, u.val) ∈ pairs

/-- If every candidate pair is represented and the illegality OR is false, no existing
line can share two vertices with the candidate.  This is exactly pair legality. -/
theorem pairLegal_of_illegalVal_false
    (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat)) (lane : Nat)
    (lines : List (Finset (Fin 13))) (Fset : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hlines : lines = lineVertexPlanes.map fun lv => laneLine lv lane)
    (hset : lines.toFinset = Fset)
    (hpairs : PairListComplete pairs x)
    (hillegal : illegalVal lineVertexPlanes pairs lane = false) :
    ∀ m ∈ Fset, (x ∩ m).card ≤ 1 := by
  intro m hm
  apply Finset.card_le_one.mpr
  intro a ha b hb
  rw [Finset.mem_inter] at ha hb
  by_contra hne
  have hmLines : m ∈ lines := by
    rw [← List.mem_toFinset, hset]
    exact hm
  subst lines
  rw [List.mem_map] at hmLines
  rcases hmLines with ⟨lv, hlv, hmline⟩
  have huX : a ∈ x := ha.1
  have hvX : b ∈ x := hb.1
  have huM : a ∈ laneLine lv lane := by
    rw [hmline]
    exact ha.2
  have hvM : b ∈ laneLine lv lane := by
    rw [hmline]
    exact hb.2
  have hp := hpairs a b huX hvX hne
  rcases hp with hpab | hpba
  · have hconf : conflictVal lineVertexPlanes a.val b.val lane = true :=
      (conflictVal_iff_exists_laneLine lineVertexPlanes a b lane).mpr ⟨lv, hlv, huM, hvM⟩
    have hil : illegalVal lineVertexPlanes pairs lane = true := by
      unfold illegalVal
      exact List.any_eq_true.mpr ⟨(a.val, b.val), hpab, hconf⟩
    rw [hillegal] at hil
    cases hil
  · have hconf : conflictVal lineVertexPlanes b.val a.val lane = true :=
      (conflictVal_iff_exists_laneLine lineVertexPlanes b a lane).mpr ⟨lv, hlv, hvM, huM⟩
    have hil : illegalVal lineVertexPlanes pairs lane = true := by
      unfold illegalVal
      exact List.any_eq_true.mpr ⟨(b.val, a.val), hpba, hconf⟩
    rw [hillegal] at hil
    cases hil

/-- Soundness of the generated candidate-pair list: every listed pair really consists
of two distinct candidate vertices.  This is the direction needed for scan completeness. -/
def PairListSound (pairs : List (Nat × Nat)) (x : Finset (Fin 13)) : Prop :=
  ∀ u v : Nat, (u, v) ∈ pairs →
    ∃ hu : u < 13, ∃ hv : v < 13,
      (⟨u, hu⟩ : Fin 13) ∈ x ∧ (⟨v, hv⟩ : Fin 13) ∈ x ∧ u ≠ v

/-- Completeness direction for legality: if every existing line is pair-disjoint from
the candidate, the illegality OR must be false. -/
theorem illegalVal_false_of_pairLegal
    (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat)) (lane : Nat)
    (lines : List (Finset (Fin 13))) (Fset : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hlines : lines = lineVertexPlanes.map fun lv => laneLine lv lane)
    (hset : lines.toFinset = Fset)
    (hpairs : PairListSound pairs x)
    (hpairLegal : ∀ m ∈ Fset, (x ∩ m).card ≤ 1) :
    illegalVal lineVertexPlanes pairs lane = false := by
  cases hil : illegalVal lineVertexPlanes pairs lane
  · rfl
  · exfalso
    unfold illegalVal at hil
    rcases List.any_eq_true.mp hil with ⟨p, hp, hconf⟩
    rcases p with ⟨u, v⟩
    rcases hpairs u v hp with ⟨hu, hv, huX, hvX, huv⟩
    let uu : Fin 13 := ⟨u, hu⟩
    let vv : Fin 13 := ⟨v, hv⟩
    have hconf' : conflictVal lineVertexPlanes u v lane = true := hconf
    have huvv : uu ≠ vv := by
      intro h
      exact huv (Fin.ext_iff.mp h)
    have hex := (conflictVal_iff_exists_laneLine lineVertexPlanes uu vv lane).mp hconf'
    rcases hex with ⟨lv, hlv, huM, hvM⟩
    subst lines
    let m := laneLine lv lane
    have hmLines : m ∈ (lineVertexPlanes.map fun lv2 => laneLine lv2 lane) := by
      exact List.mem_map.mpr ⟨lv, hlv, rfl⟩
    have hmF : m ∈ Fset := by
      rw [← hset]
      exact List.mem_toFinset.mpr hmLines
    have hcard := hpairLegal m hmF
    have huI : uu ∈ x ∩ m := Finset.mem_inter.mpr ⟨huX, huM⟩
    have hvI : vv ∈ x ∩ m := Finset.mem_inter.mpr ⟨hvX, hvM⟩
    have heq := (Finset.card_le_one.mp hcard) uu huI vv hvI
    exact huvv heq

#print axioms illegalVal_false_of_pairLegal

#print axioms conflictVal_iff_exists_laneLine
#print axioms pairLegal_of_illegalVal_false

end BitplaneLegalityBridge


namespace BitplaneTakeScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open BitplaneTiedScanBridge BitplaneLegalityBridge BitplaneScanSemanticBridge
open E19Atomic E19AtomicMask E19Sat

theorem scanPass_of_takePlane_true {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat))
    (ics ams : List Nat) (mb : Vec4) (hlen : ics.length ≤ 15)
    (htake : laneBit (takePlane (fullMask width) lineVertexPlanes pairs ics ams mb) lane = true) :
    laneBit (scanPassPlane (fullMask width) ics ams mb) lane = true := by
  have ht := takePlane_correct hl lineVertexPlanes pairs ics ams mb hlen
  rw [htake] at ht
  have hs := scanPassPlane_correct hl ics ams mb hlen
  have ht' := ht.symm
  rw [Bool.and_eq_true] at ht'
  rw [hs]
  exact ht'.2

theorem illegalVal_false_of_takePlane_true {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat))
    (ics ams : List Nat) (mb : Vec4) (hlen : ics.length ≤ 15)
    (htake : laneBit (takePlane (fullMask width) lineVertexPlanes pairs ics ams mb) lane = true) :
    illegalVal lineVertexPlanes pairs lane = false := by
  have ht := takePlane_correct hl lineVertexPlanes pairs ics ams mb hlen
  rw [htake] at ht
  have ht' := ht.symm
  rw [Bool.and_eq_true] at ht'
  cases hv : illegalVal lineVertexPlanes pairs lane
  · rfl
  · simp [hv] at ht'

/-- Full mixed-size scan integration using the combined take plane.  Pair legality is
not assumed: it is derived from the illegality half of the take plane and completeness
of the candidate-pair list. -/
theorem LaneInput.scanInsertionOK_of_tiedTakePlane_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (baseOf : List Nat → Vec4) (mb : Vec4) (x : Finset (Fin 13))
    (pairs : List (Nat × Nat))
    (hxnotFinset : x ∉ I.Fset)
    (hxnot : x ∉ I.lines)
    (hlen : I.lines.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hsizeMax : SizeDominates I.Fset x)
    (hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseOf lv) I.lane =
        interCountList I.lines (laneLine lv I.lane))
    (htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseOf lv) mb (amOf lv) I.lane (laneLine lv I.lane) x.card)
    (hfull : foldOr (I.lineVertexPlanes.map amOf) = fullMask width)
    (hpairs : PairListComplete pairs x)
    (htake : laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map amOf) mb) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hpass := scanPass_of_takePlane_true hl I.lineVertexPlanes pairs
    (icPlanes' I.lineVertexPlanes (vertValList x)) (I.lineVertexPlanes.map amOf) mb
    (by simpa [LaneInput.lines, icPlanes'] using hlen) htake
  have hillegal := illegalVal_false_of_takePlane_true hl I.lineVertexPlanes pairs
    (icPlanes' I.lineVertexPlanes (vertValList x)) (I.lineVertexPlanes.map amOf) mb
    (by simpa [LaneInput.lines, icPlanes'] using hlen) htake
  have hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1 :=
    pairLegal_of_illegalVal_false I.lineVertexPlanes pairs I.lane I.lines I.Fset x
      rfl I.lines_toFinset hpairs hillegal
  exact LaneInput.scanInsertionOK_of_tied_scanPassPlane_lane I hl amOf baseOf mb x
    hxnotFinset hxnot hlen hsizeOk hpairLegal hcostOk hsizeMax
    hbasecorrect htiedcons hfull hpass

/-- No-omission/completeness direction for equal-size arithmetic scans: if a candidate
semantically satisfies `ScanInsertionOK`, then the reflected take-plane bit must be true.
This is the direction needed to prove that the executable scan did not omit the insertion. -/
theorem LaneInput.takePlane_true_of_scanInsertionOK
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (baseOf : List Nat → Vec4) (mb : Vec4) (x : Finset (Fin 13))
    (pairs : List (Nat × Nat))
    (hlen : I.lines.length ≤ 15)
    (hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseOf lv) I.lane =
        interCountList I.lines (laneLine lv I.lane))
    (htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseOf lv) mb (amOf lv) I.lane (laneLine lv I.lane) x.card)
    (hfull : foldOr (I.lineVertexPlanes.map amOf) = fullMask width)
    (hpairsSound : PairListSound pairs x)
    (hscan : ScanInsertionOK I.Fset x) :
    laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map amOf) mb) I.lane = true := by
  have hmax : ∀ i : Fin I.lines.length,
      (I.lines[i]).card = x.card → interCountList I.lines I.lines[i] ≤ val4 mb I.lane := by
    intro i _htie
    have himap : i.val < (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).length := by
      simpa [LaneInput.lines] using i.isLt
    have hm := List.getElem_map (fun lv => laneLine lv I.lane)
      (l := I.lineVertexPlanes) (i := i.val) (h := himap)
    have hi0 : i.val < I.lineVertexPlanes.length := by
      simpa using himap
    have hlv : I.lineVertexPlanes[i.val] ∈ I.lineVertexPlanes := List.getElem_mem hi0
    have hcons := htiedcons _ hlv
    have hbase := hbasecorrect _ hlv
    change interCountList (I.lineVertexPlanes.map fun lv => laneLine lv I.lane)
        ((I.lineVertexPlanes.map fun lv => laneLine lv I.lane)[i.val]'himap) ≤ val4 mb I.lane
    rw [hm]
    change interCountList I.lines (laneLine (I.lineVertexPlanes[i.val]) I.lane) ≤ val4 mb I.lane
    rw [← hbase]
    exact hcons.1 (by
      have hmtie : (laneLine (I.lineVertexPlanes[i.val]) I.lane).card = x.card := by
        rw [← hm]
        exact _htie
      exact hmtie)
  have hexists : ∃ i : Fin I.lines.length,
      (I.lines[i]).card = x.card ∧ interCountList I.lines I.lines[i] = val4 mb I.lane := by
    have ha := exists_laneBit_true_of_foldOr_eq_full hl (I.lineVertexPlanes.map amOf) hfull
    rcases ha with ⟨a, ha_mem, ha_bit⟩
    rw [List.mem_map] at ha_mem
    rcases ha_mem with ⟨lv, hlv, rfl⟩
    have hcons := htiedcons lv hlv
    have hbaseeq : val4 (baseOf lv) I.lane = val4 mb I.lane ∧ (laneLine lv I.lane).card = x.card :=
      (hcons.2).mp ha_bit
    have hbasecorr := hbasecorrect lv hlv
    have hmemP : ∃ lv2 ∈ I.lineVertexPlanes,
        ((laneLine lv2 I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv2 I.lane) = val4 mb I.lane) := by
      exact ⟨lv, hlv, hbaseeq.2, by rw [← hbasecorr, hbaseeq.1]⟩
    exact (exists_laneLine_mem_iff_fin I.lineVertexPlanes I.lane
      (fun line => line.card = x.card ∧ interCountList I.lines line = val4 mb I.lane)).mp hmemP
  have ham : ∀ lv ∈ I.lineVertexPlanes,
      (laneBit (amOf lv) I.lane = true) ↔
        (laneLine lv I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv I.lane) = val4 mb I.lane := by
    intro lv hlv
    have hcons := htiedcons lv hlv
    have hbasecorr := hbasecorrect lv hlv
    constructor
    · intro hb
      have hboth := (hcons.2).mp hb
      exact ⟨hboth.2, by rw [← hbasecorr]; exact hboth.1⟩
    · intro hboth
      apply (hcons.2).mpr
      constructor
      · rw [hbasecorr]
        exact hboth.2
      · exact hboth.1
  have hxnotList : x ∉ I.lines := by
    intro hx
    exact hscan.notMem (by
      rw [← I.lines_toFinset]
      exact List.mem_toFinset.mpr hx)
  have htiedIndex : IndexedTiedPass I.lines x :=
    (indexedTiedPass_iff_tiedPass I.lines I.Fset x I.lines_nodup I.lines_toFinset).mpr hscan.tiedPass
  have hpass : laneBit (scanPassPlane (fullMask width)
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map amOf) mb) I.lane = true := by
    change laneBit (scanPassPlane (fullMask width)
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map amOf) mb) I.lane = true
    exact scanPassPlane_true_of_indexedTiedPass_aligned hl I.lineVertexPlanes amOf mb x
      hxnotList hlen hmax hexists ham htiedIndex
  have hillegal : illegalVal I.lineVertexPlanes pairs I.lane = false :=
    illegalVal_false_of_pairLegal I.lineVertexPlanes pairs I.lane I.lines I.Fset x
      rfl I.lines_toFinset hpairsSound hscan.pairLegal
  have hlics : (icPlanes' I.lineVertexPlanes (vertValList x)).length ≤ 15 := by
    simpa [LaneInput.lines, icPlanes'] using hlen
  have htake := takePlane_correct hl I.lineVertexPlanes pairs
    (icPlanes' I.lineVertexPlanes (vertValList x)) (I.lineVertexPlanes.map amOf) mb hlics
  have hscanform := scanPassPlane_correct hl
    (icPlanes' I.lineVertexPlanes (vertValList x)) (I.lineVertexPlanes.map amOf) mb hlics
  rw [htake]
  rw [hscanform] at hpass
  simp [hillegal, hpass]

#print axioms LaneInput.takePlane_true_of_scanInsertionOK

#print axioms scanPass_of_takePlane_true
#print axioms illegalVal_false_of_takePlane_true
#print axioms LaneInput.scanInsertionOK_of_tiedTakePlane_lane

end BitplaneTakeScanBridge


namespace BitplaneDerivedUniformTake

open BitplaneDerivedUniformScan BitplaneDerivedBase BitplaneDerivedMax
open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open BitplaneTiedScanBridge BitplaneTakeScanBridge BitplaneLegalityBridge
open SizeInterListModel SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

/-- Uniform-size scan integration using the full take plane.  Besides the reflected
arithmetic inputs, this derives pair legality, nonmembership, and size dominance;
the only catalog-level arithmetic fact left as an explicit hypothesis is the cost cap. -/
theorem LaneInput.scanInsertionOK_of_derivedUniformTake_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13)) (pairs : List (Nat × Nat))
    (hlen : I.lineVertexPlanes.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (huniform : ∀ lv ∈ I.lineVertexPlanes, (laneLine lv I.lane).card = x.card)
    (hfull : foldOr (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes)) =
      fullMask width)
    (hpairs : PairListComplete pairs x)
    (htake : laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes))
        (mbDerived (fullMask width) I.lineVertexPlanes)) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlen
  have hpass := scanPass_of_takePlane_true hl I.lineVertexPlanes pairs
    (icPlanes' I.lineVertexPlanes (vertValList x))
    (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes))
    (mbDerived (fullMask width) I.lineVertexPlanes)
    (by simpa [LaneInput.lines, icPlanes'] using hlenlines) htake
  have hillegal := illegalVal_false_of_takePlane_true hl I.lineVertexPlanes pairs
    (icPlanes' I.lineVertexPlanes (vertValList x))
    (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes))
    (mbDerived (fullMask width) I.lineVertexPlanes)
    (by simpa [LaneInput.lines, icPlanes'] using hlenlines) htake
  have hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1 :=
    pairLegal_of_illegalVal_false I.lineVertexPlanes pairs I.lane I.lines I.Fset x
      rfl I.lines_toFinset hpairs hillegal
  have hxnotFinset : x ∉ I.Fset := by
    intro hxmem
    have hcap := hpairLegal x hxmem
    have hself : x ∩ x = x := Finset.inter_self x
    rw [hself] at hcap
    omega
  have hxnot : x ∉ I.lines := by
    intro hxmem
    exact hxnotFinset (by
      rw [← I.lines_toFinset]
      exact List.mem_toFinset.mpr hxmem)
  have hsizeMax : SizeDominates I.Fset x := by
    intro m hm
    rw [← I.lines_toFinset] at hm
    have hmLines : m ∈ I.lines := List.mem_toFinset.mp hm
    rw [LaneInput.lines, List.mem_map] at hmLines
    rcases hmLines with ⟨lv, hlv, rfl⟩
    rw [huniform lv hlv]
  have htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseVecOfRow I.lineVertexPlanes lv)
        (mbDerived (fullMask width) I.lineVertexPlanes)
        (amDerived (fullMask width) I.lineVertexPlanes lv) I.lane
        (laneLine lv I.lane) x.card := by
    intro lv hlv
    have hm := maxLineConsistent_amDerived hl I.lineVertexPlanes hlv
    have hc := huniform lv hlv
    constructor
    · intro _
      exact hm.1
    · constructor
      · intro hb
        exact ⟨(hm.2).mp hb, hc⟩
      · intro hboth
        exact (hm.2).mpr hboth.1
  have hndrows : (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).Nodup := by
    change I.lines.Nodup
    exact I.lines_nodup
  exact LaneInput.scanInsertionOK_of_tied_scanPassPlane_lane I hl
    (amDerived (fullMask width) I.lineVertexPlanes)
    (baseVecOfRow I.lineVertexPlanes)
    (mbDerived (fullMask width) I.lineVertexPlanes)
    x hxnotFinset hxnot hlenlines hsizeOk hpairLegal hcostOk hsizeMax
    (basecorrect_derived I.lineVertexPlanes I.lane hlen hndrows)
    htiedcons hfull hpass


/-- Cost cap for a uniform pure-triple family is determined entirely by row count.
This covers every scan-relevant pure-triple DVFEC class (K≤10) without a trusted
cost witness. -/
theorem costOk_of_uniform_triple (I : LaneInput)
    (hK : I.lineVertexPlanes.length ≤ 10)
    {x : Finset (Fin 13)} (hxcard : x.card = 3)
    (huniform : ∀ lv ∈ I.lineVertexPlanes, (laneLine lv I.lane).card = x.card) :
    lineCost x + familyCost I.Fset ≤ 23 := by
  have hcostrow : ∀ m ∈ I.Fset, lineCost m = 2 := by
    intro m hm
    rw [← I.lines_toFinset] at hm
    have hmLines : m ∈ I.lines := List.mem_toFinset.mp hm
    rw [LaneInput.lines, List.mem_map] at hmLines
    rcases hmLines with ⟨lv, hlv, rfl⟩
    have hc := huniform lv hlv
    rw [hxcard] at hc
    unfold lineCost
    rw [hc]
  have hsum : familyCost I.Fset = I.Fset.card * 2 := by
    unfold familyCost
    rw [Finset.sum_congr rfl hcostrow]
    simp [Finset.sum_const]
  have hcardset : I.Fset.card = I.lines.length := by
    rw [← I.lines_toFinset]
    exact List.toFinset_card_of_nodup I.lines_nodup
  have hlenlines : I.lines.length = I.lineVertexPlanes.length := by
    simp [LaneInput.lines]
  have hxlc : lineCost x = 2 := by
    unfold lineCost
    rw [hxcard]
  rw [hsum, hcardset, hlenlines, hxlc]
  omega

/-- Complete uniform pure-triple scan integration.  For scan-relevant pure-triple
states (at most ten rows), no structural catalog hypotheses remain: pair legality,
nonmembership, size dominance, size range, and cost are all derived from the plane
cardinality validation and the take-plane bit. -/
theorem LaneInput.scanInsertionOK_of_derivedUniformTripleTake_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13)) (pairs : List (Nat × Nat))
    (hK : I.lineVertexPlanes.length ≤ 10)
    (hxcard : x.card = 3)
    (huniform : ∀ lv ∈ I.lineVertexPlanes, (laneLine lv I.lane).card = x.card)
    (hfull : foldOr (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes)) =
      fullMask width)
    (hpairs : PairListComplete pairs x)
    (htake : laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map (amDerived (fullMask width) I.lineVertexPlanes))
        (mbDerived (fullMask width) I.lineVertexPlanes)) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5 := by omega
  have hcostOk := costOk_of_uniform_triple I hK hxcard huniform
  exact LaneInput.scanInsertionOK_of_derivedUniformTake_lane I hl x pairs
    (by omega) hsizeOk hcostOk huniform hfull hpairs htake

#print axioms costOk_of_uniform_triple
#print axioms LaneInput.scanInsertionOK_of_derivedUniformTripleTake_lane

#print axioms LaneInput.scanInsertionOK_of_derivedUniformTake_lane

end BitplaneDerivedUniformTake




namespace BitplaneDerivedMixedTake

open BitplaneDerivedBase BitplaneDerivedMax BitplaneMaskLaneInput BitplaneLaneGeometry
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 BitplaneTiedScanBridge
open BitplaneTakeScanBridge BitplaneLegalityBridge BitplaneCardinality BitplaneScanSemanticBridge SizeInterListModel SizeInterScanSemantics
open SizeInterMaximality BiglineFamilyBasic E19Atomic E19AtomicMask E19Sat

/-- Mask every digit plane of a packed 4-bit vector. -/
def maskVec4 (mask : Nat) (v : Vec4) : Vec4 :=
  ⟨v.b0 &&& mask, v.b1 &&& mask, v.b2 &&& mask, v.b3 &&& mask⟩

theorem val4_maskVec4 (mask : Nat) (v : Vec4) (lane : Nat) :
    val4 (maskVec4 mask v) lane =
      if laneBit mask lane then val4 v lane else 0 := by
  cases hm : laneBit mask lane <;>
  cases b0 : laneBit v.b0 lane <;>
  cases b1 : laneBit v.b1 lane <;>
  cases b2 : laneBit v.b2 lane <;>
  cases b3 : laneBit v.b3 lane <;>
  simp [maskVec4, val4, laneBit_land, hm, b0, b1, b2, b3, bval]

/-- Base vector of a row, zeroed outside lanes where the row has size `size`. -/
def tiedBaseVecOfRow (width : Nat) (rows : List (List Nat)) (lv : List Nat) (size : Nat) : Vec4 :=
  maskVec4 (sizeTiePlane width lv size) (baseVecOfRow rows lv)

/-- Per-size tied base maximum derived from row planes. -/
def tmbDerived (width : Nat) (rows : List (List Nat)) (size : Nat) : Vec4 :=
  max4List (fullMask width) (rows.map fun lv => tiedBaseVecOfRow width rows lv size)

/-- Per-row mixed-size argmax plane derived from row planes. -/
def tamDerived (width : Nat) (rows : List (List Nat)) (lv : List Nat) (size : Nat) : Nat :=
  tiedArgmaxPlane width lv size (baseVecOfRow rows lv) (tmbDerived width rows size)

theorem tiedMaxLineConsistent_tamDerived {width lane size : Nat} (hl : lane < width)
    (hs : size < 16) (rows : List (List Nat)) {lv : List Nat} (hlv : lv ∈ rows) :
    tiedMaxLineConsistent (baseVecOfRow rows lv)
      (tmbDerived width rows size)
      (tamDerived width rows lv size) lane
      (laneLine lv lane) size := by
  constructor
  · intro hcard
    have htie : laneBit (sizeTiePlane width lv size) lane = true := by
      rw [sizeTiePlane_correct hl hs]
      simp [hcard]
    have hmem : tiedBaseVecOfRow width rows lv size ∈
        rows.map (fun lv => tiedBaseVecOfRow width rows lv size) := by
      exact List.mem_map.mpr ⟨lv, hlv, rfl⟩
    have hlelist : val4 (tiedBaseVecOfRow width rows lv size) lane ≤
        maxValList (rows.map (fun lv => tiedBaseVecOfRow width rows lv size)) lane :=
      le_maxValList_of_mem _ _ _ hmem
    have hmaxeq : val4 (tmbDerived width rows size) lane =
        maxValList (rows.map (fun lv => tiedBaseVecOfRow width rows lv size)) lane := by
      unfold tmbDerived
      exact val4_max4List hl _
    rw [tiedBaseVecOfRow, val4_maskVec4, htie] at hlelist
    rw [← hmaxeq] at hlelist
    exact hlelist
  · constructor
    · intro hb
      have hcorrect := laneBit_tiedArgmaxPlane_correct hl hs lv
        (baseVecOfRow rows lv) (tmbDerived width rows size)
      unfold tamDerived at hb
      exact hcorrect.mp hb
    · intro hsem
      have hcorrect := laneBit_tiedArgmaxPlane_correct hl hs lv
        (baseVecOfRow rows lv) (tmbDerived width rows size)
      unfold tamDerived
      exact hcorrect.mpr hsem

theorem maxValList_eq_zero_of_forall (xs : List Vec4) (lane : Nat)
    (h : ∀ v ∈ xs, val4 v lane = 0) : maxValList xs lane = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : val4 x lane = 0 := h x (by simp)
      have ht : maxValList xs lane = 0 := ih (fun y hy => h y (by simp [hy]))
      simp [maxValList, hx, ht]

/-- If any represented row has the candidate size, the derived tied maximum is
attained by such a row.  Untied rows are masked to zero, so when the maximum is
zero any tied row attains it. -/
theorem exists_tied_base_eq_tmbDerived
    {width lane size : Nat} (hl : lane < width) (hs : size < 16)
    (rows : List (List Nat))
    (htied : ∃ lv ∈ rows, (laneLine lv lane).card = size) :
    ∃ lv ∈ rows, (laneLine lv lane).card = size ∧
      val4 (baseVecOfRow rows lv) lane = val4 (tmbDerived width rows size) lane := by
  classical
  rcases htied with ⟨lv0, hlv0, hcard0⟩
  let xs := rows.map fun lv => tiedBaseVecOfRow width rows lv size
  have hxne : xs ≠ [] := by
    intro hx
    have hm : tiedBaseVecOfRow width rows lv0 size ∈ xs :=
      List.mem_map.mpr ⟨lv0, hlv0, rfl⟩
    rw [hx] at hm
    contradiction
  obtain ⟨v, hv, hvmax⟩ := exists_eq_maxValList_of_mem xs lane hxne
  have hvxs : v ∈ xs := hv
  rw [List.mem_map] at hvxs
  rcases hvxs with ⟨lv, hlv, rfl⟩
  have hmaxeq : val4 (tmbDerived width rows size) lane = maxValList xs lane := by
    unfold tmbDerived xs
    exact val4_max4List hl _
  by_cases htie : laneBit (sizeTiePlane width lv size) lane = true
  · have hcard : (laneLine lv lane).card = size := by
      have hc := sizeTiePlane_correct hl hs lv
      rw [hc] at htie
      exact of_decide_eq_true htie
    refine ⟨lv, hlv, hcard, ?_⟩
    have hvbase : val4 (tiedBaseVecOfRow width rows lv size) lane =
        val4 (baseVecOfRow rows lv) lane := by
      rw [tiedBaseVecOfRow, val4_maskVec4, htie]
      simp
    rw [← hvbase, hvmax, ← hmaxeq]
  · have hvzero : val4 (tiedBaseVecOfRow width rows lv size) lane = 0 := by
      rw [tiedBaseVecOfRow, val4_maskVec4]
      simp [htie]
    have hmaxzero : maxValList xs lane = 0 := by
      rw [← hvmax, hvzero]
    refine ⟨lv0, hlv0, hcard0, ?_⟩
    have hm0 : tiedBaseVecOfRow width rows lv0 size ∈ xs :=
      List.mem_map.mpr ⟨lv0, hlv0, rfl⟩
    have hle0 : val4 (tiedBaseVecOfRow width rows lv0 size) lane ≤ maxValList xs lane :=
      le_maxValList_of_mem _ _ _ hm0
    have htb0 : val4 (tiedBaseVecOfRow width rows lv0 size) lane = 0 := by
      rw [hmaxzero] at hle0
      exact Nat.eq_zero_of_le_zero hle0
    have htie0 : laneBit (sizeTiePlane width lv0 size) lane = true := by
      rw [sizeTiePlane_correct hl hs]
      simp [hcard0]
    have hb0 : val4 (baseVecOfRow rows lv0) lane = 0 := by
      rw [tiedBaseVecOfRow, val4_maskVec4, htie0] at htb0
      simpa using htb0
    rw [hb0, hmaxeq, hmaxzero]

/-- Lanes where some represented row is larger than the candidate. -/
def sizeExceedPlane (width : Nat) (rows : List (List Nat)) (size : Nat) : Nat :=
  foldOr (rows.map fun lv => gt4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size))

theorem sizeDominates_of_sizeExceedPlane_false
    {width lane size : Nat} (hl : lane < width) (hs : size < 16)
    (rows : List (List Nat))
    (hbit : laneBit (sizeExceedPlane width rows size) lane = false) :
    ∀ lv ∈ rows, (laneLine lv lane).card ≤ size := by
  intro lv hlv
  by_contra hn
  have hgtsize : (laneLine lv lane).card > size := by omega
  have hgt : laneBit (gt4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size)) lane = true := by
    rw [gt4_correct hl, cardVecOfPlanes_correct, val4_constVec4 hl hs]
    simp [hgtsize]
  have hmem : gt4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size) ∈
      rows.map (fun lv => gt4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size)) := by
    exact List.mem_map.mpr ⟨lv, hlv, rfl⟩
  have hany : (rows.map (fun lv =>
      gt4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size))).any
      (fun x => laneBit x lane) = true := by
    exact List.any_eq_true.mpr ⟨_, hmem, hgt⟩
  have hfold : laneBit (sizeExceedPlane width rows size) lane = true := by
    unfold sizeExceedPlane
    rw [laneBit_foldOr]
    exact hany
  rw [hfold] at hbit
  cases hbit

theorem sizeExceedPlane_false_of_rows_le
    {width lane size : Nat} (hl : lane < width) (hs : size < 16)
    (rows : List (List Nat))
    (hle : ∀ lv ∈ rows, (laneLine lv lane).card ≤ size) :
    laneBit (sizeExceedPlane width rows size) lane = false := by
  cases hb : laneBit (sizeExceedPlane width rows size) lane
  · rfl
  · exfalso
    unfold sizeExceedPlane at hb
    rw [laneBit_foldOr] at hb
    rcases List.any_eq_true.mp hb with ⟨x, hx, hxbit⟩
    rw [List.mem_map] at hx
    rcases hx with ⟨lv, hlv, rfl⟩
    rw [gt4_correct hl, cardVecOfPlanes_correct, val4_constVec4 hl hs] at hxbit
    have hgt : (laneLine lv lane).card > size := of_decide_eq_true hxbit
    exact not_le_of_gt hgt (hle lv hlv)

/-- Take plane with explicit size dominance: no represented row may exceed the
candidate size, in addition to pair legality and tied-pass arithmetic. -/
def mixedTakePlane (width : Nat) (lineVertexPlanes : List (List Nat))
    (pairs : List (Nat × Nat)) (ics ams : List Nat) (mb : Vec4) (size : Nat) : Nat :=
  (bn (fullMask width) (sizeExceedPlane width lineVertexPlanes size)) &&&
    takePlane (fullMask width) lineVertexPlanes pairs ics ams mb

theorem scanPass_of_mixedTakePlane_true {width lane size : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat))
    (ics ams : List Nat) (mb : Vec4) (hlen : ics.length ≤ 15)
    (h : laneBit (mixedTakePlane width lineVertexPlanes pairs ics ams mb size) lane = true) :
    laneBit (scanPassPlane (fullMask width) ics ams mb) lane = true ∧
      laneBit (sizeExceedPlane width lineVertexPlanes size) lane = false ∧
      illegalVal lineVertexPlanes pairs lane = false := by
  unfold mixedTakePlane at h
  rw [laneBit_land, Bool.and_eq_true] at h
  rcases h with ⟨hsize, htake⟩
  have htakeparts := scanPass_of_takePlane_true hl lineVertexPlanes pairs ics ams mb hlen htake
  have hillegal := illegalVal_false_of_takePlane_true hl lineVertexPlanes pairs ics ams mb hlen htake
  rw [laneBit_bn (laneBit_fullMask hl)] at hsize
  have hszfalse : laneBit (sizeExceedPlane width lineVertexPlanes size) lane = false := by
    cases hb : laneBit (sizeExceedPlane width lineVertexPlanes size) lane
    · rfl
    · simp [hb] at hsize
  exact ⟨htakeparts, hszfalse, hillegal⟩

/-- Soundness of the fully derived mixed-size take plane.  Pair legality,
nonmembership, and size dominance are bitplane-derived.  The tied-pass branch is
proved either from the derived per-size argmax row or vacuously when the lane has
no row of the candidate size.  Cost remains an explicit arithmetic hypothesis. -/
theorem LaneInput.scanInsertionOK_of_derivedMixedTake_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13)) (pairs : List (Nat × Nat))
    (hlen : I.lineVertexPlanes.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hpairs : PairListComplete pairs x)
    (htake : laneBit (mixedTakePlane width I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
        (tmbDerived width I.lineVertexPlanes x.card) x.card) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  classical
  have hsx : x.card < 16 := by omega
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlen
  have hlics : (icPlanes' I.lineVertexPlanes (vertValList x)).length ≤ 15 := by
    simpa [LaneInput.lines, icPlanes'] using hlenlines
  obtain ⟨hpass, hszfalse, hillegal⟩ :=
    scanPass_of_mixedTakePlane_true hl I.lineVertexPlanes pairs
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card) hlics htake
  have hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1 :=
    pairLegal_of_illegalVal_false I.lineVertexPlanes pairs I.lane I.lines I.Fset x
      rfl I.lines_toFinset hpairs hillegal
  have hxnotFinset : x ∉ I.Fset := by
    intro hxmem
    have hcap := hpairLegal x hxmem
    rw [Finset.inter_self x] at hcap
    omega
  have hxnot : x ∉ I.lines := by
    intro hxmem
    exact hxnotFinset (by
      rw [← I.lines_toFinset]
      exact List.mem_toFinset.mpr hxmem)
  have hrowle : ∀ lv ∈ I.lineVertexPlanes,
      (laneLine lv I.lane).card ≤ x.card :=
    sizeDominates_of_sizeExceedPlane_false hl hsx I.lineVertexPlanes hszfalse
  have hsizeMax : SizeDominates I.Fset x := by
    intro m hm
    rw [← I.lines_toFinset] at hm
    have hmLines : m ∈ I.lines := List.mem_toFinset.mp hm
    rw [LaneInput.lines, List.mem_map] at hmLines
    rcases hmLines with ⟨lv, hlv, rfl⟩
    exact hrowle lv hlv
  by_cases htiedexists : ∃ lv ∈ I.lineVertexPlanes,
      (laneLine lv I.lane).card = x.card
  · have hndrows : (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).Nodup := by
      change I.lines.Nodup
      exact I.lines_nodup
    have hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
        val4 (baseVecOfRow I.lineVertexPlanes lv) I.lane =
          interCountList I.lines (laneLine lv I.lane) :=
      basecorrect_derived I.lineVertexPlanes I.lane hlen hndrows
    have htiedcons : ∀ lv ∈ I.lineVertexPlanes,
        tiedMaxLineConsistent (baseVecOfRow I.lineVertexPlanes lv)
          (tmbDerived width I.lineVertexPlanes x.card)
          (tamDerived width I.lineVertexPlanes lv x.card) I.lane
          (laneLine lv I.lane) x.card := by
      intro lv hlv
      exact tiedMaxLineConsistent_tamDerived hl hsx I.lineVertexPlanes hlv
    have hmax : ∀ i : Fin I.lines.length,
        (I.lines[i]).card = x.card →
          interCountList I.lines I.lines[i] ≤
            val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
      intro i htie
      have himap : i.val < (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).length := by
        simpa [LaneInput.lines] using i.isLt
      have hm := List.getElem_map (fun lv => laneLine lv I.lane)
        (l := I.lineVertexPlanes) (i := i.val) (h := himap)
      have hi0 : i.val < I.lineVertexPlanes.length := by
        simpa using himap
      have hlv : I.lineVertexPlanes[i.val] ∈ I.lineVertexPlanes := List.getElem_mem hi0
      have hcons := htiedcons _ hlv
      have hbase := hbasecorrect _ hlv
      change interCountList (I.lineVertexPlanes.map fun lv => laneLine lv I.lane)
          ((I.lineVertexPlanes.map fun lv => laneLine lv I.lane)[i.val]'himap) ≤
        val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane
      rw [hm]
      change interCountList I.lines (laneLine (I.lineVertexPlanes[i.val]) I.lane) ≤
        val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane
      rw [← hbase]
      exact hcons.1 (by
        have hmtie : (laneLine (I.lineVertexPlanes[i.val]) I.lane).card = x.card := by
          rw [← hm]
          exact htie
        exact hmtie)
    have hexists : ∃ i : Fin I.lines.length,
        (I.lines[i]).card = x.card ∧
          interCountList I.lines I.lines[i] =
            val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
      obtain ⟨lv, hlv, hcard, hbaseeq⟩ :=
        exists_tied_base_eq_tmbDerived hl hsx I.lineVertexPlanes htiedexists
      have hbasecorr := hbasecorrect lv hlv
      have hmemP : ∃ lv2 ∈ I.lineVertexPlanes,
          ((laneLine lv2 I.lane).card = x.card ∧
            interCountList I.lines (laneLine lv2 I.lane) =
              val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane) := by
        exact ⟨lv, hlv, hcard, by rw [← hbasecorr, hbaseeq]⟩
      exact (exists_laneLine_mem_iff_fin I.lineVertexPlanes I.lane
        (fun line => line.card = x.card ∧ interCountList I.lines line =
          val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane)).mp hmemP
    have ham : ∀ lv ∈ I.lineVertexPlanes,
        (laneBit (tamDerived width I.lineVertexPlanes lv x.card) I.lane = true) ↔
          (laneLine lv I.lane).card = x.card ∧
            interCountList I.lines (laneLine lv I.lane) =
              val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
      intro lv hlv
      have hcons := htiedcons lv hlv
      have hbasecorr := hbasecorrect lv hlv
      constructor
      · intro hb
        have hboth := (hcons.2).mp hb
        exact ⟨hboth.2, by rw [← hbasecorr]; exact hboth.1⟩
      · intro hboth
        apply (hcons.2).mpr
        constructor
        · rw [hbasecorr]
          exact hboth.2
        · exact hboth.1
    exact LaneInput.scanInsertionOK_of_scanPassPlane_lane I hl
      (fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card) x
      hxnotFinset hxnot hlenlines hsizeOk hpairLegal hcostOk hsizeMax
      hmax hexists ham hpass
  · have htiedVac : TiedPass I.Fset x := by
      intro m hm hmcard
      rw [← I.lines_toFinset] at hm
      have hmLines : m ∈ I.lines := List.mem_toFinset.mp hm
      rw [LaneInput.lines, List.mem_map] at hmLines
      rcases hmLines with ⟨lv, hlv, rfl⟩
      exfalso
      exact htiedexists ⟨lv, hlv, hmcard⟩
    exact {
      notMem := hxnotFinset
      sizeOk := hsizeOk
      pairLegal := hpairLegal
      costOk := hcostOk
      sizeMax := hsizeMax
      tiedPass := htiedVac
    }

/-- No-omission direction for the fully derived mixed-size take plane.  In the
vacuous tied case the derived maximum is zero and no argmax bit can fire, so the
scan-pass comparison is automatically true. -/
theorem LaneInput.mixedTakePlane_true_of_scanInsertionOK
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (x : Finset (Fin 13)) (pairs : List (Nat × Nat))
    (hlen : I.lineVertexPlanes.length ≤ 15)
    (hpairsSound : PairListSound pairs x)
    (hscan : ScanInsertionOK I.Fset x) :
    laneBit (mixedTakePlane width I.lineVertexPlanes pairs
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
        (tmbDerived width I.lineVertexPlanes x.card) x.card) I.lane = true := by
  classical
  have hsx : x.card < 16 := by
    have hxc := hscan.sizeOk.2
    omega
  have hlenlines : I.lines.length ≤ 15 := by
    simpa [LaneInput.lines] using hlen
  have hlics : (icPlanes' I.lineVertexPlanes (vertValList x)).length ≤ 15 := by
    simpa [LaneInput.lines, icPlanes'] using hlenlines
  have hrowle : ∀ lv ∈ I.lineVertexPlanes,
      (laneLine lv I.lane).card ≤ x.card := by
    intro lv hlv
    have hm : laneLine lv I.lane ∈ I.Fset := by
      rw [← I.lines_toFinset]
      apply List.mem_toFinset.mpr
      rw [LaneInput.lines]
      exact List.mem_map.mpr ⟨lv, hlv, rfl⟩
    exact hscan.sizeMax _ hm
  have hszfalse := sizeExceedPlane_false_of_rows_le hl hsx I.lineVertexPlanes hrowle
  have hillegal : illegalVal I.lineVertexPlanes pairs I.lane = false :=
    illegalVal_false_of_pairLegal I.lineVertexPlanes pairs I.lane I.lines I.Fset x
      rfl I.lines_toFinset hpairsSound hscan.pairLegal
  have hxnotList : x ∉ I.lines := by
    intro hx
    exact hscan.notMem (by
      rw [← I.lines_toFinset]
      exact List.mem_toFinset.mpr hx)
  have htiedIndex : IndexedTiedPass I.lines x :=
    (indexedTiedPass_iff_tiedPass I.lines I.Fset x I.lines_nodup I.lines_toFinset).mpr hscan.tiedPass
  have hndrows : (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).Nodup := by
    change I.lines.Nodup
    exact I.lines_nodup
  have hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseVecOfRow I.lineVertexPlanes lv) I.lane =
        interCountList I.lines (laneLine lv I.lane) :=
    basecorrect_derived I.lineVertexPlanes I.lane hlen hndrows
  have htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseVecOfRow I.lineVertexPlanes lv)
        (tmbDerived width I.lineVertexPlanes x.card)
        (tamDerived width I.lineVertexPlanes lv x.card) I.lane
        (laneLine lv I.lane) x.card := by
    intro lv hlv
    exact tiedMaxLineConsistent_tamDerived hl hsx I.lineVertexPlanes hlv
  have hpass : laneBit (scanPassPlane (fullMask width)
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card)) I.lane = true := by
    by_cases htiedexists : ∃ lv ∈ I.lineVertexPlanes,
        (laneLine lv I.lane).card = x.card
    · have hmax : ∀ i : Fin I.lines.length,
          (I.lines[i]).card = x.card →
            interCountList I.lines I.lines[i] ≤
              val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
        intro i htie
        have himap : i.val < (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).length := by
          simpa [LaneInput.lines] using i.isLt
        have hm := List.getElem_map (fun lv => laneLine lv I.lane)
          (l := I.lineVertexPlanes) (i := i.val) (h := himap)
        have hi0 : i.val < I.lineVertexPlanes.length := by
          simpa using himap
        have hlv : I.lineVertexPlanes[i.val] ∈ I.lineVertexPlanes := List.getElem_mem hi0
        have hcons := htiedcons _ hlv
        have hbase := hbasecorrect _ hlv
        change interCountList (I.lineVertexPlanes.map fun lv => laneLine lv I.lane)
            ((I.lineVertexPlanes.map fun lv => laneLine lv I.lane)[i.val]'himap) ≤
          val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane
        rw [hm]
        change interCountList I.lines (laneLine (I.lineVertexPlanes[i.val]) I.lane) ≤
          val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane
        rw [← hbase]
        exact hcons.1 (by
          have hmtie : (laneLine (I.lineVertexPlanes[i.val]) I.lane).card = x.card := by
            rw [← hm]
            exact htie
          exact hmtie)
      have hexists : ∃ i : Fin I.lines.length,
          (I.lines[i]).card = x.card ∧
            interCountList I.lines I.lines[i] =
              val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
        obtain ⟨lv, hlv, hcard, hbaseeq⟩ :=
          exists_tied_base_eq_tmbDerived hl hsx I.lineVertexPlanes htiedexists
        have hbasecorr := hbasecorrect lv hlv
        have hmemP : ∃ lv2 ∈ I.lineVertexPlanes,
            ((laneLine lv2 I.lane).card = x.card ∧
              interCountList I.lines (laneLine lv2 I.lane) =
                val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane) := by
          exact ⟨lv, hlv, hcard, by rw [← hbasecorr, hbaseeq]⟩
        exact (exists_laneLine_mem_iff_fin I.lineVertexPlanes I.lane
          (fun line => line.card = x.card ∧ interCountList I.lines line =
            val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane)).mp hmemP
      have ham : ∀ lv ∈ I.lineVertexPlanes,
          (laneBit (tamDerived width I.lineVertexPlanes lv x.card) I.lane = true) ↔
            (laneLine lv I.lane).card = x.card ∧
              interCountList I.lines (laneLine lv I.lane) =
                val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane := by
        intro lv hlv
        have hcons := htiedcons lv hlv
        have hbasecorr := hbasecorrect lv hlv
        constructor
        · intro hb
          have hboth := (hcons.2).mp hb
          exact ⟨hboth.2, by rw [← hbasecorr]; exact hboth.1⟩
        · intro hboth
          apply (hcons.2).mpr
          constructor
          · rw [hbasecorr]
            exact hboth.2
          · exact hboth.1
      exact scanPassPlane_true_of_indexedTiedPass_aligned hl I.lineVertexPlanes
        (fun lv => tamDerived width I.lineVertexPlanes lv x.card)
        (tmbDerived width I.lineVertexPlanes x.card) x
        hxnotList hlenlines hmax hexists ham htiedIndex
    · have htiedbasezero : ∀ v ∈ I.lineVertexPlanes.map
          (fun lv => tiedBaseVecOfRow width I.lineVertexPlanes lv x.card),
          val4 v I.lane = 0 := by
        intro v hv
        rw [List.mem_map] at hv
        rcases hv with ⟨lv, hlv, rfl⟩
        rw [tiedBaseVecOfRow, val4_maskVec4]
        have htiefalse : laneBit (sizeTiePlane width lv x.card) I.lane = false := by
          cases hb : laneBit (sizeTiePlane width lv x.card) I.lane
          · rfl
          · exfalso
            have hc := sizeTiePlane_correct hl hsx lv
            rw [hc] at hb
            exact htiedexists ⟨lv, hlv, of_decide_eq_true hb⟩
        simp [htiefalse]
      have hmaxzero : maxValList (I.lineVertexPlanes.map
          (fun lv => tiedBaseVecOfRow width I.lineVertexPlanes lv x.card)) I.lane = 0 :=
        maxValList_eq_zero_of_forall _ _ htiedbasezero
      have hmbzero : val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane = 0 := by
        unfold tmbDerived
        rw [val4_max4List hl]
        exact hmaxzero
      have hamvac : ∀ lv ∈ I.lineVertexPlanes,
          (laneBit (tamDerived width I.lineVertexPlanes lv x.card) I.lane = true) ↔
            ((laneLine lv I.lane).card = x.card ∧
              interCountList I.lines (laneLine lv I.lane) =
                val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane) := by
        intro lv hlv
        constructor
        · intro hb
          have hboth := (htiedcons lv hlv).2.mp hb
          exact False.elim (htiedexists ⟨lv, hlv, hboth.2⟩)
        · intro hboth
          exact False.elim (htiedexists ⟨lv, hlv, hboth.1⟩)
      have hhitiff :=
        hitMaxVal_aligned_iff_exists I.lineVertexPlanes I.lane x
          (fun lv => tamDerived width I.lineVertexPlanes lv x.card)
          (fun lv => (laneLine lv I.lane).card = x.card ∧
            interCountList I.lines (laneLine lv I.lane) =
              val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane) hamvac
      have hhitfalse : hitMaxVal
          (icPlanes' I.lineVertexPlanes (vertValList x))
          (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
          I.lane = false := by
        cases hh : hitMaxVal (icPlanes' I.lineVertexPlanes (vertValList x))
          (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card) I.lane
        · rfl
        · exfalso
          rcases (hhitiff.mp hh) with ⟨lv, hlv, -, hcard, -⟩
          exact htiedexists ⟨lv, hlv, hcard⟩
      have hform := scanPassPlane_correct hl
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
        (tmbDerived width I.lineVertexPlanes x.card) hlics
      have hor : countVal (icPlanes' I.lineVertexPlanes (vertValList x)) I.lane >
          val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane ∨
        (countVal (icPlanes' I.lineVertexPlanes (vertValList x)) I.lane =
          val4 (tmbDerived width I.lineVertexPlanes x.card) I.lane ∧
          hitMaxVal (icPlanes' I.lineVertexPlanes (vertValList x))
            (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
            I.lane = false) := by
        cases hc : countVal (icPlanes' I.lineVertexPlanes (vertValList x)) I.lane
        · right
          constructor
          · rw [hmbzero]
          · exact hhitfalse
        · left
          omega
      rw [hform]
      simp [hor]
  have htakebit : laneBit (takePlane (fullMask width) I.lineVertexPlanes pairs
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card)) I.lane = true := by
    have htakecorrect := takePlane_correct hl I.lineVertexPlanes pairs
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card) hlics
    have hscanform := scanPassPlane_correct hl
      (icPlanes' I.lineVertexPlanes (vertValList x))
      (I.lineVertexPlanes.map fun lv => tamDerived width I.lineVertexPlanes lv x.card)
      (tmbDerived width I.lineVertexPlanes x.card) hlics
    rw [htakecorrect]
    rw [hscanform] at hpass
    simp [hillegal, hpass]
  unfold mixedTakePlane
  rw [laneBit_land, Bool.and_eq_true]
  constructor
  · rw [laneBit_bn (laneBit_fullMask hl), hszfalse]
    rfl
  · exact htakebit


end BitplaneDerivedMixedTake
