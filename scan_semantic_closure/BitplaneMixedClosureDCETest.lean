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

def pass4 (full : Nat) (cc mb : Vec4) (hit : Nat) : Nat :=
  gt4 full cc mb ||| (eq4 full cc mb &&& bn full hit)

theorem pass4_correct {width lane : Nat} (hl : lane < width) (cc mb : Vec4) (hit : Nat) :
    laneBit (pass4 (fullMask width) cc mb hit) lane =
      decide (val4 cc lane > val4 mb lane ∨
        (val4 cc lane = val4 mb lane ∧ laneBit hit lane = false)) := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  simp [pass4, laneBit_lor, laneBit_land, laneBit_bn, hf, gt4_correct hl, eq4_correct hl]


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

end BitplaneScanLogic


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


namespace SizeInterPassAlgebra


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



end SizeInterListModel


namespace BitplaneLaneGeometry

open BitplaneScanLogic BitplaneCount4 SizeInterMaximality


def laneLine (lv : List Nat) (lane : Nat) : Finset (Fin 13) :=
  Finset.univ.filter (fun v => laneBit (lv.getD v.val 0) lane = true)

theorem mem_laneLine (lv : List Nat) (lane : Nat) (v : Fin 13) :
    v ∈ laneLine lv lane ↔ laneBit (lv.getD v.val 0) lane = true := by
  simp [laneLine]


noncomputable def vertValList (x : Finset (Fin 13)) : List Nat :=
  x.toList.map Fin.val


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





end BitplaneLaneGeometry



namespace E19Atomic

def pos (w i : Nat) : Nat := (w >>> (5*i)) % 32

end E19Atomic

namespace E19AtomicMask

open E19Atomic

end E19AtomicMask

namespace E19Sat

end E19Sat

namespace E19E2E

end E19E2E

namespace E19TerminalScan

open E19Sat E19E2E

inductive NTree where
  | leaf (x : Nat)
  | node (l r : NTree)

end E19TerminalScan

namespace E19Sat

open E19Atomic E19AtomicMask

end E19Sat

namespace E19SatTarget

open E19Sat E19E2E

end E19SatTarget

namespace E19FastSatTarget

open E19AtomicMask E19Sat E19E2E E19SatTarget

def bits (x pos len : Nat) : Nat := (x >>> pos) &&& ((1 <<< len) - 1)
end E19FastSatTarget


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

theorem testBit_encode_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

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




end E19AtomicMask




open Finset E19Atomic

namespace E19AtomicMask

end E19AtomicMask




open Finset E19Atomic E19AtomicMask

namespace E19Sat

abbrev img (e : Fin 13 ≃ Fin 13) (W : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  W.image (Finset.map e.toEmbedding)

end E19Sat


namespace BitplaneMaskBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4
open E19Atomic E19AtomicMask E19Sat


theorem laneLine_eq_decode_of_bitwise
    (lv : List Nat) (lane mask : Nat)
    (hmask : ∀ v : Fin 13,
      laneBit (lv.getD v.val 0) lane = mask.testBit v.val) :
    laneLine lv lane = decode 13 mask := by
  ext v
  rw [mem_laneLine]
  simp [decode]
  exact hmask v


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




end BitplaneMaskBridge


namespace BitplaneScanSemanticBridge

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic BitplaneLaneGeometry
open SizeInterMaximality SizeInterListModel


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





end BitplaneScanSemanticBridge


namespace PermutationAction

variable {V : Type} [DecidableEq V]
open SizeInterMaximality

end PermutationAction


namespace BiglineFamilyBasic

variable {V : Type} [DecidableEq V]
open PermutationAction


def lineCost (L : Finset V) : Nat :=
  L.card * (L.card - 1) / 2 - 1

def familyCost (F : Finset (Finset V)) : Nat :=
  F.sum lineCost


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


end SizeInterScanSemantics


namespace BitplaneScanInsertionBridge

open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 BitplaneLaneGeometry BitplaneScanSemanticBridge
open SizeInterListModel SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic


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


end BitplaneScanInsertionBridge


namespace BitplaneMaskLaneInput

open BitplaneLaneGeometry BitplaneMaskBridge BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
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


end LaneInput
end BitplaneMaskLaneInput


namespace BitplaneUniformScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat


end BitplaneUniformScanBridge


namespace BitplaneEraseIdxBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 SizeInterListModel SizeInterMaximality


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



end BitplaneEraseIdxBridge


namespace BitplaneDerivedMax

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic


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


def max4List (full : Nat) : List Vec4 → Vec4
  | [] => zero4
  | x :: xs => max4 full x (max4List full xs)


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


end BitplaneDerivedMax


namespace BitplaneDerivedBase

open BitplaneCount4 BitplaneScanLogic BitplaneLaneGeometry SizeInterListModel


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


end BitplaneDerivedBase


namespace BitplaneDerivedUniformScan

open BitplaneDerivedBase BitplaneDerivedMax BitplaneCount4 BitplaneCompare4
open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanLogic SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat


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


def sizeTiePlane (width : Nat) (lv : List Nat) (size : Nat) : Nat :=
  eq4 (fullMask width) (cardVecOfPlanes lv) (constVec4 width size)

theorem sizeTiePlane_correct {width lane size : Nat} (hl : lane < width)
    (hs : size < 16) (lv : List Nat) :
    laneBit (sizeTiePlane width lv size) lane =
      decide ((laneLine lv lane).card = size) := by
  unfold sizeTiePlane
  rw [eq4_correct hl, cardVecOfPlanes_correct, val4_constVec4 hl hs]


end BitplaneCardinality


namespace BitplaneTiedScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic BitplaneCardinality
open E19Atomic E19AtomicMask E19Sat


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


def tiedMaxLineConsistent (base mb : Vec4) (am lane : Nat) (line : Finset (Fin 13))
    (size : Nat) : Prop :=
  (line.card = size → val4 base lane ≤ val4 mb lane) ∧
    (laneBit am lane = true ↔ val4 base lane = val4 mb lane ∧ line.card = size)


end BitplaneTiedScanBridge


namespace BitplaneLegalityBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 SizeInterMaximality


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


def PairListComplete (pairs : List (Nat × Nat)) (x : Finset (Fin 13)) : Prop :=
  ∀ u v : Fin 13, u ∈ x → v ∈ x → u ≠ v →
    (u.val, v.val) ∈ pairs ∨ (v.val, u.val) ∈ pairs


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


def PairListSound (pairs : List (Nat × Nat)) (x : Finset (Fin 13)) : Prop :=
  ∀ u v : Nat, (u, v) ∈ pairs →
    ∃ hu : u < 13, ∃ hv : v < 13,
      (⟨u, hu⟩ : Fin 13) ∈ x ∧ (⟨v, hv⟩ : Fin 13) ∈ x ∧ u ≠ v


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


end BitplaneTakeScanBridge


namespace BitplaneDerivedUniformTake

open BitplaneDerivedUniformScan BitplaneDerivedBase BitplaneDerivedMax
open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open BitplaneTiedScanBridge BitplaneTakeScanBridge BitplaneLegalityBridge
open SizeInterListModel SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat


end BitplaneDerivedUniformTake




namespace BitplaneDerivedMixedTake

open BitplaneDerivedBase BitplaneDerivedMax BitplaneMaskLaneInput BitplaneLaneGeometry
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 BitplaneTiedScanBridge
open BitplaneTakeScanBridge BitplaneLegalityBridge BitplaneCardinality BitplaneScanSemanticBridge SizeInterListModel SizeInterScanSemantics
open SizeInterMaximality BiglineFamilyBasic E19Atomic E19AtomicMask E19Sat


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


def tiedBaseVecOfRow (width : Nat) (rows : List (List Nat)) (lv : List Nat) (size : Nat) : Vec4 :=
  maskVec4 (sizeTiePlane width lv size) (baseVecOfRow rows lv)


def tmbDerived (width : Nat) (rows : List (List Nat)) (size : Nat) : Vec4 :=
  max4List (fullMask width) (rows.map fun lv => tiedBaseVecOfRow width rows lv size)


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
