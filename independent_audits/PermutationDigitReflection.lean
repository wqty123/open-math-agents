import E19m.TerminalBPValidateCore
import E19m.PlaneCoverageReflection
import E19m.PermutationMatrixCore
import E19m.ReferenceLaneCoverageBridge
import Mathlib.Data.Fintype.EquivFin

/-!
# Lane-varying 4-bit permutation digit reflection

The artifact stores four bitplanes per input vertex.  At each lane these bits are a
4-bit output digit.  A width-parallel validator checks range `<13` and pairwise
distinctness; semantically those digits are therefore a vertex permutation.
-/

namespace PermutationDigitReflection

open E19PlaneCoverageReflection E19PlaneGeometry E19PlanePermutationBridge

def digitRow (pdigs : List (List Nat)) (x : Nat) : List Nat := pdigs.getD x []

def digitValidPlane (full : Nat) (row : List Nat) : Nat :=
  bn full (badColorPlane4 row)

def digitDistinctPlane (full : Nat) (a b : List Nat) : Nat :=
  bn full (colorEqPlaneXor full a b)

/-- Width-parallel validation of lane-varying 4-bit permutation digits.  Pairs are
checked only for `x<y`; inactive lanes are masked by the outer `full` initial value. -/
def permDigitsValidPlane (full : Nat) (pdigs : List (List Nat)) : Nat :=
  foldAnd (List.range 13) (fun x =>
    digitValidPlane full (digitRow pdigs x) &&&
      foldAnd (List.range 13) (fun y =>
        if x < y then digitDistinctPlane full (digitRow pdigs x) (digitRow pdigs y) else full) full) full

theorem scalar_digit_lt13_of_valid (full : Nat) (row : List Nat) (lane : Nat)
    (hf : laneBit full lane = true)
    (h : laneBit (digitValidPlane full row) lane = true) :
    scalarColor4 row lane < 13 := by
  unfold digitValidPlane at h
  rw [laneBit_bn _ _ lane hf] at h
  have hfalse : laneBit (badColorPlane4 row) lane = false := by
    cases hb : laneBit (badColorPlane4 row) lane <;> simp [hb] at h ⊢
  exact scalarColor4_lt_13_of_badColor_false hfalse

theorem scalar_digit_ne_of_distinct (full : Nat) (a b : List Nat) (lane : Nat)
    (hf : laneBit full lane = true)
    (h : laneBit (digitDistinctPlane full a b) lane = true) :
    scalarColor4 a lane ≠ scalarColor4 b lane := by
  unfold digitDistinctPlane at h
  rw [laneBit_bn _ _ lane hf] at h
  have hfalse : laneBit (colorEqPlaneXor full a b) lane = false := by
    cases hb : laneBit (colorEqPlaneXor full a b) lane <;> simp [hb] at h ⊢
  intro heq
  have htrue := colorEqXor_true_of_scalarColor4_eq full a b lane hf heq
  rw [htrue] at hfalse
  simp at hfalse

theorem permDigitsValidPlane_spec (full : Nat) (pdigs : List (List Nat)) (lane : Nat)
    (hf : laneBit full lane = true)
    (hvalid : laneBit (permDigitsValidPlane full pdigs) lane = true) :
    (∀ x < 13, scalarColor4 (digitRow pdigs x) lane < 13) ∧
    (∀ x y, x < 13 → y < 13 → x ≠ y →
      scalarColor4 (digitRow pdigs x) lane ≠ scalarColor4 (digitRow pdigs y) lane) := by
  unfold permDigitsValidPlane at hvalid
  rw [laneBit] at hvalid
  have hft : full.testBit lane = true := hf
  rw [testBit_foldAnd, hft] at hvalid
  simp [List.all_eq_true, List.mem_range] at hvalid
  constructor
  · intro x hx
    have hxouter := hvalid x hx
    exact scalar_digit_lt13_of_valid full (digitRow pdigs x) lane hf hxouter.1
  · intro x y hx hy hxy
    have hxouter := hvalid x hx
    have hinner := hxouter.2
    rw [testBit_foldAnd, hft] at hinner
    simp [List.all_eq_true, List.mem_range] at hinner
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hb := hinner y hy
      rw [if_pos hlt] at hb
      exact scalar_digit_ne_of_distinct full (digitRow pdigs x) (digitRow pdigs y) lane hf hb
    · have hyouter := hvalid y hy
      have hinnery := hyouter.2
      rw [testBit_foldAnd, hft] at hinnery
      simp [List.all_eq_true, List.mem_range] at hinnery
      have hb := hinnery x hx
      rw [if_pos hgt] at hb
      exact fun heq =>
        scalar_digit_ne_of_distinct full (digitRow pdigs y) (digitRow pdigs x) lane hf hb heq.symm

/-- Lane-local digit map before validity is applied. -/
noncomputable def digitMapAt (pdigs : List (List Nat)) (lane : Nat) (x : Fin 13) : Fin 13 :=
  Fin.ofNat 13 (scalarColor4 (digitRow pdigs x.val) lane)

/-- Lane-local digit map as a finite equivalence. -/
noncomputable def digitEquivAt (full : Nat) (pdigs : List (List Nat)) (lane : Nat)
    (hvalid : laneBit (permDigitsValidPlane full pdigs) lane = true)
    (hf : laneBit full lane = true) : Fin 13 ≃ Fin 13 :=
  Equiv.ofBijective (digitMapAt pdigs lane) (Finite.injective_iff_bijective.mp (by
    intro x z hxz
    have hspec := permDigitsValidPlane_spec full pdigs lane hf hvalid
    have hscalar : scalarColor4 (digitRow pdigs x.val) lane =
        scalarColor4 (digitRow pdigs z.val) lane := by
      have hv := congrArg Fin.val hxz
      simp only [digitMapAt, Fin.val_ofNat] at hv
      rw [Nat.mod_eq_of_lt (hspec.1 x.val x.isLt), Nat.mod_eq_of_lt (hspec.1 z.val z.isLt)] at hv
      exact hv
    by_contra hne
    exact hspec.2 x.val z.val x.isLt z.isLt (fun hv => hne (Fin.ext hv)) hscalar))

/-- Constant 4-bit color planes for a vertex label. -/
def constColor4 (full : Nat) (y : Fin 13) : List Nat :=
  [if y.val.testBit 0 then full else 0,
   if y.val.testBit 1 then full else 0,
   if y.val.testBit 2 then full else 0,
   if y.val.testBit 3 then full else 0]

theorem scalarColor4_lt16 (a : List Nat) (lane : Nat) :
    scalarColor4 a lane < 16 := by
  unfold scalarColor4
  cases h0 : laneBit (planeAt a 0) lane <;>
  cases h1 : laneBit (planeAt a 1) lane <;>
  cases h2 : laneBit (planeAt a 2) lane <;>
  cases h3 : laneBit (planeAt a 3) lane <;>
  simp

theorem eq_of_low16_bits {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h0 : a.testBit 0 = b.testBit 0) (h1 : a.testBit 1 = b.testBit 1)
    (h2 : a.testBit 2 = b.testBit 2) (h3 : a.testBit 3 = b.testBit 3) :
    a = b := by
  interval_cases a <;> interval_cases b <;> simp_all [Nat.testBit]

theorem laneBit_constColor4_0 (full lane : Nat) (hf : laneBit full lane = true) (y : Fin 13) :
    laneBit (planeAt (constColor4 full y) 0) lane = y.val.testBit 0 := by
  have hft : full.testBit lane = true := hf
  cases hy : y.val.testBit 0 <;> simp [constColor4, planeAt, laneBit, hy, hft]

theorem laneBit_constColor4_1 (full lane : Nat) (hf : laneBit full lane = true) (y : Fin 13) :
    laneBit (planeAt (constColor4 full y) 1) lane = y.val.testBit 1 := by
  have hft : full.testBit lane = true := hf
  cases hy : y.val.testBit 1 <;> simp [constColor4, planeAt, laneBit, hy, hft]

theorem laneBit_constColor4_2 (full lane : Nat) (hf : laneBit full lane = true) (y : Fin 13) :
    laneBit (planeAt (constColor4 full y) 2) lane = y.val.testBit 2 := by
  have hft : full.testBit lane = true := hf
  cases hy : y.val.testBit 2 <;> simp [constColor4, planeAt, laneBit, hy, hft]

theorem laneBit_constColor4_3 (full lane : Nat) (hf : laneBit full lane = true) (y : Fin 13) :
    laneBit (planeAt (constColor4 full y) 3) lane = y.val.testBit 3 := by
  have hft : full.testBit lane = true := hf
  cases hy : y.val.testBit 3 <;> simp [constColor4, planeAt, laneBit, hy, hft]

theorem scalarColor4_constColor4 (full lane : Nat) (hf : laneBit full lane = true) (y : Fin 13) :
    scalarColor4 (constColor4 full y) lane = y.val := by
  apply eq_of_low16_bits (scalarColor4_lt16 _ _) (Nat.lt_trans y.isLt (by norm_num))
  · rw [testBit_scalarColor4_0, laneBit_constColor4_0 full lane hf y]
  · rw [testBit_scalarColor4_1, laneBit_constColor4_1 full lane hf y]
  · rw [testBit_scalarColor4_2, laneBit_constColor4_2 full lane hf y]
  · rw [testBit_scalarColor4_3, laneBit_constColor4_3 full lane hf y]

/-- Permutation matrix planes induced by binary digits: cell `(x,y)` is true exactly
where the digit of input vertex `x` equals output label `y`. -/
def digitPermPlanes (full : Nat) (pdigs : List (List Nat)) (x y : Fin 13) : Nat :=
  colorEqPlaneXor full (digitRow pdigs x.val) (constColor4 full y)

theorem digitPermPlanes_correct (full : Nat) (pdigs : List (List Nat)) (lane : Nat)
    (hf : laneBit full lane = true)
    (hvalid : laneBit (permDigitsValidPlane full pdigs) lane = true)
    (x y : Fin 13) :
    (digitPermPlanes full pdigs x y).testBit lane = true ↔
      digitEquivAt full pdigs lane hvalid hf x = y := by
  unfold digitPermPlanes digitEquivAt
  rw [Equiv.ofBijective_apply]
  constructor
  · intro hbit
    have hsc := scalarColor4_eq_of_colorEqXor_true full (digitRow pdigs x.val) (constColor4 full y) lane hf hbit
    rw [scalarColor4_constColor4 full lane hf y] at hsc
    have hs := permDigitsValidPlane_spec full pdigs lane hf hvalid
    apply Fin.ext
    simp only [digitMapAt, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (hs.1 x.val x.isLt)]
    exact hsc
  · intro heq
    have hs := permDigitsValidPlane_spec full pdigs lane hf hvalid
    have hsc : scalarColor4 (digitRow pdigs x.val) lane = y.val := by
      have hv := congrArg Fin.val heq
      simp only [digitMapAt, Fin.val_ofNat] at hv
      rw [Nat.mod_eq_of_lt (hs.1 x.val x.isLt)] at hv
      exact hv
    rw [← scalarColor4_constColor4 full lane hf y] at hsc
    exact colorEqXor_true_of_scalarColor4_eq full _ _ lane hf hsc

/-- Lane-varying binary-digit mux for one input line, in function-plane form.
This is precisely the generic permutation-matrix mux instantiated by digit equality
planes.  If the artifact's `muxRowsPlanes` uses the same OR-of-AND construction, the
semantic permutation transport theorem below applies without any one-hot input. -/
def digitMuxLinePlanes (full : Nat) (pdigs : List (List Nat)) (line : Fin 13 → Nat) :
    Fin 13 → Nat :=
  imageLinePlane line (digitPermPlanes full pdigs)

theorem planeSet_digitMuxLinePlanes_eq (full : Nat) (pdigs : List (List Nat))
    (line : Fin 13 → Nat) (lane : Nat)
    (hf : laneBit full lane = true)
    (hvalid : laneBit (permDigitsValidPlane full pdigs) lane = true) :
    planeSet (digitMuxLinePlanes full pdigs line) lane =
      (planeSet line lane).map (digitEquivAt full pdigs lane hvalid hf).toEmbedding := by
  unfold digitMuxLinePlanes
  exact planeSet_imageLinePlane_eq line (digitPermPlanes full pdigs) lane
    (digitEquivAt full pdigs lane hvalid hf)
    (fun x y => digitPermPlanes_correct full pdigs lane hf hvalid x y)

theorem digitMuxLinePlanes_eq_mappedLines {n : Nat} (full : Nat) (pdigs : List (List Nat))
    (inp : Fin n → Fin 13 → Nat) (i : Fin n) :
    digitMuxLinePlanes full pdigs (inp i) =
      E19ReferenceLaneCoverageBridge.mappedLines inp (digitPermPlanes full pdigs) i := rfl

theorem permPlanesAt_digitPermPlanes (full : Nat) (pdigs : List (List Nat)) (lane : Nat)
    (hf : laneBit full lane = true)
    (hvalid : laneBit (permDigitsValidPlane full pdigs) lane = true) :
    PermPlanesAt (digitPermPlanes full pdigs) lane
      (digitEquivAt full pdigs lane hvalid hf) :=
  fun x y => digitPermPlanes_correct full pdigs lane hf hvalid x y

#print axioms permDigitsValidPlane_spec
#print axioms digitPermPlanes_correct
#print axioms planeSet_digitMuxLinePlanes_eq
#print axioms permPlanesAt_digitPermPlanes

end PermutationDigitReflection
