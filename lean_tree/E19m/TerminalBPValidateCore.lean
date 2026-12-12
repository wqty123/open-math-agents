import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

def laneBit (x lane : Nat) : Bool := x.testBit lane
def bn (full x : Nat) : Nat := full ^^^ x

theorem laneBit_bn (full x lane : Nat) (hf : laneBit full lane = true) :
    laneBit (bn full x) lane = !laneBit x lane := by
  rw [laneBit] at hf
  simp [laneBit, bn, Nat.testBit_xor, hf]

theorem laneBit_land (x y lane : Nat) :
    laneBit (x &&& y) lane = (laneBit x lane && laneBit y lane) := by
  simp [laneBit]

theorem laneBit_lor (x y lane : Nat) :
    laneBit (x ||| y) lane = (laneBit x lane || laneBit y lane) := by
  simp [laneBit]

def bitEqPlane (full x y : Nat) : Nat :=
  (x &&& y) ||| ((bn full x) &&& (bn full y))

theorem laneBit_bitEqPlane (full x y lane : Nat) (hf : laneBit full lane = true) :
    laneBit (bitEqPlane full x y) lane = decide (laneBit x lane = laneBit y lane) := by
  simp [bitEqPlane, laneBit_lor, laneBit_land, laneBit_bn full x lane hf, laneBit_bn full y lane hf]
  cases hx : laneBit x lane <;> cases hy : laneBit y lane <;> simp

def planeAt (a : List Nat) (i : Nat) : Nat :=
  (a[i]?).getD 0

def colorEqPlane4 (full : Nat) (a b : List Nat) : Nat :=
  bitEqPlane full (planeAt a 0) (planeAt b 0) &&&
    (bitEqPlane full (planeAt a 1) (planeAt b 1) &&&
      (bitEqPlane full (planeAt a 2) (planeAt b 2) &&&
        bitEqPlane full (planeAt a 3) (planeAt b 3)))

def scalarColor4 (a : List Nat) (lane : Nat) : Nat :=
  (if laneBit (planeAt a 0) lane then 1 else 0) +
  2*(if laneBit (planeAt a 1) lane then 1 else 0) +
  4*(if laneBit (planeAt a 2) lane then 1 else 0) +
  8*(if laneBit (planeAt a 3) lane then 1 else 0)

theorem scalarColor4_eq_of_colorEq_true (full : Nat) (a b : List Nat) (lane : Nat)
    (hf : laneBit full lane = true)
    (h : laneBit (colorEqPlane4 full a b) lane = true) :
    scalarColor4 a lane = scalarColor4 b lane := by
  unfold colorEqPlane4 at h
  rw [laneBit_land, laneBit_land, laneBit_land] at h
  simp [Bool.and_eq_true] at h
  rcases h with ⟨h0,h1,h2,h3⟩
  have e0 := laneBit_bitEqPlane full (planeAt a 0) (planeAt b 0) lane hf
  have e1 := laneBit_bitEqPlane full (planeAt a 1) (planeAt b 1) lane hf
  have e2 := laneBit_bitEqPlane full (planeAt a 2) (planeAt b 2) lane hf
  have e3 := laneBit_bitEqPlane full (planeAt a 3) (planeAt b 3) lane hf
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  simp at h0 h1 h2 h3
  simp [scalarColor4, h0, h1, h2, h3]

def orl (xs : List Nat) : Nat := xs.foldl (fun a x => a ||| x) 0

theorem laneBit_foldl_or (xs : List Nat) (init lane : Nat) :
    laneBit (xs.foldl (fun a x => a ||| x) init) lane =
      xs.foldl (fun a x => a || laneBit x lane) (laneBit init lane) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp [List.foldl_cons, laneBit_lor, ih]

theorem laneBit_orl (xs : List Nat) (lane : Nat) :
    laneBit (orl xs) lane = xs.foldl (fun a x => a || laneBit x lane) false := by
  rw [orl, laneBit_foldl_or]
  simp [laneBit]

theorem laneBit_eq_zero_false (lane : Nat) : laneBit 0 lane = false := by
  simp [laneBit]

theorem bool_foldl_or_eq_false (xs : List Nat) (acc : Bool) (lane : Nat)
    (h : xs.foldl (fun a x => a || laneBit x lane) acc = false) :
    acc = false ∧ ∀ x ∈ xs, laneBit x lane = false := by
  induction xs generalizing acc with
  | nil => simp at h; exact ⟨h, fun x hx => by simp at hx⟩
  | cons y ys ih =>
      simp [List.foldl_cons] at h
      have hstart : (acc || laneBit y lane) = false ∧ ∀ x ∈ ys, laneBit x lane = false := ih (acc || laneBit y lane) h
      have hay : acc = false ∧ laneBit y lane = false :=
        (Bool.or_eq_false_iff.mp hstart.1)
      exact ⟨hay.1, fun x hx => by
        simp at hx
        rcases hx with rfl | hx
        · exact hay.2
        · exact hstart.2 x hx⟩

theorem laneBit_eq_false_of_mem_of_orl_zero {xs : List Nat} {x lane : Nat}
    (hx : x ∈ xs) (h : orl xs = 0) : laneBit x lane = false := by
  have hz : laneBit (orl xs) lane = false := by
    rw [h]
    simp [laneBit]
  rw [laneBit_orl xs lane] at hz
  have z := bool_foldl_or_eq_false xs false lane hz
  exact z.2 x hx

def rowHit (a b : List Nat) : Nat :=
  orl (a.zipWith (fun x y => x &&& y) b)

theorem not_both_of_rowHit_zero {a b : List Nat} {v av bv lane : Nat}
    (h : rowHit a b = 0)
    (ha : a[v]? = some av) (hb : b[v]? = some bv)
    (hta : laneBit av lane = true) (htb : laneBit bv lane = true) : False := by
  have hzipt : (a.zipWith (fun x y => x &&& y) b)[v]? = some (av &&& bv) := by
    rw [List.getElem?_zipWith, ha, hb]
  have hmem : (av &&& bv) ∈ a.zipWith (fun x y => x &&& y) b :=
    List.mem_of_getElem? hzipt
  have hf := laneBit_eq_false_of_mem_of_orl_zero (lane:=lane) hmem h
  rw [laneBit_land] at hf
  rw [hta, htb] at hf
  simp at hf

theorem foldl_or_lane_false {xs : List Nat} {f : Nat → Nat} {init lane : Nat}
    (h : laneBit (xs.foldl (fun a x => a ||| f x) init) lane = false) :
    laneBit init lane = false ∧ ∀ x ∈ xs, laneBit (f x) lane = false := by
  induction xs generalizing init with
  | nil =>
      simp at h
      exact ⟨h, fun x hx => by simp at hx⟩
  | cons y ys ih =>
      simp [List.foldl_cons] at h
      have hrec := ih h
      have hstart : (laneBit init lane || laneBit (f y) lane) = false := by
        have := hrec.1
        rw [laneBit_lor] at this
        exact this
      have hz := Bool.or_eq_false_iff.mp hstart
      exact ⟨hz.1, fun x hx => by
        simp at hx
        rcases hx with rfl | hx
        · exact hz.2
        · exact hrec.2 x hx⟩

theorem exists_mem_lane_true_of_foldl_or {xs : List Nat} {f : Nat → Nat} {init lane : Nat}
    (hinit : laneBit init lane = false)
    (h : laneBit (xs.foldl (fun a x => a ||| f x) init) lane = true) :
    ∃ x ∈ xs, laneBit (f x) lane = true := by
  induction xs generalizing init with
  | nil =>
      simp [hinit] at h
  | cons y ys ih =>
      simp [List.foldl_cons] at h
      by_cases hy : laneBit (f y) lane = true
      · exact ⟨y, by simp, hy⟩
      · have hyf : laneBit (f y) lane = false :=
          Bool.eq_false_iff.mpr hy
        have hinit2 : laneBit (init ||| f y) lane = false := by
          rw [laneBit_lor, hinit, hyf]
          simp
        have hres := ih hinit2 h
        rcases hres with ⟨x,hx,hxt⟩
        exact ⟨x, by simp [hx], hxt⟩

def badColorPlane4 (cb : List Nat) : Nat :=
  planeAt cb 3 &&& planeAt cb 2 &&& (planeAt cb 1 ||| planeAt cb 0)

theorem scalarColor4_lt_13_of_badColor_false {cb : List Nat} {lane : Nat}
    (h : laneBit (badColorPlane4 cb) lane = false) :
    scalarColor4 cb lane < 13 := by
  unfold badColorPlane4 at h
  rw [laneBit_land, laneBit_land, laneBit_lor] at h
  cases h0 : laneBit (planeAt cb 0) lane <;>
  cases h1 : laneBit (planeAt cb 1) lane <;>
  cases h2 : laneBit (planeAt cb 2) lane <;>
  cases h3 : laneBit (planeAt cb 3) lane <;>
  simp [scalarColor4, h0, h1, h2, h3] at h ⊢ <;> omega

def colorEqPlaneXor (full : Nat) (a b : List Nat) : Nat :=
  bn full ((planeAt a 0 ^^^ planeAt b 0) |||
    ((planeAt a 1 ^^^ planeAt b 1) |||
      ((planeAt a 2 ^^^ planeAt b 2) |||
        (planeAt a 3 ^^^ planeAt b 3))))

theorem laneBit_xor_false_eq (x y lane : Nat)
    (h : laneBit (x ^^^ y) lane = false) :
    laneBit x lane = laneBit y lane := by
  unfold laneBit at h ⊢
  simp [Nat.testBit_xor] at h
  cases hx : x.testBit lane <;> cases hy : y.testBit lane <;> simp [hx, hy] at h ⊢

theorem scalarColor4_eq_of_colorEqXor_true (full : Nat) (a b : List Nat) (lane : Nat)
    (hf : laneBit full lane = true)
    (h : laneBit (colorEqPlaneXor full a b) lane = true) :
    scalarColor4 a lane = scalarColor4 b lane := by
  unfold colorEqPlaneXor at h
  rw [laneBit_bn _ _ lane hf] at h
  simp at h
  rw [laneBit_lor, laneBit_lor, laneBit_lor] at h
  simp [Bool.or_eq_false_iff] at h
  rcases h with ⟨h0,h1,h2,h3⟩
  have e0 := laneBit_xor_false_eq _ _ _ h0
  have e1 := laneBit_xor_false_eq _ _ _ h1
  have e2 := laneBit_xor_false_eq _ _ _ h2
  have e3 := laneBit_xor_false_eq _ _ _ h3
  simp [scalarColor4, e0, e1, e2, e3]

theorem foldl_or_lane_true_of_init {xs : List Nat} {f : Nat → Nat} {init lane : Nat}
    (hinit : laneBit init lane = true) :
    laneBit (xs.foldl (fun a x => a ||| f x) init) lane = true := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
      simp [List.foldl_cons]
      apply ih
      rw [laneBit_lor, hinit]
      simp

theorem foldl_or_lane_true_of_mem {xs : List Nat} {f : Nat → Nat} {init lane x : Nat}
    (hx : x ∈ xs) (ht : laneBit (f x) lane = true) :
    laneBit (xs.foldl (fun a x => a ||| f x) init) lane = true := by
  induction xs generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
      simp at hx
      simp [List.foldl_cons]
      rcases hx with rfl | hx
      · apply foldl_or_lane_true_of_init
        rw [laneBit_lor, ht]
        simp
      · exact ih hx

theorem laneBit_orl_true_of_mem {xs : List Nat} {x lane : Nat}
    (hx : x ∈ xs) (ht : laneBit x lane = true) : laneBit (orl xs) lane = true := by
  rw [orl]
  exact foldl_or_lane_true_of_mem (f:=fun x=>x) (init:=0) hx ht

theorem rowHit_true_of_both {a b : List Nat} {v av bv lane : Nat}
    (ha : a[v]? = some av) (hb : b[v]? = some bv)
    (hta : laneBit av lane = true) (htb : laneBit bv lane = true) :
    laneBit (rowHit a b) lane = true := by
  have hzipt : (a.zipWith (fun x y => x &&& y) b)[v]? = some (av &&& bv) := by
    rw [List.getElem?_zipWith, ha, hb]
  have hmem : (av &&& bv) ∈ a.zipWith (fun x y => x &&& y) b :=
    List.mem_of_getElem? hzipt
  apply laneBit_orl_true_of_mem hmem
  rw [laneBit_land, hta, htb]
  simp

section ColorComplete

theorem testBit_scalarColor4_0 (a : List Nat) (lane : Nat) :
    (scalarColor4 a lane).testBit 0 = laneBit (planeAt a 0) lane := by
  cases h0 : laneBit (planeAt a 0) lane <;>
  cases h1 : laneBit (planeAt a 1) lane <;>
  cases h2 : laneBit (planeAt a 2) lane <;>
  cases h3 : laneBit (planeAt a 3) lane <;>
  simp [scalarColor4, h0,h1,h2,h3, Nat.testBit]

theorem testBit_scalarColor4_1 (a : List Nat) (lane : Nat) :
    (scalarColor4 a lane).testBit 1 = laneBit (planeAt a 1) lane := by
  cases h0 : laneBit (planeAt a 0) lane <;>
  cases h1 : laneBit (planeAt a 1) lane <;>
  cases h2 : laneBit (planeAt a 2) lane <;>
  cases h3 : laneBit (planeAt a 3) lane <;>
  simp [scalarColor4, h0,h1,h2,h3, Nat.testBit]

theorem testBit_scalarColor4_2 (a : List Nat) (lane : Nat) :
    (scalarColor4 a lane).testBit 2 = laneBit (planeAt a 2) lane := by
  cases h0 : laneBit (planeAt a 0) lane <;>
  cases h1 : laneBit (planeAt a 1) lane <;>
  cases h2 : laneBit (planeAt a 2) lane <;>
  cases h3 : laneBit (planeAt a 3) lane <;>
  simp [scalarColor4, h0,h1,h2,h3, Nat.testBit]

theorem testBit_scalarColor4_3 (a : List Nat) (lane : Nat) :
    (scalarColor4 a lane).testBit 3 = laneBit (planeAt a 3) lane := by
  cases h0 : laneBit (planeAt a 0) lane <;>
  cases h1 : laneBit (planeAt a 1) lane <;>
  cases h2 : laneBit (planeAt a 2) lane <;>
  cases h3 : laneBit (planeAt a 3) lane <;>
  simp [scalarColor4, h0,h1,h2,h3, Nat.testBit]

theorem laneBit_xor_false_of_eq {x y lane : Nat}
    (h : laneBit x lane = laneBit y lane) :
    laneBit (x ^^^ y) lane = false := by
  unfold laneBit at h ⊢
  simp [Nat.testBit_xor, h]

theorem colorEqXor_true_of_scalarColor4_eq (full : Nat) (a b : List Nat) (lane : Nat)
    (hf : laneBit full lane = true)
    (h : scalarColor4 a lane = scalarColor4 b lane) :
    laneBit (colorEqPlaneXor full a b) lane = true := by
  have hb0 : laneBit (planeAt a 0) lane = laneBit (planeAt b 0) lane := by
    have ht := congrArg (fun n => n.testBit 0) h
    rwa [testBit_scalarColor4_0, testBit_scalarColor4_0] at ht
  have hb1 : laneBit (planeAt a 1) lane = laneBit (planeAt b 1) lane := by
    have ht := congrArg (fun n => n.testBit 1) h
    rwa [testBit_scalarColor4_1, testBit_scalarColor4_1] at ht
  have hb2 : laneBit (planeAt a 2) lane = laneBit (planeAt b 2) lane := by
    have ht := congrArg (fun n => n.testBit 2) h
    rwa [testBit_scalarColor4_2, testBit_scalarColor4_2] at ht
  have hb3 : laneBit (planeAt a 3) lane = laneBit (planeAt b 3) lane := by
    have ht := congrArg (fun n => n.testBit 3) h
    rwa [testBit_scalarColor4_3, testBit_scalarColor4_3] at ht
  have x0 := laneBit_xor_false_of_eq hb0
  have x1 := laneBit_xor_false_of_eq hb1
  have x2 := laneBit_xor_false_of_eq hb2
  have x3 := laneBit_xor_false_of_eq hb3
  unfold colorEqPlaneXor
  rw [laneBit_bn _ _ lane hf]
  rw [laneBit_lor, laneBit_lor, laneBit_lor, x0, x1, x2, x3]
  simp

end ColorComplete


namespace TerminalBP

def pairIndicesX (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range' (i+1) (n-i-1)).map fun j => (i,j)

def foldOr (xs : List Nat) (f : Nat → Nat) : Nat :=
  xs.foldl (fun a x => a ||| f x) 0

def sharesVertex (a b : Nat × Nat) : Bool :=
  decide (a.1 = b.1) || decide (a.1 = b.2) || decide (a.2 = b.1) || decide (a.2 = b.2)

def rowAt (rows : List (List Nat)) (i : Nat) : List Nat := rows.getD i []
def colorAtPlane (colors : List (List Nat)) (s : Nat) : List Nat := colors.getD s []

def pairCoveredAt (rows : List (List Nat)) (pairs : List (Nat × Nat)) (p : Nat) : Nat :=
  let ij := pairs.getD p (0,0)
  foldOr (List.range 11) fun i =>
    (planeAt (rowAt rows i) ij.1) &&& (planeAt (rowAt rows i) ij.2)

def pairActivePlane (full : Nat) (rows : List (List Nat)) (pairs : List (Nat × Nat)) (p : Nat) : Nat :=
  bn full (pairCoveredAt rows pairs p)

def llTerm (full : Nat) (rows colors : List (List Nat)) (i j : Nat) : Nat :=
  rowHit (rowAt rows i) (rowAt rows j) &&&
    colorEqPlaneXor full (colorAtPlane colors i) (colorAtPlane colors j)

def lpTerm (full : Nat) (rows colors : List (List Nat)) (pairs : List (Nat × Nat)) (i p : Nat) : Nat :=
  let ij := pairs.getD p (0,0)
  let row := rowAt rows i
  (pairActivePlane full rows pairs p &&&
    ((planeAt row ij.1) ||| (planeAt row ij.2))) &&&
    colorEqPlaneXor full (colorAtPlane colors i) (colorAtPlane colors (11+p))

def ppTerm (full : Nat) (rows colors : List (List Nat)) (pairs : List (Nat × Nat)) (i j : Nat) : Nat :=
  if sharesVertex (pairs.getD i (0,0)) (pairs.getD j (0,0)) then
    (pairActivePlane full rows pairs i &&& pairActivePlane full rows pairs j) &&&
      colorEqPlaneXor full (colorAtPlane colors (11+i)) (colorAtPlane colors (11+j))
  else 0

def badLargePlane (rows colors : List (List Nat)) (i : Nat) : Nat :=
  (orl (rowAt rows i)) &&& badColorPlane4 (colorAtPlane colors i)

def badPairPlane (full : Nat) (rows colors : List (List Nat)) (pairs : List (Nat × Nat)) (p : Nat) : Nat :=
  pairActivePlane full rows pairs p &&& badColorPlane4 (colorAtPlane colors (11+p))

def llPlane (full : Nat) (rows colors : List (List Nat)) : Nat :=
  foldOr (List.range 11) fun i =>
    foldOr (List.range i) fun j => llTerm full rows colors i j

def lpPlane (full : Nat) (rows colors : List (List Nat)) (pairs : List (Nat × Nat)) : Nat :=
  foldOr (List.range 11) fun i =>
    foldOr (List.range 78) fun p => lpTerm full rows colors pairs i p

def ppPlane (full : Nat) (rows colors : List (List Nat)) (pairs : List (Nat × Nat)) : Nat :=
  foldOr (List.range 78) fun i =>
    foldOr (List.range i) fun j => ppTerm full rows colors pairs i j

def badLargePlanes (rows colors : List (List Nat)) : Nat :=
  foldOr (List.range 11) fun i => badLargePlane rows colors i

def badPairPlanes (full : Nat) (rows colors : List (List Nat)) (pairs : List (Nat × Nat)) : Nat :=
  foldOr (List.range 78) fun p => badPairPlane full rows colors pairs p

def conflictPlanes (full : Nat) (rows colors : List (List Nat)) (pairs : List (Nat × Nat)) : List Nat :=
  [llPlane full rows colors,
   lpPlane full rows colors pairs,
   ppPlane full rows colors pairs,
   badLargePlanes rows colors,
   badPairPlanes full rows colors pairs]

def valid89pair (full : Nat) (rows colors : List (List Nat)) : Bool :=
  let pairs := pairIndicesX 13
  decide (orl (conflictPlanes full rows colors pairs) = 0)


section Soundness

theorem valid_conflict_zero {full : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true) :
    orl (conflictPlanes full rows colors (pairIndicesX 13)) = 0 := by
  unfold valid89pair at h
  exact of_decide_eq_true h

theorem component_lane_false_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true)
    {x : Nat} (hx : x ∈ conflictPlanes full rows colors (pairIndicesX 13)) :
    laneBit x lane = false := by
  exact laneBit_eq_false_of_mem_of_orl_zero hx (valid_conflict_zero h)

theorem llTerm_lane_false_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true)
    {i j : Nat} (hji : j < i) (hi : i < 11) :
    laneBit (llTerm full rows colors i j) lane = false := by
  have hc : laneBit (llPlane full rows colors) lane = false := by
    apply component_lane_false_of_valid h
    simp [conflictPlanes]
  unfold llPlane foldOr at hc
  have ho := foldl_or_lane_false (f:=fun i =>
      (List.range i).foldl (fun acc2 j => acc2 ||| llTerm full rows colors i j) 0) hc
  have hiin : i ∈ List.range 11 := List.mem_range.mpr hi
  have hinner := ho.2 i hiin
  have hi2 := foldl_or_lane_false (f:=fun j => llTerm full rows colors i j) hinner
  have hjin : j ∈ List.range i := List.mem_range.mpr hji
  exact hi2.2 j hjin


theorem large_large_colors_ne_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true) (hf : laneBit full lane = true)
    {i j v av bv : Nat} (hji : j < i) (hi : i < 11)
    (ha : (rowAt rows i)[v]? = some av) (hb : (rowAt rows j)[v]? = some bv)
    (hta : laneBit av lane = true) (htb : laneBit bv lane = true) :
    scalarColor4 (colorAtPlane colors i) lane ≠ scalarColor4 (colorAtPlane colors j) lane := by
  intro heq
  have hconf := llTerm_lane_false_of_valid (lane:=lane) h hji hi
  have hrow : laneBit (rowHit (rowAt rows i) (rowAt rows j)) lane = true :=
    rowHit_true_of_both ha hb hta htb
  have hcolor : laneBit (colorEqPlaneXor full (colorAtPlane colors i) (colorAtPlane colors j)) lane = true :=
    colorEqXor_true_of_scalarColor4_eq full _ _ lane hf heq
  unfold llTerm at hconf
  rw [laneBit_land, hrow, hcolor] at hconf
  simp at hconf


theorem lpTerm_lane_false_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true)
    {i p : Nat} (hi : i < 11) (hp : p < 78) :
    laneBit (lpTerm full rows colors (pairIndicesX 13) i p) lane = false := by
  have hc : laneBit (lpPlane full rows colors (pairIndicesX 13)) lane = false := by
    apply component_lane_false_of_valid h
    simp [conflictPlanes]
  unfold lpPlane foldOr at hc
  have ho := foldl_or_lane_false (f:=fun i =>
      (List.range 78).foldl (fun acc2 p => acc2 ||| lpTerm full rows colors (pairIndicesX 13) i p) 0) hc
  have hiin : i ∈ List.range 11 := List.mem_range.mpr hi
  have hinner := ho.2 i hiin
  have hi2 := foldl_or_lane_false (f:=fun p => lpTerm full rows colors (pairIndicesX 13) i p) hinner
  have hpin : p ∈ List.range 78 := List.mem_range.mpr hp
  exact hi2.2 p hpin

theorem large_pair_colors_ne_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true) (hf : laneBit full lane = true)
    {i p e av : Nat} (hi : i < 11) (hp : p < 78)
    (hactive : laneBit (pairActivePlane full rows (pairIndicesX 13) p) lane = true)
    (heqendpoint : e = ((pairIndicesX 13).getD p (0,0)).1 ∨ e = ((pairIndicesX 13).getD p (0,0)).2)
    (ha : (rowAt rows i)[e]? = some av)
    (hta : laneBit av lane = true) :
    scalarColor4 (colorAtPlane colors i) lane ≠ scalarColor4 (colorAtPlane colors (11+p)) lane := by
  intro heq
  have hconf := lpTerm_lane_false_of_valid (lane:=lane) h hi hp
  have hcolor : laneBit (colorEqPlaneXor full (colorAtPlane colors i) (colorAtPlane colors (11+p))) lane = true :=
    colorEqXor_true_of_scalarColor4_eq full _ _ lane hf heq
  let ij := (pairIndicesX 13).getD p (0,0)
  have hbitendpoint : laneBit (planeAt (rowAt rows i) ij.1 ||| planeAt (rowAt rows i) ij.2) lane = true := by
    rw [laneBit_lor]
    rcases heqendpoint with rfl | rfl
    · have hb : laneBit (planeAt (rowAt rows i) ij.1) lane = true := by
        rw [planeAt, ha]
        exact hta
      rw [hb]; simp
    · have hb : laneBit (planeAt (rowAt rows i) ij.2) lane = true := by
        rw [planeAt, ha]
        exact hta
      rw [hb]; simp
  have hinter : laneBit (pairActivePlane full rows (pairIndicesX 13) p &&&
      (planeAt (rowAt rows i) ij.1 ||| planeAt (rowAt rows i) ij.2)) lane = true := by
    rw [laneBit_land, hactive, hbitendpoint]; simp
  unfold lpTerm at hconf
  simp only [ij] at hconf
  rw [laneBit_land, hinter, hcolor] at hconf
  simp at hconf


theorem ppTerm_lane_false_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true)
    {i j : Nat} (hji : j < i) (hi : i < 78) :
    laneBit (ppTerm full rows colors (pairIndicesX 13) i j) lane = false := by
  have hc : laneBit (ppPlane full rows colors (pairIndicesX 13)) lane = false := by
    apply component_lane_false_of_valid h
    simp [conflictPlanes]
  unfold ppPlane foldOr at hc
  have ho := foldl_or_lane_false (f:=fun i =>
      (List.range i).foldl (fun acc2 j => acc2 ||| ppTerm full rows colors (pairIndicesX 13) i j) 0) hc
  have hiin : i ∈ List.range 78 := List.mem_range.mpr hi
  have hinner := ho.2 i hiin
  have hi2 := foldl_or_lane_false (f:=fun j => ppTerm full rows colors (pairIndicesX 13) i j) hinner
  have hjin : j ∈ List.range i := List.mem_range.mpr hji
  exact hi2.2 j hjin

theorem pair_pair_colors_ne_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true) (hf : laneBit full lane = true)
    {i j : Nat} (hji : j < i) (hi : i < 78)
    (hshare : sharesVertex ((pairIndicesX 13).getD i (0,0)) ((pairIndicesX 13).getD j (0,0)) = true)
    (hactivei : laneBit (pairActivePlane full rows (pairIndicesX 13) i) lane = true)
    (hactivej : laneBit (pairActivePlane full rows (pairIndicesX 13) j) lane = true) :
    scalarColor4 (colorAtPlane colors (11+i)) lane ≠ scalarColor4 (colorAtPlane colors (11+j)) lane := by
  intro heq
  have hconf := ppTerm_lane_false_of_valid (lane:=lane) h hji hi
  have hcolor : laneBit (colorEqPlaneXor full (colorAtPlane colors (11+i)) (colorAtPlane colors (11+j))) lane = true :=
    colorEqXor_true_of_scalarColor4_eq full _ _ lane hf heq
  have hinter : laneBit (pairActivePlane full rows (pairIndicesX 13) i &&&
      pairActivePlane full rows (pairIndicesX 13) j) lane = true := by
    rw [laneBit_land, hactivei, hactivej]; simp
  unfold ppTerm at hconf
  rw [if_pos hshare, laneBit_land, hinter, hcolor] at hconf
  simp at hconf


theorem rowOr_true_of_vertex {row : List Nat} {v av lane : Nat}
    (ha : row[v]? = some av) (hta : laneBit av lane = true) :
    laneBit (orl row) lane = true := by
  exact laneBit_orl_true_of_mem (List.mem_of_getElem? ha) hta

theorem badLarge_lane_false_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true)
    {i : Nat} (hi : i < 11) :
    laneBit (badLargePlane rows colors i) lane = false := by
  have hc : laneBit (badLargePlanes rows colors) lane = false := by
    apply component_lane_false_of_valid h
    simp [conflictPlanes]
  unfold badLargePlanes foldOr at hc
  have ho := foldl_or_lane_false (f:=fun i => badLargePlane rows colors i) hc
  have hiin : i ∈ List.range 11 := List.mem_range.mpr hi
  exact ho.2 i hiin

theorem badPair_lane_false_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true)
    {p : Nat} (hp : p < 78) :
    laneBit (badPairPlane full rows colors (pairIndicesX 13) p) lane = false := by
  have hc : laneBit (badPairPlanes full rows colors (pairIndicesX 13)) lane = false := by
    apply component_lane_false_of_valid h
    simp [conflictPlanes]
  unfold badPairPlanes foldOr at hc
  have ho := foldl_or_lane_false (f:=fun p => badPairPlane full rows colors (pairIndicesX 13) p) hc
  have hpin : p ∈ List.range 78 := List.mem_range.mpr hp
  exact ho.2 p hpin

theorem large_color_lt13_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true)
    {i v av : Nat} (hi : i < 11)
    (ha : (rowAt rows i)[v]? = some av) (hta : laneBit av lane = true) :
    scalarColor4 (colorAtPlane colors i) lane < 13 := by
  have hb := badLarge_lane_false_of_valid (lane:=lane) h hi
  have hrow := rowOr_true_of_vertex ha hta
  unfold badLargePlane at hb
  rw [laneBit_land, hrow] at hb
  simp at hb
  exact scalarColor4_lt_13_of_badColor_false hb

theorem pair_color_lt13_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    (h : valid89pair full rows colors = true)
    {p : Nat} (hp : p < 78)
    (hactive : laneBit (pairActivePlane full rows (pairIndicesX 13) p) lane = true) :
    scalarColor4 (colorAtPlane colors (11+p)) lane < 13 := by
  have hb := badPair_lane_false_of_valid (lane:=lane) h hp
  unfold badPairPlane at hb
  rw [laneBit_land, hactive] at hb
  simp at hb
  exact scalarColor4_lt_13_of_badColor_false hb


theorem pairActive_true_iff_uncovered {full lane p : Nat} {rows : List (List Nat)}
    (hf : laneBit full lane = true) :
    laneBit (pairActivePlane full rows (pairIndicesX 13) p) lane = true ↔
      ∀ i < 11, ¬(
        laneBit (planeAt (rowAt rows i) (((pairIndicesX 13).getD p (0,0)).1)) lane = true ∧
        laneBit (planeAt (rowAt rows i) (((pairIndicesX 13).getD p (0,0)).2)) lane = true) := by
  let pairs := pairIndicesX 13
  let ij := pairs.getD p (0,0)
  unfold pairActivePlane pairCoveredAt foldOr
  rw [laneBit_bn _ _ lane hf]
  constructor
  · intro ha i hi hboth
    simp at ha
    have hinv := foldl_or_lane_false (f:=fun i =>
      planeAt (rowAt rows i) ij.1 &&& planeAt (rowAt rows i) ij.2) ha
    have hiin : i ∈ List.range 11 := List.mem_range.mpr hi
    have ht := hinv.2 i hiin
    rw [laneBit_land, hboth.1, hboth.2] at ht
    simp at ht
  · intro hnc
    by_cases hcov : laneBit ((List.range 11).foldl (fun a i =>
      a ||| (planeAt (rowAt rows i) ij.1 &&& planeAt (rowAt rows i) ij.2)) 0) lane = true
    · have hinit : laneBit 0 lane = false := by simp [laneBit]
      have hex := exists_mem_lane_true_of_foldl_or (f:=fun i =>
        planeAt (rowAt rows i) ij.1 &&& planeAt (rowAt rows i) ij.2) hinit hcov
      rcases hex with ⟨i,hi,ht⟩
      have hi11 : i < 11 := List.mem_range.mp hi
      rw [laneBit_land] at ht
      have hboth : laneBit (planeAt (rowAt rows i) ij.1) lane = true ∧
          laneBit (planeAt (rowAt rows i) ij.2) lane = true := by
        simp [Bool.and_eq_true] at ht
        exact ht
      exact False.elim ((hnc i hi11) hboth)
    · have hfal : laneBit ((List.range 11).foldl (fun a i =>
        a ||| (planeAt (rowAt rows i) ij.1 &&& planeAt (rowAt rows i) ij.2)) 0) lane = false :=
        Bool.eq_false_iff.mpr hcov
      rw [hfal]
      simp

end Soundness

end TerminalBP


#print axioms TerminalBP.large_large_colors_ne_of_valid
#print axioms TerminalBP.large_pair_colors_ne_of_valid
#print axioms TerminalBP.pair_pair_colors_ne_of_valid
#print axioms TerminalBP.pairActive_true_iff_uncovered
