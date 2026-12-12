import Mathlib

namespace E19TerminalColoringBridge

def eligibleLike (F : Finset (Finset (Fin 13))) (A : Finset (Fin 13)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

def TerminalCertificateColoring (F : Finset (Finset (Fin 13))) : Prop :=
  ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
    eligibleLike F A → eligibleLike F B → A ≠ B →
    (A ∩ B).Nonempty → c A ≠ c B

end E19TerminalColoringBridge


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
  simp [scalarColor4, h0, h1, h2, h3] at h ⊢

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
  simp only at hconf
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




namespace TerminalObjectColor

open TerminalBP E19TerminalColoringBridge

/-- Lane-local decoded row set from fixed terminal row planes. -/
def rowSetAt (rows : List (List Nat)) (i lane : Nat) : Finset (Fin 13) :=
  Finset.univ.filter fun x => laneBit (planeAt (rowAt rows i) x.val) lane

/-- Pair endpoint set decoded from its two-bit mask. -/
def pairSet13 (ij : Nat × Nat) : Finset (Fin 13) :=
  Finset.univ.filter fun x => ((1 <<< ij.1) ||| (1 <<< ij.2)).testBit x.val

/-- First fixed11 row slot whose lane-local row set is `A`; 11 if absent. -/
def rowIdxOf (rows : List (List Nat)) (lane : Nat) (A : Finset (Fin 13)) : Nat :=
  (List.range 11).findIdx fun i => decide (rowSetAt rows i lane = A)

/-- First lex pair slot whose endpoint set is `A`; 78 if absent. -/
def pairIdxOf (A : Finset (Fin 13)) : Nat :=
  (List.range 78).findIdx fun p =>
    decide (pairSet13 ((pairIndicesX 13).getD p (0,0)) = A)

/-- Endpoint-direct object color extracted from fixed89 planes at one lane.
Large rows use slots `0..10`; card-2 objects use lex-pair slots `11..88`. -/
def objectColorAt (rows colors : List (List Nat)) (lane : Nat) (A : Finset (Fin 13)) : Nat :=
  if A.card = 2 then
    scalarColor4 (colorAtPlane colors (11 + pairIdxOf A)) lane
  else
    scalarColor4 (colorAtPlane colors (rowIdxOf rows lane A)) lane


theorem mem_pairIndicesX13 (ij : Nat × Nat) :
    ij ∈ pairIndicesX 13 ↔ ij.1 < ij.2 ∧ ij.2 < 13 := by
  unfold pairIndicesX
  simp [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, hEq⟩
    cases hEq
    omega
  · intro h
    refine ⟨ij.1, ?_, ij.2, ?_, rfl⟩
    · omega
    · omega

theorem shift1_eq_pow (v : Nat) : (1 <<< v) = 2^v := by
  rw [Nat.shiftLeft_eq]
  simp

theorem pairSet13_eq_pair (u v : Nat) (huv : u < v) (hv : v < 13) :
    pairSet13 (u,v) = {⟨u, by omega⟩, ⟨v,hv⟩} := by
  ext x
  unfold pairSet13
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [shift1_eq_pow, shift1_eq_pow, Nat.testBit_lor, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp
  constructor
  · intro h
    rcases h with h|h
    · left
      ext
      exact h.symm
    · right
      ext
      exact h.symm
  · intro h
    rcases h with h|h
    · left
      exact (congrArg Fin.val h).symm
    · right
      exact (congrArg Fin.val h).symm

theorem pairSet13_eq_pair_fin (u v : Fin 13) (huv : u.val < v.val) :
    pairSet13 (u.val,v.val) = {u,v} := by
  have h := pairSet13_eq_pair u.val v.val huv v.isLt
  simpa using h

theorem exists_pairSlot_of_mem_pairIndices {ij : Nat × Nat}
    (hij : ij ∈ pairIndicesX 13) :
    ∃ p < 78, pairSet13 ((pairIndicesX 13).getD p (0,0)) = pairSet13 ij := by
  rw [List.mem_iff_getElem] at hij
  rcases hij with ⟨p,hp,hpij⟩
  have hp78 : p < 78 := by
    have hlen : (pairIndicesX 13).length = 78 := by decide +kernel
    omega
  refine ⟨p,hp78,?_⟩
  rw [List.getD_eq_getElem _ _ (by simpa [(by decide +kernel : (pairIndicesX 13).length = 78)] using hp78)]
  rw [hpij]


theorem exists_pairSlot_of_card2 (A : Finset (Fin 13)) (hcard : A.card = 2) :
    ∃ p < 78, pairSet13 ((pairIndicesX 13).getD p (0,0)) = A := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
  by_cases hlt : a.val < b.val
  · have hmem : (a.val,b.val) ∈ pairIndicesX 13 :=
      (mem_pairIndicesX13 (a.val,b.val)).mpr ⟨hlt,b.isLt⟩
    rcases exists_pairSlot_of_mem_pairIndices hmem with ⟨p,hp,hpeq⟩
    refine ⟨p,hp,?_⟩
    rw [hpeq, pairSet13_eq_pair_fin a b hlt]
  · have hneval : a.val ≠ b.val := by
      intro hv
      apply hab
      ext
      exact hv
    have hlt2 : b.val < a.val := by omega
    have hmem : (b.val,a.val) ∈ pairIndicesX 13 :=
      (mem_pairIndicesX13 (b.val,a.val)).mpr ⟨hlt2,a.isLt⟩
    rcases exists_pairSlot_of_mem_pairIndices hmem with ⟨p,hp,hpeq⟩
    refine ⟨p,hp,?_⟩
    rw [hpeq, pairSet13_eq_pair_fin b a hlt2, Finset.pair_comm]

theorem pairIdxOf_spec_of_card2 (A : Finset (Fin 13)) (hcard : A.card = 2) :
    pairIdxOf A < 78 ∧
      pairSet13 ((pairIndicesX 13).getD (pairIdxOf A) (0,0)) = A := by
  unfold pairIdxOf
  have hex : ∃ p ∈ List.range 78,
      decide (pairSet13 ((pairIndicesX 13).getD p (0,0)) = A) = true := by
    rcases exists_pairSlot_of_card2 A hcard with ⟨p,hp,hpeq⟩
    exact ⟨p, List.mem_range.mpr hp, decide_eq_true hpeq⟩
  have hlt := (List.findIdx_lt_length).mpr hex
  refine ⟨by simpa using hlt, ?_⟩
  have hpred : (fun p => decide (pairSet13 ((pairIndicesX 13).getD p (0,0)) = A))
      ((List.range 78)[(List.range 78).findIdx fun p =>
        decide (pairSet13 ((pairIndicesX 13).getD p (0,0)) = A)]) = true :=
    (List.findIdx_getElem (w := hlt))
  have hidx : (List.range 78)[(List.range 78).findIdx fun p =>
        decide (pairSet13 ((pairIndicesX 13).getD p (0,0)) = A)] =
      (List.range 78).findIdx (fun p =>
        decide (pairSet13 ((pairIndicesX 13).getD p (0,0)) = A)) := by
    apply List.getElem_range
  rw [hidx] at hpred
  exact of_decide_eq_true hpred


theorem rowIdxOf_spec_of_exists (rows : List (List Nat)) (lane : Nat) (A : Finset (Fin 13))
    (hexrow : ∃ i < 11, rowSetAt rows i lane = A) :
    rowIdxOf rows lane A < 11 ∧ rowSetAt rows (rowIdxOf rows lane A) lane = A := by
  unfold rowIdxOf
  have hex : ∃ i ∈ List.range 11,
      decide (rowSetAt rows i lane = A) = true := by
    rcases hexrow with ⟨i,hi,heq⟩
    exact ⟨i, List.mem_range.mpr hi, decide_eq_true heq⟩
  have hlt := (List.findIdx_lt_length).mpr hex
  refine ⟨by simpa using hlt, ?_⟩
  have hpred : (fun i => decide (rowSetAt rows i lane = A))
      ((List.range 11)[(List.range 11).findIdx fun i =>
        decide (rowSetAt rows i lane = A)]) = true :=
    (List.findIdx_getElem (w := hlt))
  have hidx : (List.range 11)[(List.range 11).findIdx fun i =>
        decide (rowSetAt rows i lane = A)] =
      (List.range 11).findIdx (fun i =>
        decide (rowSetAt rows i lane = A)) := by
    apply List.getElem_range
  rw [hidx] at hpred
  exact of_decide_eq_true hpred


theorem pairIndicesX13_getD_ordered (p : Nat) (hp : p < 78) :
    (((pairIndicesX 13).getD p (0,0)).1 < ((pairIndicesX 13).getD p (0,0)).2 ∧
      ((pairIndicesX 13).getD p (0,0)).2 < 13) := by
  have hlen : (pairIndicesX 13).length = 78 := by decide +kernel
  have hmem : (pairIndicesX 13).getD p (0,0) ∈ pairIndicesX 13 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  exact (mem_pairIndicesX13 _).mp hmem

theorem pairSlotEndpoints_mem (A : Finset (Fin 13)) (p : Nat) (hp : p < 78)
    (hA : pairSet13 ((pairIndicesX 13).getD p (0,0)) = A) :
    ∃ u v : Fin 13, u ∈ A ∧ v ∈ A ∧
      u.val = ((pairIndicesX 13).getD p (0,0)).1 ∧
      v.val = ((pairIndicesX 13).getD p (0,0)).2 := by
  let ij := (pairIndicesX 13).getD p (0,0)
  have ho0 := pairIndicesX13_getD_ordered p hp
  change ij.1 < ij.2 ∧ ij.2 < 13 at ho0
  rcases ho0 with ⟨huv,hv13⟩
  have hu13 : ij.1 < 13 := by omega
  let u : Fin 13 := ⟨ij.1,hu13⟩
  let v : Fin 13 := ⟨ij.2,hv13⟩
  have hset : pairSet13 ij = {u,v} := by
    have h := pairSet13_eq_pair ij.1 ij.2 huv hv13
    simpa [u,v] using h
  have hm1 : u ∈ pairSet13 ij := by rw [hset]; simp
  have hm2 : v ∈ pairSet13 ij := by rw [hset]; simp
  have hijA : pairSet13 ij = A := by
    simpa [ij] using hA
  refine ⟨u,v,?_,?_,rfl,rfl⟩
  · rwa [hijA] at hm1
  · rwa [hijA] at hm2


theorem mem_pairSet13_iff_of_ordered {ij : Nat × Nat} {x : Fin 13}
    (ho : ij.1 < ij.2 ∧ ij.2 < 13) :
    x ∈ pairSet13 ij ↔ x.val = ij.1 ∨ x.val = ij.2 := by
  rw [pairSet13_eq_pair ij.1 ij.2 ho.1 ho.2]
  constructor
  · intro hx
    simp at hx
    rcases hx with hx|hx
    · left
      exact congrArg Fin.val hx
    · right
      exact congrArg Fin.val hx
  · intro hx
    simp
    rcases hx with hx|hx
    · left
      ext
      exact hx
    · right
      ext
      exact hx

theorem sharesVertex_pairSlots_of_common_mem
    {A B : Finset (Fin 13)} {x : Fin 13} {p q : Nat}
    (hp : p < 78) (hq : q < 78)
    (hA : pairSet13 ((pairIndicesX 13).getD p (0,0)) = A)
    (hB : pairSet13 ((pairIndicesX 13).getD q (0,0)) = B)
    (hxA : x ∈ A) (hxB : x ∈ B) :
    sharesVertex ((pairIndicesX 13).getD p (0,0)) ((pairIndicesX 13).getD q (0,0)) = true := by
  let iji := (pairIndicesX 13).getD p (0,0)
  let ijj := (pairIndicesX 13).getD q (0,0)
  have hoi0 := pairIndicesX13_getD_ordered p hp
  have hoj0 := pairIndicesX13_getD_ordered q hq
  change iji.1 < iji.2 ∧ iji.2 < 13 at hoi0
  change ijj.1 < ijj.2 ∧ ijj.2 < 13 at hoj0
  have hxAi : x ∈ pairSet13 iji := by
    change pairSet13 iji = A at hA
    rwa [← hA] at hxA
  have hxBi : x ∈ pairSet13 ijj := by
    change pairSet13 ijj = B at hB
    rwa [← hB] at hxB
  have ha := (mem_pairSet13_iff_of_ordered (ij:=iji) (x:=x) hoi0).mp hxAi
  have hb := (mem_pairSet13_iff_of_ordered (ij:=ijj) (x:=x) hoj0).mp hxBi
  change sharesVertex iji ijj = true
  unfold sharesVertex
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · have hxy : iji.1 = ijj.1 := by omega
    simp [hxy]
  · have hxy : iji.1 = ijj.2 := by omega
    simp [hxy]
  · have hxy : iji.2 = ijj.1 := by omega
    simp [hxy]
  · have hxy : iji.2 = ijj.2 := by omega
    simp [hxy]


theorem mem_rowSetAt_iff (rows : List (List Nat)) (i lane : Nat) (x : Fin 13) :
    x ∈ rowSetAt rows i lane ↔
      laneBit (planeAt (rowAt rows i) x.val) lane = true := by
  unfold rowSetAt
  simp

theorem row_plane_getElem?_of_length13 {rows : List (List Nat)} {i : Nat}
    (hlen : (rowAt rows i).length = 13) (x : Fin 13) :
    (rowAt rows i)[x.val]? = some (planeAt (rowAt rows i) x.val) := by
  unfold planeAt
  have hx : x.val < (rowAt rows i).length := by omega
  rw [List.getElem?_eq_getElem hx]
  simp

theorem rowSetAt_nonempty_of_mem {rows : List (List Nat)} {i lane : Nat} {A : Finset (Fin 13)}
    (hlen : (rowAt rows i).length = 13)
    (hA : rowSetAt rows i lane = A) {x : Fin 13} (hx : x ∈ A) :
    laneBit (orl (rowAt rows i)) lane = true := by
  have hb : laneBit (planeAt (rowAt rows i) x.val) lane = true := by
    have hm := (mem_rowSetAt_iff rows i lane x).mp (by rwa [← hA] at hx)
    exact hm
  exact rowOr_true_of_vertex (row_plane_getElem?_of_length13 (rows:=rows) (i:=i) hlen x) hb


theorem pairActive_of_linear {full lane p : Nat} {rows : List (List Nat)}
    {F : Finset (Finset (Fin 13))} {A : Finset (Fin 13)}
    (hf : laneBit full lane = true)
    (hp : p < 78)
    (hA : pairSet13 ((pairIndicesX 13).getD p (0,0)) = A)
    (hlin : ∀ U ∈ F, (A ∩ U).card ≤ 1)
    (hrows_sound : ∀ i < 11, rowSetAt rows i lane ≠ ∅ → rowSetAt rows i lane ∈ F) :
    laneBit (pairActivePlane full rows (pairIndicesX 13) p) lane = true := by
  rw [pairActive_true_iff_uncovered (rows:=rows) (p:=p) hf]
  intro i hi hcov
  let ij := (pairIndicesX 13).getD p (0,0)
  have ho0 := pairIndicesX13_getD_ordered p hp
  change ij.1 < ij.2 ∧ ij.2 < 13 at ho0
  rcases ho0 with ⟨huv,hv13⟩
  have hu13 : ij.1 < 13 := by omega
  let u : Fin 13 := ⟨ij.1,hu13⟩
  let v : Fin 13 := ⟨ij.2,hv13⟩
  have hijA : pairSet13 ij = A := by simpa [ij] using hA
  have hun : u ∈ pairSet13 ij := by
    rw [pairSet13_eq_pair ij.1 ij.2 huv hv13]
    simp [u]
  have hvn : v ∈ pairSet13 ij := by
    rw [pairSet13_eq_pair ij.1 ij.2 huv hv13]
    simp [v]
  have huA : u ∈ A := by rwa [hijA] at hun
  have hvA : v ∈ A := by rwa [hijA] at hvn
  change laneBit (planeAt (rowAt rows i) ij.1) lane = true ∧
      laneBit (planeAt (rowAt rows i) ij.2) lane = true at hcov
  have huR : u ∈ rowSetAt rows i lane := by
    rw [mem_rowSetAt_iff]
    change laneBit (planeAt (rowAt rows i) ij.1) lane = true
    exact hcov.1
  have hvR : v ∈ rowSetAt rows i lane := by
    rw [mem_rowSetAt_iff]
    change laneBit (planeAt (rowAt rows i) ij.2) lane = true
    exact hcov.2
  let U := rowSetAt rows i lane
  have huU : u ∈ U := huR
  have hvU : v ∈ U := hvR
  have hUne : U ≠ ∅ := by
    intro hz
    rw [hz] at huU
    simp at huU
  have hUF : U ∈ F := hrows_sound i hi hUne
  have huI : u ∈ A ∩ U := by simp [huA,huU]
  have hvI : v ∈ A ∩ U := by simp [hvA,hvU]
  have hne : u ≠ v := by
    intro h
    have hvval : ij.1 = ij.2 := congrArg Fin.val h
    omega
  have htwo : 2 ≤ (A ∩ U).card := by
    have hsub : ({u,v} : Finset (Fin 13)) ⊆ A ∩ U := by
      intro z hz
      simp at hz
      rcases hz with rfl|rfl <;> assumption
    have hc := Finset.card_le_card hsub
    have hcard : ({u,v} : Finset (Fin 13)).card = 2 := by simp [hne]
    omega
  have hle := hlin U hUF
  omega


theorem object_pair_pair_colors_ne_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    {A B : Finset (Fin 13)}
    (hvalid : valid89pair full rows colors = true) (hf : laneBit full lane = true)
    (hcardA : A.card = 2) (hcardB : B.card = 2) (hne : A ≠ B)
    (hinter : (A ∩ B).Nonempty)
    (hactiveA : laneBit (pairActivePlane full rows (pairIndicesX 13) (pairIdxOf A)) lane = true)
    (hactiveB : laneBit (pairActivePlane full rows (pairIndicesX 13) (pairIdxOf B)) lane = true) :
    objectColorAt rows colors lane A ≠ objectColorAt rows colors lane B := by
  rcases hinter with ⟨x,hx⟩
  have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
  have hxB : x ∈ B := (Finset.mem_inter.mp hx).2
  have hsA := pairIdxOf_spec_of_card2 A hcardA
  have hsB := pairIdxOf_spec_of_card2 B hcardB
  rcases hsA with ⟨hpA,hpairA⟩
  rcases hsB with ⟨hpB,hpairB⟩
  have hshare : sharesVertex ((pairIndicesX 13).getD (pairIdxOf A) (0,0))
      ((pairIndicesX 13).getD (pairIdxOf B) (0,0)) = true :=
    sharesVertex_pairSlots_of_common_mem hpA hpB hpairA hpairB hxA hxB
  have hslotne : pairIdxOf A ≠ pairIdxOf B := by
    intro hpq
    have hsets : pairSet13 ((pairIndicesX 13).getD (pairIdxOf A) (0,0)) =
        pairSet13 ((pairIndicesX 13).getD (pairIdxOf B) (0,0)) := by
      simp [hpq]
    have hAB : A = B := by
      rw [← hpairA, ← hpairB, hsets]
    exact hne hAB
  have hcol : scalarColor4 (colorAtPlane colors (11 + pairIdxOf A)) lane ≠
      scalarColor4 (colorAtPlane colors (11 + pairIdxOf B)) lane := by
    by_cases hlt : pairIdxOf B < pairIdxOf A
    · exact pair_pair_colors_ne_of_valid hvalid hf hlt hpA hshare hactiveA hactiveB
    · have hgt : pairIdxOf A < pairIdxOf B := by omega
      have hshareBA : sharesVertex ((pairIndicesX 13).getD (pairIdxOf B) (0,0))
          ((pairIndicesX 13).getD (pairIdxOf A) (0,0)) = true := by
        unfold sharesVertex at hshare ⊢
        simp at hshare ⊢
        omega
      exact (pair_pair_colors_ne_of_valid hvalid hf hgt hpB hshareBA hactiveB hactiveA).symm
  unfold objectColorAt
  simp [hcardA,hcardB,hcol]


theorem object_large_large_colors_ne_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    {A B : Finset (Fin 13)}
    (hvalid : valid89pair full rows colors = true) (hf : laneBit full lane = true)
    (hshape : ∀ i < 11, (rowAt rows i).length = 13)
    (hcardA : A.card ≠ 2) (hcardB : B.card ≠ 2) (hne : A ≠ B)
    (hinter : (A ∩ B).Nonempty)
    (hpresentA : ∃ i < 11, rowSetAt rows i lane = A)
    (hpresentB : ∃ i < 11, rowSetAt rows i lane = B) :
    objectColorAt rows colors lane A ≠ objectColorAt rows colors lane B := by
  rcases hinter with ⟨x,hx⟩
  have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
  have hxB : x ∈ B := (Finset.mem_inter.mp hx).2
  have hsA := rowIdxOf_spec_of_exists rows lane A hpresentA
  have hsB := rowIdxOf_spec_of_exists rows lane B hpresentB
  rcases hsA with ⟨hiA,hrowA⟩
  rcases hsB with ⟨hiB,hrowB⟩
  let i := rowIdxOf rows lane A
  let j := rowIdxOf rows lane B
  have hxAi : x ∈ rowSetAt rows i lane := by
    change x ∈ rowSetAt rows (rowIdxOf rows lane A) lane
    rwa [← hrowA] at hxA
  have hxBj : x ∈ rowSetAt rows j lane := by
    change x ∈ rowSetAt rows (rowIdxOf rows lane B) lane
    rwa [← hrowB] at hxB
  have hbitA := (mem_rowSetAt_iff rows i lane x).mp hxAi
  have hbitB := (mem_rowSetAt_iff rows j lane x).mp hxBj
  have hslotne : i ≠ j := by
    intro hij
    change rowIdxOf rows lane A = rowIdxOf rows lane B at hij
    have hAB : A = B := by
      rw [← hrowA, ← hrowB, hij]
    exact hne hAB
  have hcol : scalarColor4 (colorAtPlane colors i) lane ≠ scalarColor4 (colorAtPlane colors j) lane := by
    by_cases hlt : j < i
    · exact large_large_colors_ne_of_valid hvalid hf hlt hiA
        (row_plane_getElem?_of_length13 (hshape i hiA) x)
        (row_plane_getElem?_of_length13 (hshape j (by omega)) x)
        hbitA hbitB
    · have hgt : i < j := by omega
      exact (large_large_colors_ne_of_valid hvalid hf hgt hiB
        (row_plane_getElem?_of_length13 (hshape j hiB) x)
        (row_plane_getElem?_of_length13 (hshape i (by omega)) x)
        hbitB hbitA).symm
  unfold objectColorAt
  simp [hcardA,hcardB]
  simpa [i,j] using hcol


theorem object_large_pair_colors_ne_of_valid {full lane : Nat} {rows colors : List (List Nat)}
    {A B : Finset (Fin 13)}
    (hvalid : valid89pair full rows colors = true) (hf : laneBit full lane = true)
    (hshape : ∀ i < 11, (rowAt rows i).length = 13)
    (hcardA : A.card ≠ 2) (hcardB : B.card = 2)
    (hinter : (A ∩ B).Nonempty)
    (hpresentA : ∃ i < 11, rowSetAt rows i lane = A)
    (hactiveB : laneBit (pairActivePlane full rows (pairIndicesX 13) (pairIdxOf B)) lane = true) :
    objectColorAt rows colors lane A ≠ objectColorAt rows colors lane B := by
  rcases hinter with ⟨x,hx⟩
  have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
  have hxB : x ∈ B := (Finset.mem_inter.mp hx).2
  have hsA := rowIdxOf_spec_of_exists rows lane A hpresentA
  rcases hsA with ⟨hiA,hrowA⟩
  let i := rowIdxOf rows lane A
  have hxAi : x ∈ rowSetAt rows i lane := by
    change x ∈ rowSetAt rows (rowIdxOf rows lane A) lane
    rwa [← hrowA] at hxA
  have hbitA := (mem_rowSetAt_iff rows i lane x).mp hxAi
  have hsB := pairIdxOf_spec_of_card2 B hcardB
  rcases hsB with ⟨hpB,hpairB⟩
  let ij := (pairIndicesX 13).getD (pairIdxOf B) (0,0)
  have ho0 := pairIndicesX13_getD_ordered (pairIdxOf B) hpB
  change ij.1 < ij.2 ∧ ij.2 < 13 at ho0
  have hxBi : x ∈ pairSet13 ij := by
    change x ∈ pairSet13 ((pairIndicesX 13).getD (pairIdxOf B) (0,0))
    rwa [← hpairB] at hxB
  have hendpointFin := (mem_pairSet13_iff_of_ordered (ij:=ij) (x:=x) ho0).mp hxBi
  have hendpoint : x.val = ij.1 ∨ x.val = ij.2 := hendpointFin
  have hcol : scalarColor4 (colorAtPlane colors i) lane ≠
      scalarColor4 (colorAtPlane colors (11 + pairIdxOf B)) lane := by
    exact large_pair_colors_ne_of_valid hvalid hf hiA hpB hactiveB hendpoint
      (row_plane_getElem?_of_length13 (hshape i hiA) x) hbitA
  unfold objectColorAt
  simp [hcardA,hcardB]
  change scalarColor4 (colorAtPlane colors (rowIdxOf rows lane A)) lane ≠
    scalarColor4 (colorAtPlane colors (11 + pairIdxOf B)) lane
  simpa [i] using hcol


theorem objectColor_lt13_of_large {full lane : Nat} {rows colors : List (List Nat)}
    {A : Finset (Fin 13)}
    (hvalid : valid89pair full rows colors = true)
    (hshape : ∀ i < 11, (rowAt rows i).length = 13)
    (hcardA : A.card ≠ 2) (hneA : A.Nonempty)
    (hpresentA : ∃ i < 11, rowSetAt rows i lane = A) :
    objectColorAt rows colors lane A < 13 := by
  rcases hneA with ⟨x,hxA⟩
  have hsA := rowIdxOf_spec_of_exists rows lane A hpresentA
  rcases hsA with ⟨hiA,hrowA⟩
  have hxAi : x ∈ rowSetAt rows (rowIdxOf rows lane A) lane := by
    rwa [← hrowA] at hxA
  have hbitA := (mem_rowSetAt_iff rows (rowIdxOf rows lane A) lane x).mp hxAi
  have hb : scalarColor4 (colorAtPlane colors (rowIdxOf rows lane A)) lane < 13 :=
    large_color_lt13_of_valid hvalid hiA
      (row_plane_getElem?_of_length13 (hshape (rowIdxOf rows lane A) hiA) x) hbitA
  unfold objectColorAt
  simp [hcardA]
  exact hb

theorem objectColor_lt13_of_pair {full lane : Nat} {rows colors : List (List Nat)}
    {A : Finset (Fin 13)}
    (hvalid : valid89pair full rows colors = true)
    (hcardA : A.card = 2)
    (hactiveA : laneBit (pairActivePlane full rows (pairIndicesX 13) (pairIdxOf A)) lane = true) :
    objectColorAt rows colors lane A < 13 := by
  have hsA := pairIdxOf_spec_of_card2 A hcardA
  rcases hsA with ⟨hpA,hpairA⟩
  have hb : scalarColor4 (colorAtPlane colors (11 + pairIdxOf A)) lane < 13 :=
    pair_color_lt13_of_valid hvalid hpA hactiveA
  unfold objectColorAt
  simp [hcardA]
  exact hb

theorem fin_ofNat_ne_of_ne_lt13 {a b : Nat} (ha : a < 13) (hb : b < 13) (hne : a ≠ b) :
    Fin.ofNat 13 a ≠ Fin.ofNat 13 b := by
  intro h
  have hv : a % 13 = b % 13 := by
    have hv0 := congrArg Fin.val h
    simpa [Fin.val_ofNat] using hv0
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hne hv


theorem terminalCertificateColoring_of_valid89pair_rows
    {full lane : Nat} {rows colors : List (List Nat)} {F : Finset (Finset (Fin 13))}
    (hvalid : valid89pair full rows colors = true) (hf : laneBit full lane = true)
    (hshape : ∀ i < 11, (rowAt rows i).length = 13)
    (hF_big : ∀ A ∈ F, A.card ≠ 2)
    (hF_nonempty : ∀ A ∈ F, A.Nonempty)
    (hrows_complete : ∀ A ∈ F, ∃ i < 11, rowSetAt rows i lane = A)
    (hrows_sound : ∀ i < 11, rowSetAt rows i lane ≠ ∅ → rowSetAt rows i lane ∈ F) :
    TerminalCertificateColoring F := by
  refine ⟨fun A => Fin.ofNat 13 (objectColorAt rows colors lane A), ?_⟩
  intro A B hEA hEB hne hinter
  have hbound : ∀ C, eligibleLike F C → objectColorAt rows colors lane C < 13 := by
    intro C hC
    rcases hC with hCF | ⟨hcardC,hlinC⟩
    · exact objectColor_lt13_of_large hvalid hshape (hF_big C hCF) (hF_nonempty C hCF)
        (hrows_complete C hCF)
    · have hsC := pairIdxOf_spec_of_card2 C hcardC
      rcases hsC with ⟨hpC,hpairC⟩
      have hactiveC := pairActive_of_linear (rows:=rows) (F:=F) (A:=C) hf hpC hpairC hlinC hrows_sound
      exact objectColor_lt13_of_pair hvalid hcardC hactiveC
  have hnat : objectColorAt rows colors lane A ≠ objectColorAt rows colors lane B := by
    rcases hEA with hAF | ⟨hcardA,hlinA⟩
    · rcases hEB with hBF | ⟨hcardB,hlinB⟩
      · exact object_large_large_colors_ne_of_valid hvalid hf hshape
          (hF_big A hAF) (hF_big B hBF) hne hinter
          (hrows_complete A hAF) (hrows_complete B hBF)
      · have hsB := pairIdxOf_spec_of_card2 B hcardB
        rcases hsB with ⟨hpB,hpairB⟩
        have hactiveB := pairActive_of_linear (rows:=rows) (F:=F) (A:=B) hf hpB hpairB hlinB hrows_sound
        exact object_large_pair_colors_ne_of_valid hvalid hf hshape
          (hF_big A hAF) hcardB hinter (hrows_complete A hAF) hactiveB
    · rcases hEB with hBF | ⟨hcardB,hlinB⟩
      · have hsA := pairIdxOf_spec_of_card2 A hcardA
        rcases hsA with ⟨hpA,hpairA⟩
        have hactiveA := pairActive_of_linear (rows:=rows) (F:=F) (A:=A) hf hpA hpairA hlinA hrows_sound
        exact (object_large_pair_colors_ne_of_valid (A:=B) (B:=A) hvalid hf hshape
          (hF_big B hBF) hcardA (Finset.inter_comm A B ▸ hinter)
          (hrows_complete B hBF) hactiveA).symm
      · have hsA := pairIdxOf_spec_of_card2 A hcardA
        rcases hsA with ⟨hpA,hpairA⟩
        have hactiveA := pairActive_of_linear (rows:=rows) (F:=F) (A:=A) hf hpA hpairA hlinA hrows_sound
        have hsB := pairIdxOf_spec_of_card2 B hcardB
        rcases hsB with ⟨hpB,hpairB⟩
        have hactiveB := pairActive_of_linear (rows:=rows) (F:=F) (A:=B) hf hpB hpairB hlinB hrows_sound
        exact object_pair_pair_colors_ne_of_valid hvalid hf hcardA hcardB hne hinter hactiveA hactiveB
  exact fin_ofNat_ne_of_ne_lt13 (hbound A hEA) (hbound B hEB) hnat


/-- Fixed11 lane-local row family used by the direct terminal validator. -/
def rowFamily11 (rows : List (List Nat)) (lane : Nat) : Finset (Finset (Fin 13)) :=
  Finset.univ.image fun i : Fin 11 => rowSetAt rows i.val lane

/-- The direct fixed11 row representation is exactly complete and sound for its
erase-empty lane-local row family.  This is the row-binding input required by
`terminalCertificateColoring_of_valid89pair_rows`; it does not depend on how the
rows were produced (direct planes or parent-segment expansion). -/
theorem rowBinding11_eraseEmpty (rows : List (List Nat)) (lane : Nat) :
    (∀ A ∈ (rowFamily11 rows lane).erase ∅, ∃ i < 11, rowSetAt rows i lane = A) ∧
    (∀ i < 11, rowSetAt rows i lane ≠ ∅ →
      rowSetAt rows i lane ∈ (rowFamily11 rows lane).erase ∅) := by
  constructor
  · intro A hA
    have hA0 : A ∈ rowFamily11 rows lane := Finset.mem_of_mem_erase hA
    unfold rowFamily11 at hA0
    rw [Finset.mem_image] at hA0
    rcases hA0 with ⟨i,_,hi⟩
    exact ⟨i.val,i.isLt,hi⟩
  · intro i hi hne
    rw [Finset.mem_erase]
    constructor
    · exact hne
    · unfold rowFamily11
      rw [Finset.mem_image]
      exact ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩


/-- Production-shaped direct-row corollary: no separate row-membership certificate is
needed once the semantic family is defined as the lane-local fixed11 rows with empty
padding erased.  The only remaining mathematical row invariant is that active rows
are large objects (`card ≠ 2`), which comes from the scan/state big-line invariant. -/
theorem terminalCertificateColoring_of_valid89pair_rowFamily
    {full lane : Nat} {rows colors : List (List Nat)}
    (hvalid : valid89pair full rows colors = true) (hf : laneBit full lane = true)
    (hshape : ∀ i < 11, (rowAt rows i).length = 13)
    (hbig : ∀ A ∈ (rowFamily11 rows lane).erase ∅, A.card ≠ 2) :
    TerminalCertificateColoring ((rowFamily11 rows lane).erase ∅) := by
  have hb := rowBinding11_eraseEmpty rows lane
  exact terminalCertificateColoring_of_valid89pair_rows hvalid hf hshape
    hbig
    (by
      intro A hA
      have hA0 : A ∈ rowFamily11 rows lane := Finset.mem_of_mem_erase hA
      have hne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
      exact Finset.nonempty_of_ne_empty hne)
    hb.1 hb.2



end TerminalObjectColor


















#print axioms TerminalObjectColor.terminalCertificateColoring_of_valid89pair_rowFamily
