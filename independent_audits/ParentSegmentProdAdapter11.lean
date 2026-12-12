import Mathlib

namespace ParentSegmentProd

def laneBit (x lane : Nat) : Bool := x.testBit lane

def intervalMask (start len : Nat) : Nat :=
  (((1 <<< len) - 1) <<< start)

def zipOrPlanes (a b : List Nat) : List Nat :=
  a.zipWith (fun x y => x ||| y) b

def zipOrMatrix (a b : List (List Nat)) : List (List Nat) :=
  a.zipWith zipOrPlanes b

def spreadParent (start len : Nat) (masks : List Nat) : List (List Nat) :=
  let im := intervalMask start len
  masks.map fun m =>
    (List.range 13).map fun v =>
      if (m &&& (1 <<< v)) != 0 then im else 0

def expandParentsGo : List (Nat × Nat × List Nat) → List (List Nat) → List (List Nat)
  | [], acc => acc
  | (start,len,masks) :: rest, acc =>
    expandParentsGo rest (zipOrMatrix acc (spreadParent start len masks))

def parentRows (ps : List (Nat × Nat × List Nat)) : List (List Nat) :=
  expandParentsGo ps (List.replicate 10 (List.replicate 13 0))

def inSeg (s : Nat × Nat × List Nat) (lane : Nat) : Prop :=
  s.1 ≤ lane ∧ lane < s.1 + s.2.1

def matAt (m : List (List Nat)) (row vertex : Nat) : Nat :=
  (m.getD row []).getD vertex 0

def Matrix10x13 (m : List (List Nat)) : Prop :=
  m.length = 10 ∧ ∀ i < 10, (m.getD i []).length = 13

theorem List.getD_zipWith_of_length_eq {α β γ : Type*}
    (f : α → β → γ) (a : List α) (b : List β) (da : α) (db : β)
    (hlen : a.length = b.length) (i : Nat) :
    (a.zipWith f b).getD i (f da db) = f (a.getD i da) (b.getD i db) := by
  by_cases hi : i < a.length
  · have hzi : i < (a.zipWith f b).length := by
      rw [List.length_zipWith, hlen]
      omega
    rw [List.getD_eq_getElem _ _ hzi, List.getD_eq_getElem _ _ hi]
    have hib : i < b.length := by omega
    rw [List.getD_eq_getElem _ _ hib, List.getElem_zipWith]
  · have hia : a.length ≤ i := by omega
    have hib : b.length ≤ i := by omega
    have hzi : (a.zipWith f b).length ≤ i := by
      rw [List.length_zipWith, hlen]
      omega
    rw [List.getD_eq_default _ _ hzi, List.getD_eq_default _ _ hia,
      List.getD_eq_default _ _ hib]

theorem zipOrPlanes_length13 (a b : List Nat)
    (ha : a.length = 13) (hb : b.length = 13) :
    (zipOrPlanes a b).length = 13 := by
  unfold zipOrPlanes
  rw [List.length_zipWith, ha, hb]
  omega

theorem zipOrMatrix_shape (a b : List (List Nat))
    (ha : Matrix10x13 a) (hb : Matrix10x13 b) :
    Matrix10x13 (zipOrMatrix a b) := by
  constructor
  · unfold zipOrMatrix
    rw [List.length_zipWith, ha.1, hb.1]
    omega
  · intro i hi
    unfold zipOrMatrix
    have hlen : a.length = b.length := by rw [ha.1, hb.1]
    have hz := List.getD_zipWith_of_length_eq zipOrPlanes a b [] [] hlen i
    change ((List.zipWith zipOrPlanes a b).getD i (zipOrPlanes [] [])).length = 13
    rw [hz]
    by_cases hi9 : i < 10
    · have hra := ha.2 i hi9
      have hrb := hb.2 i hi9
      exact zipOrPlanes_length13 _ _ hra hrb
    · omega

theorem spreadParent_shape (start len : Nat) (masks : List Nat)
    (hm : masks.length = 10) :
    Matrix10x13 (spreadParent start len masks) := by
  constructor
  · unfold spreadParent
    simp [hm]
  · intro i hi
    unfold spreadParent
    have him : i < masks.length := by omega
    have hlen : i < (masks.map fun m =>
        (List.range 13).map fun v =>
          if (m &&& (1 <<< v)) != 0 then intervalMask start len else 0).length := by
      simpa using him
    rw [List.getD_eq_getElem _ [] hlen, List.getElem_map]
    simp

theorem initial_shape : Matrix10x13 (List.replicate 10 (List.replicate 13 0)) := by
  constructor
  · simp
  · intro i hi
    rw [List.getD_eq_getElem _ [] (by simp [hi])]
    rw [List.getElem_replicate]
    simp

theorem matAt_zipOrMatrix (a b : List (List Nat))
    (ha : Matrix10x13 a) (hb : Matrix10x13 b)
    (row vertex : Nat) (hr : row < 10) :
    matAt (zipOrMatrix a b) row vertex =
      matAt a row vertex ||| matAt b row vertex := by
  unfold matAt zipOrMatrix
  have hzlen : row < (a.zipWith zipOrPlanes b).length := by
    rw [List.length_zipWith, ha.1, hb.1]
    omega
  rw [List.getD_eq_getElem _ [] hzlen, List.getElem_zipWith]
  have hla : a.length = 10 := ha.1
  have hlb : b.length = 10 := hb.1
  have har : row < a.length := by omega
  have hbr : row < b.length := by omega
  have ha13 := ha.2 row hr
  have hb13 := hb.2 row hr
  have hlenrow : (a[row]).length = (b[row]).length := by
    rw [← List.getD_eq_getElem a [] har, ← List.getD_eq_getElem b [] hbr, ha13, hb13]
  have hz := List.getD_zipWith_of_length_eq (fun x y : Nat => x ||| y)
    (a[row]) (b[row]) 0 0 hlenrow vertex
  rw [List.getD_eq_getElem a [] har, List.getD_eq_getElem b [] hbr]
  simpa [zipOrPlanes] using hz

theorem testBit_intervalMask (start len lane : Nat) :
    (intervalMask start len).testBit lane =
      decide (start ≤ lane ∧ lane < start + len) := by
  unfold intervalMask
  rw [Nat.testBit_shiftLeft]
  have hs : (1 <<< len) = 2 ^ len := by
    rw [Nat.shiftLeft_eq]
    simp
  rw [hs, Nat.testBit_two_pow_sub_one]
  by_cases hst : start ≤ lane
  · have hsub : lane - start < len ↔ lane < start + len := by omega
    simp [hst, hsub]
  · simp [hst]

theorem land_shift_ne_eq_testBit (m v : Nat) :
    ((m &&& (1 <<< v)) != 0) = m.testBit v := by
  have hs : (1 <<< v) = 2 ^ v := by
    rw [Nat.shiftLeft_eq]
    simp
  rw [hs, Nat.and_two_pow]
  cases h : m.testBit v <;> simp

theorem matAt_spreadParent (start len : Nat) (masks : List Nat)
    (row vertex : Nat) (hr : row < masks.length) (hv : vertex < 13) :
    matAt (spreadParent start len masks) row vertex =
      (if (masks.getD row 0).testBit vertex then intervalMask start len else 0) := by
  unfold matAt spreadParent
  have hrlen : row < (masks.map fun m =>
      (List.range 13).map fun v =>
        if (m &&& (1 <<< v)) != 0 then intervalMask start len else 0).length := by
    simpa using hr
  rw [List.getD_eq_getElem _ [] hrlen]
  rw [List.getElem_map]
  have hvin : vertex < ((List.range 13).map fun v =>
      if (masks[row] &&& (1 <<< v)) != 0 then intervalMask start len else 0).length := by
    simp [hv]
  rw [List.getD_eq_getElem _ 0 hvin]
  rw [List.getElem_map]
  have hmrow : masks[row] = masks.getD row 0 := by
    rw [← List.getD_eq_getElem _ 0 hr]
  rw [hmrow]
  have hvr : (List.range 13)[vertex]'(by simp [hv]) = vertex := List.getElem_range (by simp [hv])
  rw [hvr, land_shift_ne_eq_testBit]

theorem laneBit_spreadParent_of_mem (start len : Nat) (masks : List Nat)
    (row vertex lane : Nat) (hr : row < masks.length) (hv : vertex < 13)
    (hin : start ≤ lane ∧ lane < start + len) :
    laneBit (matAt (spreadParent start len masks) row vertex) lane =
      (masks.getD row 0).testBit vertex := by
  rw [matAt_spreadParent start len masks row vertex hr hv]
  unfold laneBit
  by_cases hb : (masks.getD row 0).testBit vertex = true
  · rw [if_pos hb, testBit_intervalMask]
    rw [hb]
    exact decide_eq_true hin
  · rw [if_neg hb]
    have hbf := Bool.eq_false_of_not_eq_true hb
    rw [hbf]
    simp

theorem laneBit_spreadParent_of_not_mem (start len : Nat) (masks : List Nat)
    (row vertex lane : Nat) (hr : row < masks.length) (hv : vertex < 13)
    (hin : ¬ (start ≤ lane ∧ lane < start + len)) :
    laneBit (matAt (spreadParent start len masks) row vertex) lane = false := by
  rw [matAt_spreadParent start len masks row vertex hr hv]
  unfold laneBit
  by_cases hb : (masks.getD row 0).testBit vertex = true
  · rw [if_pos hb, testBit_intervalMask]
    simp [hin]
  · rw [if_neg hb]
    simp


theorem laneBit_or (x y lane : Nat) :
    laneBit (x ||| y) lane = (laneBit x lane || laneBit y lane) := by
  unfold laneBit
  rw [Nat.testBit_or]

theorem laneBit_spreadParent_eq_inSeg_and (start len : Nat) (masks : List Nat)
    (row vertex lane : Nat) (hr : row < masks.length) (hv : vertex < 13) :
    laneBit (matAt (spreadParent start len masks) row vertex) lane =
      (decide (start ≤ lane ∧ lane < start + len) && (masks.getD row 0).testBit vertex) := by
  by_cases hin : start ≤ lane ∧ lane < start + len
  · rw [laneBit_spreadParent_of_mem start len masks row vertex lane hr hv hin]
    simp [hin]
  · rw [laneBit_spreadParent_of_not_mem start len masks row vertex lane hr hv hin]
    simp [hin]

theorem expandParentsGo_shape (ps : List (Nat × Nat × List Nat)) (acc : List (List Nat))
    (hacc : Matrix10x13 acc) (hps : ∀ p ∈ ps, p.2.2.length = 10) :
    Matrix10x13 (expandParentsGo ps acc) := by
  induction ps generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
      unfold expandParentsGo
      apply ih
      · exact zipOrMatrix_shape _ _ hacc (spreadParent_shape p.1 p.2.1 p.2.2 (hps p (by simp)))
      · intro q hq
        exact hps q (by simp [hq])

theorem laneBit_expandParentsGo_eq_or_any
    (ps : List (Nat × Nat × List Nat)) (acc : List (List Nat))
    (hacc : Matrix10x13 acc) (hps : ∀ p ∈ ps, p.2.2.length = 10)
    (row vertex lane : Nat) (hr : row < 10) (hv : vertex < 13) :
    laneBit (matAt (expandParentsGo ps acc) row vertex) lane =
      (laneBit (matAt acc row vertex) lane ||
        ps.any (fun s => decide (s.1 ≤ lane ∧ lane < s.1 + s.2.1) && (s.2.2.getD row 0).testBit vertex)) := by
  induction ps generalizing acc with
  | nil =>
      simp [expandParentsGo]
  | cons p rest ih =>
      unfold expandParentsGo
      have hpm : p.2.2.length = 10 := hps p (by simp)
      have hsp : Matrix10x13 (spreadParent p.1 p.2.1 p.2.2) :=
        spreadParent_shape p.1 p.2.1 p.2.2 hpm
      have hacc2 : Matrix10x13 (zipOrMatrix acc (spreadParent p.1 p.2.1 p.2.2)) :=
        zipOrMatrix_shape _ _ hacc hsp
      rw [ih (zipOrMatrix acc (spreadParent p.1 p.2.1 p.2.2)) hacc2]
      · rw [matAt_zipOrMatrix acc (spreadParent p.1 p.2.1 p.2.2) hacc hsp row vertex hr]
        rw [laneBit_or]
        have hrow : row < p.2.2.length := by omega
        rw [laneBit_spreadParent_eq_inSeg_and p.1 p.2.1 p.2.2 row vertex lane hrow hv]
        rw [List.any_cons]
        rw [Bool.or_assoc]
      · intro q hq
        exact hps q (by simp [hq])


theorem any_inSeg_rowBit_eq_of_unique
    (ps : List (Nat × Nat × List Nat)) (s : Nat × Nat × List Nat)
    (row vertex lane : Nat)
    (hs : s ∈ ps)
    (hin : s.1 ≤ lane ∧ lane < s.1 + s.2.1)
    (huniq : ∀ t ∈ ps, t.1 ≤ lane ∧ lane < t.1 + t.2.1 → t = s) :
    ps.any (fun t => decide (t.1 ≤ lane ∧ lane < t.1 + t.2.1) &&
        (t.2.2.getD row 0).testBit vertex) =
      (s.2.2.getD row 0).testBit vertex := by
  cases hb : (s.2.2.getD row 0).testBit vertex
  · apply Bool.eq_false_of_not_eq_true
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨t, htps, ht⟩
    rw [Bool.and_eq_true] at ht
    rcases ht with ⟨hinside, hbit⟩
    have hin_t : t.1 ≤ lane ∧ lane < t.1 + t.2.1 := of_decide_eq_true hinside
    have hts : t = s := huniq t htps hin_t
    subst hts
    rw [hb] at hbit
    cases hbit
  · apply List.any_eq_true.mpr
    refine ⟨s, hs, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hin, hb⟩

theorem matAt_initial_zero (row vertex lane : Nat) (hr : row < 10) :
    laneBit (matAt (List.replicate 10 (List.replicate 13 0)) row vertex) lane = false := by
  unfold matAt laneBit
  rw [List.getD_eq_getElem _ [] (by simp [hr])]
  rw [List.getElem_replicate]
  by_cases hv : vertex < 13
  · rw [List.getD_eq_getElem _ 0 (by simp [hv])]
    rw [List.getElem_replicate]
    simp
  · rw [List.getD_eq_default _ 0 (by simp; omega)]
    simp

theorem laneBit_parentRows_of_unique_mem
    (ps : List (Nat × Nat × List Nat)) (s : Nat × Nat × List Nat)
    (row vertex lane : Nat)
    (hps : ∀ p ∈ ps, p.2.2.length = 10)
    (hs : s ∈ ps)
    (hr : row < 10) (hv : vertex < 13)
    (hin : s.1 ≤ lane ∧ lane < s.1 + s.2.1)
    (huniq : ∀ t ∈ ps, t.1 ≤ lane ∧ lane < t.1 + t.2.1 → t = s) :
    laneBit (matAt (parentRows ps) row vertex) lane =
      (s.2.2.getD row 0).testBit vertex := by
  unfold parentRows
  rw [laneBit_expandParentsGo_eq_or_any ps (List.replicate 10 (List.replicate 13 0))
      initial_shape hps row vertex lane hr hv]
  rw [any_inSeg_rowBit_eq_of_unique ps s row vertex lane hs hin huniq]
  rw [matAt_initial_zero row vertex lane hr]
  simp


def expandedRows (ps : List (Nat × Nat × List Nat)) (candrow : List Nat) : List (List Nat) :=
  parentRows ps ++ [candrow]

theorem matAt_expandedRows_parent
    (ps : List (Nat × Nat × List Nat)) (candrow : List Nat)
    (hps : ∀ p ∈ ps, p.2.2.length = 10)
    (row vertex : Nat) (hr : row < 10) :
    matAt (expandedRows ps candrow) row vertex = matAt (parentRows ps) row vertex := by
  unfold matAt expandedRows
  have hshape : Matrix10x13 (parentRows ps) := by
    unfold parentRows
    exact expandParentsGo_shape ps (List.replicate 10 (List.replicate 13 0)) initial_shape hps
  have hlen9 : (parentRows ps).length = 10 := hshape.1
  have hrp : row < (parentRows ps).length := by omega
  rw [List.getD_append (parentRows ps) [candrow] [] row hrp]

theorem matAt_expandedRows_candidate
    (ps : List (Nat × Nat × List Nat)) (candrow : List Nat)
    (hps : ∀ p ∈ ps, p.2.2.length = 10)
    (vertex : Nat) :
    matAt (expandedRows ps candrow) 10 vertex = (candrow.getD vertex 0) := by
  unfold matAt expandedRows
  have hshape : Matrix10x13 (parentRows ps) := by
    unfold parentRows
    exact expandParentsGo_shape ps (List.replicate 10 (List.replicate 13 0)) initial_shape hps
  have hlen0 : (parentRows ps).length = 10 := hshape.1
  have hle : (parentRows ps).length ≤ 10 := by omega
  rw [List.getD_append_right (parentRows ps) [candrow] [] 10 hle]
  have hlen : (parentRows ps).length = 10 := hshape.1
  rw [hlen]
  simp

/-- Lane-local decoded row set directly from one matrix row. -/
def rowSetAt (m : List (List Nat)) (row lane : Nat) : Finset (Fin 13) :=
  Finset.univ.filter fun x => (matAt m row x.val).testBit lane

/-- Lane-local decoded row set of a scalar row mask. -/
def maskSet13 (mask : Nat) : Finset (Fin 13) :=
  Finset.univ.filter fun x => mask.testBit x.val

theorem rowSetAt_expandedRows_parent_of_unique_mem
    (ps : List (Nat × Nat × List Nat)) (s : Nat × Nat × List Nat) (candrow : List Nat)
    (row lane : Nat)
    (hps : ∀ p ∈ ps, p.2.2.length = 10)
    (hs : s ∈ ps)
    (hr : row < 10)
    (hin : s.1 ≤ lane ∧ lane < s.1 + s.2.1)
    (huniq : ∀ t ∈ ps, t.1 ≤ lane ∧ lane < t.1 + t.2.1 → t = s) :
    rowSetAt (expandedRows ps candrow) row lane = maskSet13 (s.2.2.getD row 0) := by
  ext x
  unfold rowSetAt maskSet13
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [matAt_expandedRows_parent ps candrow hps row x.val hr]
  have hb := laneBit_parentRows_of_unique_mem ps s row x.val lane hps hs hr x.isLt hin huniq
  unfold laneBit at hb
  rw [hb]

theorem rowSetAt_expandedRows_candidate
    (ps : List (Nat × Nat × List Nat)) (candrow : List Nat)
    (hps : ∀ p ∈ ps, p.2.2.length = 10)
    (lane : Nat) :
    rowSetAt (expandedRows ps candrow) 10 lane =
      Finset.univ.filter fun (x : Fin 13) => (candrow.getD x.val 0).testBit lane := by
  ext x
  unfold rowSetAt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [matAt_expandedRows_candidate ps candrow hps x.val]


theorem fin11_image_eq_insert_last {α : Type*} [DecidableEq α] (f : Fin 11 → α) :
    (Finset.univ.image f) =
      insert (f ⟨10, by decide⟩)
        (Finset.univ.image fun i : Fin 10 => f i.castSucc) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨j, _, rfl⟩
    by_cases hj : j.val < 10
    · rw [Finset.mem_insert]
      right
      rw [Finset.mem_image]
      refine ⟨⟨j.val, hj⟩, Finset.mem_univ _, ?_⟩
      congr 1
    · have hj10 : j.val = 10 := by
        have hlt : j.val < 11 := j.isLt
        omega
      rw [Finset.mem_insert]
      left
      congr 1
      ext
      exact hj10
  · intro hx
    rw [Finset.mem_insert] at hx
    rw [Finset.mem_image]
    cases hx with
    | inl hx =>
        refine ⟨⟨10, by decide⟩, Finset.mem_univ _, ?_⟩
        exact hx.symm
    | inr hx =>
        rw [Finset.mem_image] at hx
        rcases hx with ⟨i, _, hi⟩
        refine ⟨i.castSucc, Finset.mem_univ _, ?_⟩
        exact hi

/-- All eleven lane-local rows of an expanded fixed-width terminal input, as an unordered family. -/
def rowFamily11 (m : List (List Nat)) (lane : Nat) : Finset (Finset (Fin 13)) :=
  Finset.univ.image fun i : Fin 11 => rowSetAt m i.val lane

/-- The exact production expansion reflects, at any lane covered by a unique parent
segment, to the unordered family of the nine scalar parent rows plus the candidate row.
No ordering of rows is used or required. -/
theorem rowFamily11_expandedRows_eq_insert_candidate
    (ps : List (Nat × Nat × List Nat)) (s : Nat × Nat × List Nat) (candrow : List Nat)
    (lane : Nat)
    (hps : ∀ p ∈ ps, p.2.2.length = 10)
    (hs : s ∈ ps)
    (hin : s.1 ≤ lane ∧ lane < s.1 + s.2.1)
    (huniq : ∀ t ∈ ps, t.1 ≤ lane ∧ lane < t.1 + t.2.1 → t = s) :
    rowFamily11 (expandedRows ps candrow) lane =
      insert (Finset.univ.filter fun (x : Fin 13) => (candrow.getD x.val 0).testBit lane)
        (Finset.univ.image fun i : Fin 10 =>
          maskSet13 (s.2.2.getD i.val 0)) := by
  unfold rowFamily11
  rw [fin11_image_eq_insert_last (fun i : Fin 11 =>
    rowSetAt (expandedRows ps candrow) i.val lane)]
  rw [rowSetAt_expandedRows_candidate ps candrow hps lane]
  have himg :
      (Finset.univ.image fun i : Fin 10 =>
          rowSetAt (expandedRows ps candrow) i.castSucc.val lane) =
        (Finset.univ.image fun i : Fin 10 =>
          maskSet13 (s.2.2.getD i.val 0)) := by
    ext B
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · intro hB
      rcases hB with ⟨i, _, rfl⟩
      refine ⟨i, Finset.mem_univ _, ?_⟩
      have hrow := rowSetAt_expandedRows_parent_of_unique_mem ps s candrow i.val lane
        hps hs i.isLt hin huniq
      simpa using hrow.symm
    · intro hB
      rcases hB with ⟨i, _, rfl⟩
      refine ⟨i, Finset.mem_univ _, ?_⟩
      have hrow := rowSetAt_expandedRows_parent_of_unique_mem ps s candrow i.val lane
        hps hs i.isLt hin huniq
      simpa using hrow
  rw [himg]

/-- Padding-tolerant form of the production expansion theorem.  Zero scalar masks may
be used as inactive parent-row padding; they are erased from the semantic row family.
The candidate itself must be nonempty, as it is for all scan candidates. -/
theorem rowFamily11_expandedRows_eraseEmpty_eq_insert_candidate
    (ps : List (Nat × Nat × List Nat)) (s : Nat × Nat × List Nat) (candrow : List Nat)
    (lane : Nat)
    (hps : ∀ p ∈ ps, p.2.2.length = 10)
    (hs : s ∈ ps)
    (hin : s.1 ≤ lane ∧ lane < s.1 + s.2.1)
    (huniq : ∀ t ∈ ps, t.1 ≤ lane ∧ lane < t.1 + t.2.1 → t = s)
    (hcand : (Finset.univ.filter fun (x : Fin 13) => (candrow.getD x.val 0).testBit lane) ≠ ∅) :
    (rowFamily11 (expandedRows ps candrow) lane).erase ∅ =
      insert (Finset.univ.filter fun (x : Fin 13) => (candrow.getD x.val 0).testBit lane)
        ((Finset.univ.image fun i : Fin 10 =>
          maskSet13 (s.2.2.getD i.val 0)).erase ∅) := by
  rw [rowFamily11_expandedRows_eq_insert_candidate ps s candrow lane hps hs hin huniq]
  exact Finset.erase_insert_of_ne hcand


end ParentSegmentProd




