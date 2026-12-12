import BitplaneBatchInput

namespace BitplanePlaneInput

open BitplaneLaneGeometry BitplaneMaskLaneInput BitplaneMaskBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4
open E19Atomic E19AtomicMask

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

/-- Equality plane of two rows of vertex planes. -/
def lineEqPlane (full : Nat) (lv1 lv2 : List Nat) : Nat :=
  foldAnd full ((List.range 13).map fun v =>
    eqPlane full (lv1.getD v 0) (lv2.getD v 0))

theorem lineEqPlane_correct {width lane : Nat} (hl : lane < width)
    (lv1 lv2 : List Nat) :
    laneBit (lineEqPlane (fullMask width) lv1 lv2) lane = true ↔
      laneLine lv1 lane = laneLine lv2 lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  rw [lineEqPlane, laneBit_foldAnd _ hf, List.all_map, List.all_eq_true]
  constructor
  · intro h
    apply Finset.ext
    intro v
    have hv := h v.val (List.mem_range.mpr v.isLt)
    change laneBit (eqPlane (fullMask width) (lv1.getD v.val 0) (lv2.getD v.val 0)) lane = true at hv
    rw [laneBit_eqPlane hf] at hv
    have hbeq : laneBit (lv1.getD v.val 0) lane = laneBit (lv2.getD v.val 0) lane :=
      beq_iff_eq.mp hv
    rw [mem_laneLine, mem_laneLine, hbeq]
  · intro hline x hx
    have hv13 : x < 13 := List.mem_range.mp hx
    let v : Fin 13 := ⟨x, hv13⟩
    have hm := Finset.ext_iff.mp hline v
    rw [mem_laneLine, mem_laneLine] at hm
    have hb : laneBit (lv1.getD x 0) lane = laneBit (lv2.getD x 0) lane :=
      Bool.eq_iff_iff.mpr hm
    change laneBit (eqPlane (fullMask width) (lv1.getD x 0) (lv2.getD x 0)) lane = true
    rw [laneBit_eqPlane hf]
    exact beq_iff_eq.mpr hb

/-- One equality plane for every unordered pair of rows. -/
def rowEqPlanes (full : Nat) (rows : List (List Nat)) : List Nat :=
  (E19Atomic.pairIndices rows.length).map fun ij =>
    lineEqPlane full (rows.getD ij.1 []) (rows.getD ij.2 [])

/-- Plane whose ones are lanes containing a duplicated row. -/
def duplicatePlane (full : Nat) (rows : List (List Nat)) : Nat :=
  foldOr (rowEqPlanes full rows)

theorem laneBit_rowEqPlane_false_of_duplicate_zero
    (rows : List (List Nat)) {width lane i j : Nat}
    (hzero : duplicatePlane (fullMask width) rows = 0)
    (hij : i < j) (hj : j < rows.length) :
    laneBit (lineEqPlane (fullMask width)
      (rows.getD i []) (rows.getD j [])) lane = false := by
  have hp : (i, j) ∈ E19Atomic.pairIndices rows.length :=
    E19AtomicMask.mem_pairIndices.mpr ⟨hij, hj⟩
  unfold duplicatePlane at hzero
  have hz := laneBit_false_of_eq_zero _ lane hzero
  rw [laneBit_foldOr] at hz
  unfold rowEqPlanes at hz
  rw [List.any_map] at hz
  have htarget : laneBit (lineEqPlane (fullMask width)
      (rows.getD i []) (rows.getD j [])) lane = true → False := by
    intro ht
    have hany : ((E19Atomic.pairIndices rows.length).any fun ij =>
        laneBit (lineEqPlane (fullMask width)
          (rows.getD ij.1 []) (rows.getD ij.2 [])) lane) = true := by
      apply List.any_eq_true.mpr
      refine ⟨(i,j), hp, ?_⟩
      exact ht
    have hanycomp :
        ((E19Atomic.pairIndices rows.length).any
          ((fun x => laneBit x lane) ∘ fun ij =>
            lineEqPlane (fullMask width) (rows.getD ij.1 []) (rows.getD ij.2 []))) = true := hany
    rw [hanycomp] at hz
    cases hz
  cases hb : laneBit (lineEqPlane (fullMask width)
    (rows.getD i []) (rows.getD j [])) lane
  · rfl
  · exact False.elim (htarget hb)

/-- Rows represented directly by vertex planes.  The scalar masks used by the semantic
bridge are not inputs: they are the encoded lane lines, so input consistency is by
construction. -/
def masksAtPlanes (rows : List (List Nat)) (lane : Nat) : List Nat :=
  rows.map fun lv => encode (laneLine lv lane)

theorem maskConsistent_planes (rows : List (List Nat)) (lane : Nat) :
    List.Forall₂ (fun lv mask => ∀ v : Fin 13,
      laneBit (lv.getD v.val 0) lane = mask.testBit v.val)
      rows (masksAtPlanes rows lane) := by
  induction rows with
  | nil => simp [masksAtPlanes]
  | cons lv rows ih =>
      simp only [masksAtPlanes, List.map_cons]
      constructor
      · intro v
        have hb := E19AtomicMask.testBit_encode (laneLine lv lane) v
        rw [mem_laneLine] at hb
        exact Bool.eq_iff_iff.mpr hb.symm
      · exact ih

theorem masksBounded_planes (rows : List (List Nat)) (lane : Nat) :
    ∀ m ∈ masksAtPlanes rows lane, m < 8192 := by
  intro m hm
  unfold masksAtPlanes at hm
  rcases List.mem_map.mp hm with ⟨lv, hlv, rfl⟩
  have h := E19AtomicMask.encode_lt (laneLine lv lane)
  norm_num at h ⊢
  exact h

theorem nodup_masksAtPlanes_of_duplicate_zero {width lane : Nat} (hl : lane < width)
    (rows : List (List Nat))
    (hzero : duplicatePlane (fullMask width) rows = 0) :
    (masksAtPlanes rows lane).Nodup := by
  rw [masksAtPlanes]
  rw [List.nodup_iff_injective_get]
  intro i j hij
  have hiL : i.val < rows.length := by
    have := i.isLt
    simpa using this
  have hjL : j.val < rows.length := by
    have := j.isLt
    simpa using this
  have hgetenc : encode (laneLine rows[i.val] lane) = encode (laneLine rows[j.val] lane) := by
    have hiM : i.val < (rows.map fun lv => encode (laneLine lv lane)).length := i.isLt
    have hjM : j.val < (rows.map fun lv => encode (laneLine lv lane)).length := j.isLt
    calc
      encode (laneLine rows[i.val] lane)
          = (rows.map fun lv => encode (laneLine lv lane))[i.val] := by
              symm
              exact List.getElem_map _
      _ = (rows.map fun lv => encode (laneLine lv lane))[j.val] := hij
      _ = encode (laneLine rows[j.val] lane) := List.getElem_map _
  have hijlines0 : laneLine rows[i.val] lane = laneLine rows[j.val] lane := by
    have hget := congrArg (decode 13) hgetenc
    rw [decode_encode, decode_encode] at hget
    exact hget
  have hid : rows.getD i.val [] = rows[i.val] := List.getD_eq_getElem rows [] hiL
  have hjd : rows.getD j.val [] = rows[j.val] := List.getD_eq_getElem rows [] hjL
  have hijlines : laneLine (rows.getD i.val []) lane = laneLine (rows.getD j.val []) lane := by
    rw [hid, hjd]
    exact hijlines0
  by_cases heq : i.val = j.val
  · exact Fin.ext heq
  · exfalso
    have hne : i.val ≠ j.val := heq
    cases lt_or_gt_of_ne hne with
    | inl hlt =>
        have hz := laneBit_rowEqPlane_false_of_duplicate_zero (lane := lane) rows hzero hlt hjL
        have ht := (lineEqPlane_correct hl (rows.getD i.val []) (rows.getD j.val [])).mpr hijlines
        rw [ht] at hz
        cases hz
    | inr hgt =>
        have hz := laneBit_rowEqPlane_false_of_duplicate_zero (lane := lane) rows hzero hgt hiL
        have hlinesymm := hijlines.symm
        have ht := (lineEqPlane_correct hl (rows.getD j.val []) (rows.getD i.val [])).mpr hlinesymm
        rw [ht] at hz
        cases hz

/-- Constructor for the existing semantic batch-input interface directly from planes.
It requires only the executable duplicate-plane validation; no scalar mask stream is
needed as trusted input. -/
def ofRows (width : Nat) (rows : List (List Nat))
    (hnodup : duplicatePlane (fullMask width) rows = 0) : BitplaneBatchInput.BatchInput where
  width := width
  lineVertexPlanes := rows
  masksAt := fun lane => masksAtPlanes rows lane.val
  maskConsistent := fun lane => maskConsistent_planes rows lane.val
  masksBounded := fun lane => masksBounded_planes rows lane.val
  masksNodup := fun lane =>
    nodup_masksAtPlanes_of_duplicate_zero lane.isLt rows hnodup

#print axioms BitplanePlaneInput.lineEqPlane_correct
#print axioms BitplanePlaneInput.nodup_masksAtPlanes_of_duplicate_zero
#print axioms BitplanePlaneInput.ofRows

end BitplanePlaneInput
