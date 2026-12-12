import BitplaneWindowEquality

namespace BitplaneFamilySetEquality

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic BitplaneLaneGeometry
open BitplanePlaneInput BitplaneWindowEquality

def indexPairsL (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range' (i+1) (n-i-1)).map fun j => (i,j)

/-- Exactly-one selector plane.  For the set-equality bridge below we only need its
positive consequence: at least one selector is true in every valid lane. -/
def exactlyOnePlane (full : Nat) (sels : List Nat) : Nat :=
  (foldOr sels) &&& bn full (foldOr ((indexPairsL sels.length).map fun ij =>
    (sels.getD ij.1 0) &&& (sels.getD ij.2 0)))

/-- Unordered row-set equality test.  Every row on either side must have an equal row
on the other side.  Multiplicities are intentionally ignored because the semantic
objects are finite sets of lines. -/
def familySetEqPlane (full : Nat) (rows1 rows2 : List (List Nat)) : Nat :=
  let rowOK := foldAnd full (rows1.map fun r1 =>
    exactlyOnePlane full (rows2.map fun r2 => lineEqPlane full r1 r2))
  let colOK := foldAnd full (rows2.map fun r2 =>
    exactlyOnePlane full (rows1.map fun r1 => lineEqPlane full r1 r2))
  rowOK &&& colOK

theorem exists_selector_of_laneBit_exactlyOnePlane
    {width lane : Nat} (hl : lane < width) {sels : List Nat}
    (h : laneBit (exactlyOnePlane (fullMask width) sels) lane = true) :
    ∃ x ∈ sels, laneBit x lane = true := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold exactlyOnePlane at h
  rw [laneBit_land] at h
  rw [Bool.and_eq_true] at h
  have hor : laneBit (foldOr sels) lane = true := h.1
  rw [laneBit_foldOr] at hor
  exact List.any_eq_true.mp hor

theorem row_match_of_laneBit_familySetEqPlane
    {width lane : Nat} (hl : lane < width)
    {rows1 rows2 : List (List Nat)} {r1 : List Nat}
    (hr1 : r1 ∈ rows1)
    (h : laneBit (familySetEqPlane (fullMask width) rows1 rows2) lane = true) :
    ∃ r2 ∈ rows2, laneLine r1 lane = laneLine r2 lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold familySetEqPlane at h
  rw [laneBit_land] at h
  rw [Bool.and_eq_true] at h
  have hboth := h
  have hrow : laneBit (foldAnd (fullMask width)
      (rows1.map fun a =>
        exactlyOnePlane (fullMask width)
          (rows2.map fun r2 => lineEqPlane (fullMask width) a r2))) lane = true := hboth.1
  rw [laneBit_foldAnd _ hf] at hrow
  have hm1 : exactlyOnePlane (fullMask width)
      (rows2.map fun r2 => lineEqPlane (fullMask width) r1 r2) ∈
      (rows1.map fun a =>
        exactlyOnePlane (fullMask width)
          (rows2.map fun r2 => lineEqPlane (fullMask width) a r2)) :=
    List.mem_map.mpr ⟨r1, hr1, rfl⟩
  have hsel : laneBit (exactlyOnePlane (fullMask width)
      (rows2.map fun r2 => lineEqPlane (fullMask width) r1 r2)) lane = true :=
    (List.all_eq_true.mp hrow) _ hm1
  rcases exists_selector_of_laneBit_exactlyOnePlane hl hsel with ⟨x,hxmem,hxtrue⟩
  rcases List.mem_map.mp hxmem with ⟨r2,hr2,rfl⟩
  exact ⟨r2,hr2,(lineEqPlane_correct hl r1 r2).mp hxtrue⟩

theorem col_match_of_laneBit_familySetEqPlane
    {width lane : Nat} (hl : lane < width)
    {rows1 rows2 : List (List Nat)} {r2 : List Nat}
    (hr2 : r2 ∈ rows2)
    (h : laneBit (familySetEqPlane (fullMask width) rows1 rows2) lane = true) :
    ∃ r1 ∈ rows1, laneLine r1 lane = laneLine r2 lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  unfold familySetEqPlane at h
  rw [laneBit_land] at h
  rw [Bool.and_eq_true] at h
  have hcol : laneBit (foldAnd (fullMask width)
      (rows2.map fun b =>
        exactlyOnePlane (fullMask width)
          (rows1.map fun a => lineEqPlane (fullMask width) a b))) lane = true := h.2
  rw [laneBit_foldAnd _ hf] at hcol
  have hm2 : exactlyOnePlane (fullMask width)
      (rows1.map fun r1 => lineEqPlane (fullMask width) r1 r2) ∈
      (rows2.map fun b =>
        exactlyOnePlane (fullMask width)
          (rows1.map fun r1 => lineEqPlane (fullMask width) r1 b)) :=
    List.mem_map.mpr ⟨r2, hr2, rfl⟩
  have hsel : laneBit (exactlyOnePlane (fullMask width)
      (rows1.map fun r1 => lineEqPlane (fullMask width) r1 r2)) lane = true :=
    (List.all_eq_true.mp hcol) _ hm2
  rcases exists_selector_of_laneBit_exactlyOnePlane hl hsel with ⟨x,hxmem,hxtrue⟩
  rcases List.mem_map.mp hxmem with ⟨r1,hr1,rfl⟩
  exact ⟨r1,hr1,(lineEqPlane_correct hl r1 r2).mp hxtrue⟩

/-- Lane-wise unordered equality of the encoded mask families. -/
theorem masksAtPlanes_toFinset_eq_of_laneBit_familySetEqPlane
    {width lane : Nat} (hl : lane < width)
    {rows1 rows2 : List (List Nat)}
    (h : laneBit (familySetEqPlane (fullMask width) rows1 rows2) lane = true) :
    (masksAtPlanes rows1 lane).toFinset = (masksAtPlanes rows2 lane).toFinset := by
  apply Finset.ext
  intro m
  constructor
  · intro hm
    rw [List.mem_toFinset] at hm ⊢
    rcases List.mem_map.mp hm with ⟨r1,hr1,rfl⟩
    rcases row_match_of_laneBit_familySetEqPlane hl hr1 h with ⟨r2,hr2,hline⟩
    apply List.mem_map.mpr
    refine ⟨r2,hr2,?_⟩
    rw [hline]
  · intro hm
    rw [List.mem_toFinset] at hm ⊢
    rcases List.mem_map.mp hm with ⟨r2,hr2,rfl⟩
    rcases col_match_of_laneBit_familySetEqPlane hl hr2 h with ⟨r1,hr1,hline⟩
    apply List.mem_map.mpr
    refine ⟨r1,hr1,?_⟩
    rw [hline]

#print axioms BitplaneFamilySetEquality.masksAtPlanes_toFinset_eq_of_laneBit_familySetEqPlane


/-- Lane-wise unordered equality of the row-line families themselves (without first
encoding them as masks). -/
theorem laneLines_toFinset_eq_of_laneBit_familySetEqPlane
    {width lane : Nat} (hl : lane < width)
    {rows1 rows2 : List (List Nat)}
    (h : laneBit (familySetEqPlane (fullMask width) rows1 rows2) lane = true) :
    (rows1.map fun lv => laneLine lv lane).toFinset =
      (rows2.map fun lv => laneLine lv lane).toFinset := by
  apply Finset.ext
  intro m
  constructor
  · intro hm
    rw [List.mem_toFinset] at hm ⊢
    rcases List.mem_map.mp hm with ⟨r1,hr1,rfl⟩
    rcases row_match_of_laneBit_familySetEqPlane hl hr1 h with ⟨r2,hr2,hline⟩
    apply List.mem_map.mpr
    exact ⟨r2,hr2,hline.symm⟩
  · intro hm
    rw [List.mem_toFinset] at hm ⊢
    rcases List.mem_map.mp hm with ⟨r2,hr2,rfl⟩
    rcases col_match_of_laneBit_familySetEqPlane hl hr2 h with ⟨r1,hr1,hline⟩
    apply List.mem_map.mpr
    exact ⟨r1,hr1,hline⟩

#print axioms BitplaneFamilySetEquality.laneLines_toFinset_eq_of_laneBit_familySetEqPlane

end BitplaneFamilySetEquality
