import BitplanePlaneInput

namespace BitplaneWindowEquality

open BitplaneCount4 BitplaneCompare4 BitplaneLaneGeometry BitplanePlaneInput

/-- Shift every vertex plane right by `s` lane positions. -/
def shiftPlanes (s : Nat) (lv : List Nat) : List Nat :=
  lv.map fun x => x >>> s

/-- Shift every row of a plane-encoded family. -/
def shiftRows (s : Nat) (rows : List (List Nat)) : List (List Nat) :=
  rows.map (shiftPlanes s)

theorem laneLine_shiftPlanes (lv : List Nat) (lane s : Nat) :
    laneLine (shiftPlanes s lv) lane = laneLine lv (lane + s) := by
  apply Finset.ext
  intro v
  rw [mem_laneLine, mem_laneLine]
  have hg : (shiftPlanes s lv).getD v.val 0 = (lv.getD v.val 0) >>> s := by
    unfold shiftPlanes
    simpa using List.getD_map lv 0 (fun x => x >>> s)
  rw [hg]
  unfold laneBit
  rw [Nat.testBit_shiftRight, Nat.add_comm]

/-- Lane-wise equality of two plane-encoded families, compared row-slot by row-slot. -/
def familyEqPlane (full : Nat) (rows1 rows2 : List (List Nat)) : Nat :=
  foldAnd full ((List.range (max rows1.length rows2.length)).map fun i =>
    lineEqPlane full (rows1.getD i []) (rows2.getD i []))

theorem laneBit_familyEqPlane {width lane : Nat} (hl : lane < width)
    (rows1 rows2 : List (List Nat)) :
    laneBit (familyEqPlane (fullMask width) rows1 rows2) lane = true ↔
      ∀ i < max rows1.length rows2.length,
        laneLine (rows1.getD i []) lane = laneLine (rows2.getD i []) lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  rw [familyEqPlane, laneBit_foldAnd _ hf, List.all_map, List.all_eq_true]
  constructor
  · intro h i hi
    have hr := h i (List.mem_range.mpr hi)
    exact (lineEqPlane_correct hl (rows1.getD i []) (rows2.getD i [])).mp hr
  · intro h x hx
    have hi : x < max rows1.length rows2.length := List.mem_range.mp hx
    exact (lineEqPlane_correct hl (rows1.getD x []) (rows2.getD x [])).mpr (h x hi)

theorem masksAtPlanes_eq_of_laneBit_familyEqPlane {width lane : Nat} (hl : lane < width)
    {rows1 rows2 : List (List Nat)}
    (hlen : rows1.length = rows2.length)
    (heq : laneBit (familyEqPlane (fullMask width) rows1 rows2) lane = true) :
    masksAtPlanes rows1 lane = masksAtPlanes rows2 lane := by
  have hall := (laneBit_familyEqPlane hl rows1 rows2).mp heq
  apply List.ext_getElem
  · simp [masksAtPlanes, hlen]
  · intro i h1 h2
    have hi1rows : i < rows1.length := by
      simpa [masksAtPlanes] using h1
    have hi2rows : i < rows2.length := by
      simpa [masksAtPlanes] using h2
    have himax : i < max rows1.length rows2.length := by
      rw [hlen, max_self]
      exact hi2rows
    have hline := hall i himax
    have hq1 : rows1.getD i [] = rows1[i] := List.getD_eq_getElem rows1 [] hi1rows
    have hq2 : rows2.getD i [] = rows2[i] := List.getD_eq_getElem rows2 [] hi2rows
    rw [hq1, hq2] at hline
    simp [masksAtPlanes, hline]

#print axioms BitplaneWindowEquality.laneLine_shiftPlanes
#print axioms BitplaneWindowEquality.laneBit_familyEqPlane
#print axioms BitplaneWindowEquality.masksAtPlanes_eq_of_laneBit_familyEqPlane

/-- Reference-edge equality test: shift the query/child planes right by `d` lanes and
compare them row-slot by row-slot with the target/catalog planes. -/
def referenceEqPlane (full d : Nat) (queryRows targetRows : List (List Nat)) : Nat :=
  familyEqPlane full (shiftRows d queryRows) targetRows

theorem masksAtPlanes_shift_eq_of_laneBit_referenceEqPlane {width lane d : Nat}
    (hl : lane < width)
    {queryRows targetRows : List (List Nat)}
    (hlen : queryRows.length = targetRows.length)
    (heq : laneBit (referenceEqPlane (fullMask width) d queryRows targetRows) lane = true) :
    masksAtPlanes queryRows (lane + d) = masksAtPlanes targetRows lane := by
  have hlen2 : (shiftRows d queryRows).length = targetRows.length := by
    simp [shiftRows, hlen]
  have hf : laneBit (familyEqPlane (fullMask width) (shiftRows d queryRows) targetRows) lane = true := heq
  have hall := (laneBit_familyEqPlane hl (shiftRows d queryRows) targetRows).mp hf
  apply List.ext_getElem
  · simp [masksAtPlanes, hlen]
  · intro i h1 h2
    have hiq : i < queryRows.length := by
      simpa [masksAtPlanes] using h1
    have hit : i < targetRows.length := by
      simpa [masksAtPlanes] using h2
    have his : i < (shiftRows d queryRows).length := by
      simp [shiftRows, hiq]
    have himax : i < max (shiftRows d queryRows).length targetRows.length := by
      rw [hlen2, max_self]
      exact hit
    have hline := hall i himax
    have hq1 : (shiftRows d queryRows).getD i [] = (shiftRows d queryRows)[i] :=
      List.getD_eq_getElem _ [] his
    have hq2 : targetRows.getD i [] = targetRows[i] :=
      List.getD_eq_getElem _ [] hit
    rw [hq1, hq2] at hline
    have hrowshift : (shiftRows d queryRows)[i] = shiftPlanes d queryRows[i] := by
      simp [shiftRows]
    rw [hrowshift, laneLine_shiftPlanes] at hline
    simp [masksAtPlanes, hline]

#print axioms BitplaneWindowEquality.masksAtPlanes_shift_eq_of_laneBit_referenceEqPlane

end BitplaneWindowEquality
