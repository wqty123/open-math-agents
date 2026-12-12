import E19m.PermutationMatrixCore

/-!
Executable validators for lane-wise permutation matrices.

The semantic core is in `PermutationMatrixCore`; this module supplies kernel-evaluable
list validators so generated artifacts do not need thousands of individually elaborated
`fin_cases` subgoals.
-/

namespace E19PermutationMatrixCompute

open E19PlaneGeometry
open E19PlanePermutationBridge
open E19PermutationMatrixCore

/-- Positional pairwise plane-disjointness validator. -/
def pairwiseDisjointBits : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (Nat.land x y = 0)) && pairwiseDisjointBits xs

theorem pairwiseDisjointBits_sound {xs : List Nat} :
    pairwiseDisjointBits xs = true →
      xs.Pairwise (fun a b => Nat.land a b = 0) := by
  induction xs with
  | nil =>
      intro _h
      simp
  | cons x xs ih =>
      intro h
      simp only [pairwiseDisjointBits, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hx,hxs⟩ := h
      rw [List.pairwise_cons]
      constructor
      · intro a ha
        exact of_decide_eq_true (hx a ha)
      · exact ih hxs

/-- Validate every row of a 13×13 plane matrix as positionally pairwise disjoint. -/
def rowsDisjointBits (peq : Fin 13 → Fin 13 → Nat) : Bool :=
  vertices13.all fun x =>
    pairwiseDisjointBits (vertices13.map fun y => peq x y)

/-- Validate every column of a 13×13 plane matrix as positionally pairwise disjoint. -/
def columnsDisjointBits (peq : Fin 13 → Fin 13 → Nat) : Bool :=
  vertices13.all fun y =>
    pairwiseDisjointBits (vertices13.map fun x => peq x y)

private theorem finRange_index_val (y : Fin 13) :
    vertices13[y.val]'(by simp [vertices13]) = y := by
  unfold vertices13
  rw [List.getElem_finRange]
  exact Fin.ext rfl

private theorem map_peq_row_index (peq : Fin 13 → Fin 13 → Nat) (x y : Fin 13) :
    (vertices13.map fun z => peq x z)[y.val]'(by simp [vertices13]) = peq x y := by
  rw [List.getElem_map]
  exact congrArg (peq x) (finRange_index_val y)

private theorem map_peq_col_index (peq : Fin 13 → Fin 13 → Nat) (x y : Fin 13) :
    (vertices13.map fun z => peq z y)[x.val]'(by simp [vertices13]) = peq x y := by
  rw [List.getElem_map]
  exact congrArg (fun z => peq z y) (finRange_index_val x)

theorem disjoint_entry_of_pairwise {xs : List Nat}
    (h : xs.Pairwise (fun a b => Nat.land a b = 0))
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    Nat.land xs[i] xs[j] = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (List.pairwise_iff_getElem.mp h) i j hi hj hlt
  · have hz := (List.pairwise_iff_getElem.mp h) j i hj hi hgt
    have hcomm : Nat.land xs[i] xs[j] = Nat.land xs[j] xs[i] := Nat.land_comm _ _
    rw [hcomm]
    exact hz

theorem rowDisjointPlanes_of_bits (peq : Fin 13 → Fin 13 → Nat)
    (h : rowsDisjointBits peq = true) : rowDisjointPlanes peq := by
  intro x y z hne
  simp only [rowsDisjointBits, List.all_eq_true] at h
  have hx := h x (List.mem_finRange x)
  have hpw := pairwiseDisjointBits_sound hx
  let xs := vertices13.map fun w => peq x w
  have hy : y.val < xs.length := by simp [xs, vertices13]
  have hz : z.val < xs.length := by simp [xs, vertices13]
  have hvalne : y.val ≠ z.val := by
    intro hv
    exact hne (Fin.ext hv)
  have hd : Nat.land xs[y.val] xs[z.val] = 0 :=
    disjoint_entry_of_pairwise hpw hy hz hvalne
  rwa [map_peq_row_index peq x y, map_peq_row_index peq x z] at hd

theorem columnDisjointPlanes_of_bits (peq : Fin 13 → Fin 13 → Nat)
    (h : columnsDisjointBits peq = true) : columnDisjointPlanes peq := by
  intro y x z hne
  simp only [columnsDisjointBits, List.all_eq_true] at h
  have hy := h y (List.mem_finRange y)
  have hpw := pairwiseDisjointBits_sound hy
  let xs := vertices13.map fun w => peq w y
  have hxb : x.val < xs.length := by simp [xs, vertices13]
  have hzb : z.val < xs.length := by simp [xs, vertices13]
  have hvalne : x.val ≠ z.val := by
    intro hv
    exact hne (Fin.ext hv)
  have hd : Nat.land xs[x.val] xs[z.val] = 0 :=
    disjoint_entry_of_pairwise hpw hxb hzb hvalne
  rwa [map_peq_col_index peq x y, map_peq_col_index peq z y] at hd

/-- Validate row coverage plane equalities directly. -/
def rowsCoveredBits (peq : Fin 13 → Fin 13 → Nat) (ones : Nat) : Bool :=
  vertices13.all fun x => decide (foldOr vertices13 (peq x) = ones)

theorem rowCoveredPlanes_of_bits (peq : Fin 13 → Fin 13 → Nat) (ones : Nat)
    (h : rowsCoveredBits peq ones = true) : rowCoveredPlanes peq ones := by
  intro x
  simp only [rowsCoveredBits, List.all_eq_true] at h
  exact of_decide_eq_true (h x (List.mem_finRange x))

/-- One executable matrix validator bundle. -/
def permutationPlanesOK (peq : Fin 13 → Fin 13 → Nat) (ones : Nat) : Bool :=
  rowsCoveredBits peq ones && rowsDisjointBits peq && columnsDisjointBits peq

theorem permPlanesAt_of_permutationPlanesOK (peq : Fin 13 → Fin 13 → Nat) (ones lane : Nat)
    (hones : ones.testBit lane = true) (h : permutationPlanesOK peq ones = true) :
    PermPlanesAt peq lane (equivOfMatrixAt peq lane
      (matrixFactsAt_of_planes peq ones lane hones
        (rowCoveredPlanes_of_bits peq ones (by
          simp only [permutationPlanesOK, Bool.and_eq_true] at h
          exact h.1.1))
        (rowDisjointPlanes_of_bits peq (by
          simp only [permutationPlanesOK, Bool.and_eq_true] at h
          exact h.1.2))
        (columnDisjointPlanes_of_bits peq (by
          simp only [permutationPlanesOK, Bool.and_eq_true] at h
          exact h.2)))) :=
  equivOfMatrixAt_correct peq lane _

#print axioms permPlanesAt_of_permutationPlanesOK

end E19PermutationMatrixCompute
