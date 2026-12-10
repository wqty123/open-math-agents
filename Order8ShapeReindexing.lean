import Order8RowIntegration
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-!
# Shape reindexing for the order-8 exact-cover certificate

This artifact closes the shape-accumulator reindexing layer.  It proves that the packed
shape sum over the row-indexed geometric cover is the fiber-weighted count polynomial, that
its coordinates are the nine semantic shape-fiber counts, and that exceptional count vectors
instantiate the kernel targets.
-/

namespace Order8BitDFS
open E19Order8CoverCounting

theorem rowOfCliqueTotal_injOn_valid (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    Set.InjOn rowOfCliqueTotal ↑F := by
  intro C hC D hD hrow
  have hclC : isCliqueMask (vertexMaskOfFinset C) = true :=
    (isCliqueMask_vertexMask_iff_isOrder8Clique C).mpr (hclique C hC)
  have hclD : isCliqueMask (vertexMaskOfFinset D) = true :=
    (isCliqueMask_vertexMask_iff_isOrder8Clique D).mpr (hclique D hD)
  rw [rowOfCliqueTotal_eq_rowOfClique C (hsize C hC).1 (hsize C hC).2 hclC,
    rowOfCliqueTotal_eq_rowOfClique D (hsize D hD).1 (hsize D hD).2 hclD] at hrow
  exact rowOfClique_eq_implies_clique_eq hrow

theorem sum_rowIndexedFamily (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (f : Fin 79 → Nat) :
    ∑ r ∈ rowIndexedFamily F, f r = ∑ C ∈ F, f (rowOfCliqueTotal C) := by
  exact Finset.sum_image (rowOfCliqueTotal_injOn_valid F hclique hsize)

#print axioms sum_rowIndexedFamily
end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting

def shapeIndexOfClique (C : Finset (Fin 8)) : Nat :=
  shapeIndexOfKey (shapeKey C)

def shapeUnit (i : Nat) : Nat := 1 <<< (4*i)

def shapeIndexFiber (F : Finset (Finset (Fin 8))) (i : Nat) : Finset (Finset (Fin 8)) :=
  F.filter fun C => shapeIndexOfClique C = i

def shapeIndexCount (F : Finset (Finset (Fin 8))) (i : Nat) : Nat :=
  (shapeIndexFiber F i).card

theorem shapeIndexOfClique_lt_nine_of_valid (C : Finset (Fin 8))
    (hclique : IsOrder8Clique C) (hsize : 2 ≤ C.card ∧ C.card ≤ 5) :
    shapeIndexOfClique C < 9 := by
  revert C
  decide

theorem rowOfCliqueTotal_shape_eq_unit (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) :
    candShapeAdd.getD (rowOfCliqueTotal C).val 0 = shapeUnit (shapeIndexOfClique C) := by
  rw [rowOfCliqueTotal_eq_rowOfClique C hcard2 hcard5 hclique]
  rw [row_shape_eq_unit_of_shapeKey C hcard2 hcard5 hclique]
  rfl

theorem sum_shape_units_eq_fiber_weighted
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∑ C ∈ F, shapeUnit (shapeIndexOfClique C) =
      ∑ i ∈ Finset.range 9, shapeIndexCount F i * shapeUnit i := by
  have hmaps : ∀ C ∈ F, shapeIndexOfClique C ∈ Finset.range 9 := by
    intro C hC
    rw [Finset.mem_range]
    exact shapeIndexOfClique_lt_nine_of_valid C (hclique C hC) (hsize C hC)
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := F) (t := Finset.range 9) (g := shapeIndexOfClique) hmaps
    (fun C => shapeUnit (shapeIndexOfClique C))
  calc
    ∑ C ∈ F, shapeUnit (shapeIndexOfClique C)
        = ∑ i ∈ Finset.range 9,
            ∑ C ∈ F with shapeIndexOfClique C = i, shapeUnit (shapeIndexOfClique C) := hfib.symm
    _ = ∑ i ∈ Finset.range 9, shapeIndexCount F i * shapeUnit i := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold shapeIndexCount shapeIndexFiber
      exact Finset.sum_const_nat (fun C hC => by
        rw [(Finset.mem_filter.mp hC).2])

#print axioms sum_shape_units_eq_fiber_weighted
end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting

theorem rowIndexed_shape_sum_eq_fiber_weighted
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 =
      ∑ i ∈ Finset.range 9, shapeIndexCount F i * shapeUnit i := by
  rw [sum_rowIndexedFamily F hclique hsize (fun r => candShapeAdd.getD r.val 0)]
  calc
    ∑ C ∈ F, candShapeAdd.getD (rowOfCliqueTotal C).val 0
        = ∑ C ∈ F, shapeUnit (shapeIndexOfClique C) := by
          apply Finset.sum_congr rfl
          intro C hC
          have hclC : isCliqueMask (vertexMaskOfFinset C) = true :=
            (isCliqueMask_vertexMask_iff_isOrder8Clique C).mpr (hclique C hC)
          exact rowOfCliqueTotal_shape_eq_unit C (hsize C hC).1 (hsize C hC).2 hclC
    _ = ∑ i ∈ Finset.range 9, shapeIndexCount F i * shapeUnit i :=
      sum_shape_units_eq_fiber_weighted F hclique hsize

#print axioms rowIndexed_shape_sum_eq_fiber_weighted
end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting

def keyOfShapeIndex (i : Nat) : Nat × Nat :=
  [(2,0),(1,1),(0,2),(2,1),(1,2),(0,3),(2,2),(1,3),(2,3)].getD i (2,3)

theorem shapeIndexOfClique_eq_iff_shapeKey_of_valid (C : Finset (Fin 8))
    (hclique : IsOrder8Clique C) (hsize : 2 ≤ C.card ∧ C.card ≤ 5) (i : Fin 9) :
    shapeIndexOfClique C = i.val ↔ shapeKey C = keyOfShapeIndex i.val := by
  fin_cases i <;> revert C <;> decide

theorem shapeIndexFiber_eq_shapeFiber_of_valid
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) (i : Fin 9) :
    shapeIndexFiber F i.val = shapeFiber F (keyOfShapeIndex i.val) := by
  ext C
  constructor
  · intro hC
    have hf := (Finset.mem_filter.mp hC).1
    have hidx := (Finset.mem_filter.mp hC).2
    apply Finset.mem_filter.mpr
    refine ⟨hf,?_⟩
    exact (shapeIndexOfClique_eq_iff_shapeKey_of_valid C (hclique C hf) (hsize C hf) i).mp hidx
  · intro hC
    have hf := (Finset.mem_filter.mp hC).1
    have hkey := (Finset.mem_filter.mp hC).2
    apply Finset.mem_filter.mpr
    refine ⟨hf,?_⟩
    exact (shapeIndexOfClique_eq_iff_shapeKey_of_valid C (hclique C hf) (hsize C hf) i).mpr hkey

#print axioms shapeIndexFiber_eq_shapeFiber_of_valid
end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting

theorem shapeIndexCount_zero_eq_countAA
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    shapeIndexCount F 0 = countAA F := by
  unfold shapeIndexCount countAA
  exact congrArg Finset.card (shapeIndexFiber_eq_shapeFiber_of_valid F hclique hsize ⟨0,by decide⟩)

theorem shapeIndexCount_one_eq_countAB
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    shapeIndexCount F 1 = countAB F := by
  unfold shapeIndexCount countAB
  exact congrArg Finset.card (shapeIndexFiber_eq_shapeFiber_of_valid F hclique hsize ⟨1,by decide⟩)

theorem shapeIndexCount_two_eq_countBB
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    shapeIndexCount F 2 = countBB F := by
  unfold shapeIndexCount countBB
  exact congrArg Finset.card (shapeIndexFiber_eq_shapeFiber_of_valid F hclique hsize ⟨2,by decide⟩)

theorem shapeIndexCount_three_eq_countAAB
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    shapeIndexCount F 3 = countAAB F := by
  unfold shapeIndexCount countAAB
  exact congrArg Finset.card (shapeIndexFiber_eq_shapeFiber_of_valid F hclique hsize ⟨3,by decide⟩)

theorem shapeIndexCount_four_eq_countABB
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    shapeIndexCount F 4 = countABB F := by
  unfold shapeIndexCount countABB
  exact congrArg Finset.card (shapeIndexFiber_eq_shapeFiber_of_valid F hclique hsize ⟨4,by decide⟩)

theorem shapeIndexCount_five_eq_countBBB
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    shapeIndexCount F 5 = countBBB F := by
  unfold shapeIndexCount countBBB
  exact congrArg Finset.card (shapeIndexFiber_eq_shapeFiber_of_valid F hclique hsize ⟨5,by decide⟩)

theorem shapeIndexCount_six_eq_countAABB
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    shapeIndexCount F 6 = countAABB F := by
  unfold shapeIndexCount countAABB
  exact congrArg Finset.card (shapeIndexFiber_eq_shapeFiber_of_valid F hclique hsize ⟨6,by decide⟩)

theorem shapeIndexCount_seven_eq_countABBB
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    shapeIndexCount F 7 = countABBB F := by
  unfold shapeIndexCount countABBB
  exact congrArg Finset.card (shapeIndexFiber_eq_shapeFiber_of_valid F hclique hsize ⟨7,by decide⟩)

theorem shapeIndexCount_eight_eq_countAABBB
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    shapeIndexCount F 8 = countAABBB F := by
  unfold shapeIndexCount countAABBB
  exact congrArg Finset.card (shapeIndexFiber_eq_shapeFiber_of_valid F hclique hsize ⟨8,by decide⟩)

#print axioms shapeIndexCount_eight_eq_countAABBB
end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting

theorem sum_range9_eq_explicit (f : Nat → Nat) :
    (∑ i ∈ Finset.range 9, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  norm_num [Finset.sum_range_succ]

theorem fiber_weighted_shape_sum_eq_count_polynomial
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    (∑ i ∈ Finset.range 9, shapeIndexCount F i * shapeUnit i) =
      countAA F + 16 * countAB F + 256 * countBB F + 4096 * countAAB F +
      65536 * countABB F + 1048576 * countBBB F + 16777216 * countAABB F +
      268435456 * countABBB F + 4294967296 * countAABBB F := by
  rw [sum_range9_eq_explicit]
  rw [shapeIndexCount_zero_eq_countAA F hclique hsize,
    shapeIndexCount_one_eq_countAB F hclique hsize,
    shapeIndexCount_two_eq_countBB F hclique hsize,
    shapeIndexCount_three_eq_countAAB F hclique hsize,
    shapeIndexCount_four_eq_countABB F hclique hsize,
    shapeIndexCount_five_eq_countBBB F hclique hsize,
    shapeIndexCount_six_eq_countAABB F hclique hsize,
    shapeIndexCount_seven_eq_countABBB F hclique hsize,
    shapeIndexCount_eight_eq_countAABBB F hclique hsize]
  simp [shapeUnit, Nat.one_shiftLeft]
  ring

#print axioms fiber_weighted_shape_sum_eq_count_polynomial
end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting

theorem rowIndexed_shape_sum_eq_count_polynomial
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 =
      countAA F + 16 * countAB F + 256 * countBB F + 4096 * countAAB F +
      65536 * countABB F + 1048576 * countBBB F + 16777216 * countAABB F +
      268435456 * countABBB F + 4294967296 * countAABBB F := by
  rw [rowIndexed_shape_sum_eq_fiber_weighted F hclique hsize]
  exact fiber_weighted_shape_sum_eq_count_polynomial F hclique hsize

theorem rowIndexed_shape_sum_eq_target0
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 1)
    (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target0 := by
  rw [rowIndexed_shape_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide

#print axioms rowIndexed_shape_sum_eq_count_polynomial
#print axioms rowIndexed_shape_sum_eq_target0
end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting
open ExactCoverTreeReflection

theorem sum_shape_units_indicator_eq_count
    (F : Finset (Finset (Fin 8))) (k : Nat) :
    (∑ C ∈ F, if shapeIndexOfClique C = k then 1 else 0) = shapeIndexCount F k := by
  unfold shapeIndexCount shapeIndexFiber
  exact Finset.sum_boole (fun C => shapeIndexOfClique C = k) F

theorem row_shape_digit_eq_indicator (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) (k : Fin 9) :
    anib (candShapeAdd.getD (rowOfCliqueTotal C).val 0) k.val =
      (if shapeIndexOfClique C = k.val then 1 else 0) := by
  rw [rowOfCliqueTotal_eq_rowOfClique C hcard2 hcard5 hclique]
  have hspec := rowOfClique_spec C hcard2 hcard5 hclique
  rw [hspec.2.2.2]
  have hdig := shapeAddOf_nib_shapeIndex (vertexMaskOfFinset C)
    (vertexMaskOfFinset_lt_256 C)
    (by simpa [popcount_vertexMaskOfFinset C] using hcard2)
    (by simpa [popcount_vertexMaskOfFinset C] using hcard5)
    hclique k
  have hbridge : nib (shapeAddOf (vertexMaskOfFinset C)) k.val =
      anib (shapeAddOf (vertexMaskOfFinset C)) k.val :=
    bitwise_nib_eq_anib _ _
  rw [← hbridge]
  rw [hdig]
  rw [shapeIndexOf_vertexMask_eq_shapeIndexOfKey C]
  rfl

theorem rowIndexed_shape_digit_sum_eq_count
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) (k : Fin 9) :
    (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) k.val) =
      shapeIndexCount F k.val := by
  rw [sum_rowIndexedFamily F hclique hsize (fun r => anib (candShapeAdd.getD r.val 0) k.val)]
  calc
    ∑ C ∈ F, anib (candShapeAdd.getD (rowOfCliqueTotal C).val 0) k.val
      = ∑ C ∈ F, if shapeIndexOfClique C = k.val then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro C hC
        have hclC : isCliqueMask (vertexMaskOfFinset C) = true :=
          (isCliqueMask_vertexMask_iff_isOrder8Clique C).mpr (hclique C hC)
        exact row_shape_digit_eq_indicator C (hsize C hC).1 (hsize C hC).2 hclC k
    _ = shapeIndexCount F k.val := sum_shape_units_indicator_eq_count F k.val

#print axioms rowIndexed_shape_digit_sum_eq_count
end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting


theorem rowIndexed_shape_sum_eq_target1
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 4) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1) :
    ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target1 := by
  rw [rowIndexed_shape_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide


theorem rowIndexed_shape_sum_eq_target2
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 1) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target2 := by
  rw [rowIndexed_shape_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide


theorem rowIndexed_shape_sum_eq_target3
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 2) (habb : countABB F = 1) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target3 := by
  rw [rowIndexed_shape_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide


theorem rowIndexed_shape_sum_eq_target4
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 3) (hbb : countBB F = 0)
    (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1) :
    ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target4 := by
  rw [rowIndexed_shape_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide


theorem rowIndexed_shape_sum_eq_target5
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 2) (hab : countAB F = 3) (hbb : countBB F = 0)
    (haab : countAAB F = 0) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target5 := by
  rw [rowIndexed_shape_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide

end Order8BitDFS

#print axioms Order8BitDFS.rowIndexed_shape_sum_eq_target5
