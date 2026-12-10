import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Order8LowcliqueKernelCert

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Order8BitDFS

/-!
# Candidate reindexing interface for the order-8 exact-cover certificate

This file isolates the first semantic layer needed to reindex geometric point-cliques
as rows of the 79-row kernel candidate table.  It proves:

* bit reflection for the vertex mask of a `Finset (Fin 8)`;
* popcount reflection: the executable popcount of the mask is the finset cardinal;
* bounded exhaustive reindexing: every clique-shaped vertex mask of cardinality 2..5
  occurs as one row of `candVertices`, with matching edge/incidence/shape data.

The remaining geometric interfaces are explicitly documented at the end of the file.
-/

def maskOfList : List (Fin 8) → Nat
  | [] => 0
  | v :: xs => (1 <<< v.val) ||| maskOfList xs

theorem testBit_maskOfList (xs : List (Fin 8)) (i : Nat) :
    (maskOfList xs).testBit i = xs.any (fun v => decide (v.val = i)) := by
  induction xs with
  | nil => simp [maskOfList]
  | cons v s ih =>
      simp [maskOfList, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]

def vertexMaskOfFinset (C : Finset (Fin 8)) : Nat :=
  maskOfList ((List.finRange 8).filter fun v => v ∈ C)

theorem testBit_vertexMaskOfFinset (C : Finset (Fin 8)) (i : Fin 8) :
    ((vertexMaskOfFinset C).testBit i.val = true) ↔ i ∈ C := by
  rw [vertexMaskOfFinset, testBit_maskOfList]
  constructor
  · intro h
    have hx := List.any_eq_true.mp h
    rcases hx with ⟨x,hxs,hxeq⟩
    have hxmem : x ∈ C := of_decide_eq_true (List.mem_filter.mp hxs).2
    have hxi : x.val = i.val := of_decide_eq_true hxeq
    have : x = i := Fin.ext hxi
    simpa [this] using hxmem
  · intro hi
    apply List.any_eq_true.mpr
    refine ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true hi⟩,by simp⟩

theorem testBit_vertexMaskOfFinset_nat (C : Finset (Fin 8)) (i : Nat) (hi : i < 8) :
    ((vertexMaskOfFinset C).testBit i = true) ↔ (⟨i,hi⟩ : Fin 8) ∈ C := by
  exact testBit_vertexMaskOfFinset C ⟨i,hi⟩

theorem maskOfList_lt_256 (xs : List (Fin 8)) :
    maskOfList xs < 256 := by
  induction xs with
  | nil => decide
  | cons v s ih =>
      unfold maskOfList
      change (1 <<< v.val) ||| maskOfList s < 2^8
      apply Nat.or_lt_two_pow
      · rw [Nat.one_shiftLeft]
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt
      · exact ih

theorem vertexMaskOfFinset_lt_256 (C : Finset (Fin 8)) :
    vertexMaskOfFinset C < 256 :=
  maskOfList_lt_256 _

theorem bitNat_apply (x i : Nat) : bitNat x i = Nat.testBit x i := rfl

theorem popcount_vertexMaskOfFinset (C : Finset (Fin 8)) :
    popcount8 (vertexMaskOfFinset C) = C.card := by
  unfold popcount8
  repeat rw [bitNat_apply]
  simp only [testBit_vertexMaskOfFinset_nat C 0 (by decide),
    testBit_vertexMaskOfFinset_nat C 1 (by decide),
    testBit_vertexMaskOfFinset_nat C 2 (by decide),
    testBit_vertexMaskOfFinset_nat C 3 (by decide),
    testBit_vertexMaskOfFinset_nat C 4 (by decide),
    testBit_vertexMaskOfFinset_nat C 5 (by decide),
    testBit_vertexMaskOfFinset_nat C 6 (by decide),
    testBit_vertexMaskOfFinset_nat C 7 (by decide)]
  symm
  calc
    C.card = ∑ i ∈ (Finset.univ : Finset (Fin 8)), if i ∈ C then 1 else 0 :=
      Finset.card_eq_sum_ite (Finset.subset_univ C)
    _ = ((if (0:Fin 8) ∈ C then 1 else 0) + (if (1:Fin 8) ∈ C then 1 else 0) +
      (if (2:Fin 8) ∈ C then 1 else 0) + (if (3:Fin 8) ∈ C then 1 else 0) +
      (if (4:Fin 8) ∈ C then 1 else 0) + (if (5:Fin 8) ∈ C then 1 else 0) +
      (if (6:Fin 8) ∈ C then 1 else 0) + (if (7:Fin 8) ∈ C then 1 else 0)) := by
      rw [Fin.sum_univ_def]
      simp [List.finRange]
      omega

theorem isCliqueMask_true_iff (vm : Nat) :
    isCliqueMask vm = true ↔
      ∀ a b : Nat, a < 8 → b < 8 → a < b →
        bitNat vm a = true → bitNat vm b = true →
        Nat.testBit (adjMasks.getD a 0) b = true := by
  unfold isCliqueMask
  constructor
  · intro h a b ha hb hlt hba hbb
    rw [List.all_eq_true] at h
    have haall := h a (List.mem_range.mpr ha)
    rw [List.all_eq_true] at haall
    have hbif := haall b (List.mem_range.mpr hb)
    have hcond : (decide (a < b) && bitNat vm a && bitNat vm b) = true := by
      simp [hlt, hba, hbb]
    split at hbif
    · exact hbif
    · contradiction
  · intro h
    rw [List.all_eq_true]
    intro a ha
    rw [List.all_eq_true]
    intro b hb
    have ha8 : a < 8 := List.mem_range.mp ha
    have hb8 : b < 8 := List.mem_range.mp hb
    by_cases hcond : (decide (a < b) && bitNat vm a && bitNat vm b) = true
    · simp [hcond]
      have hparts := (Bool.and_eq_true _ _).mp hcond
      have hparts2 := (Bool.and_eq_true _ _).mp hparts.1
      exact h a b ha8 hb8 (of_decide_eq_true hparts2.1) hparts2.2 hparts.2
    · simp [hcond]


/-- Exhaustive row lookup at the bitmask level.

This theorem is deliberately stated without any graph semantics: it is the finite
candidate-table reindexing step.  The geometric meaning of `isCliqueMask` is the next
reflection layer below. -/
theorem candidate_row_exists_of_mask (vm : Nat) (hlt : vm < 256)
    (hpc2 : 2 ≤ popcount8 vm) (hpc5 : popcount8 vm ≤ 5)
    (hclique : isCliqueMask vm = true) :
    ∃ r : Fin 79,
      candVertices.getD r.val 0 = vm ∧
      candEdges.getD r.val 0 = edgeMaskOf vm ∧
      candIncAdd.getD r.val 0 = incAddOf vm ∧
      candShapeAdd.getD r.val 0 = shapeAddOf vm := by
  interval_cases vm <;> first
    | contradiction
    | decide

/-- Row lookup for a semantic finite vertex set, once its executable clique mask is
known.  Cardinality side conditions are expressed semantically through `C.card`. -/
theorem candidate_row_exists_of_finset (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) :
    ∃ r : Fin 79,
      candVertices.getD r.val 0 = vertexMaskOfFinset C ∧
      candEdges.getD r.val 0 = edgeMaskOf (vertexMaskOfFinset C) ∧
      candIncAdd.getD r.val 0 = incAddOf (vertexMaskOfFinset C) ∧
      candShapeAdd.getD r.val 0 = shapeAddOf (vertexMaskOfFinset C) := by
  apply candidate_row_exists_of_mask
  · exact vertexMaskOfFinset_lt_256 C
  · simpa [popcount_vertexMaskOfFinset C] using hcard2
  · simpa [popcount_vertexMaskOfFinset C] using hcard5
  · exact hclique

theorem isCliqueMask_vertexMaskOfFinset_iff (C : Finset (Fin 8)) :
    isCliqueMask (vertexMaskOfFinset C) = true ↔
      ∀ a b : Fin 8, a ∈ C → b ∈ C → a.val < b.val →
        Nat.testBit (adjMasks.getD a.val 0) b.val = true := by
  rw [isCliqueMask_true_iff]
  constructor
  · intro h a b ha hb hlt
    exact h a.val b.val a.isLt b.isLt hlt
      ((testBit_vertexMaskOfFinset_nat C a.val a.isLt).mpr ha)
      ((testBit_vertexMaskOfFinset_nat C b.val b.isLt).mpr hb)
  · intro h a b ha8 hb8 hlt hba hbb
    let af : Fin 8 := ⟨a,ha8⟩
    let bf : Fin 8 := ⟨b,hb8⟩
    have ham : af ∈ C := (testBit_vertexMaskOfFinset_nat C a ha8).mp (by simpa [bitNat] using hba)
    have hbm : bf ∈ C := (testBit_vertexMaskOfFinset_nat C b hb8).mp (by simpa [bitNat] using hbb)
    exact h af bf ham hbm hlt

/-- Vertex masks are injective on finite vertex sets: bits are exactly membership. -/
theorem vertexMaskOfFinset_injective :
    Function.Injective vertexMaskOfFinset := by
  intro C D hCD
  ext v
  constructor
  · intro hv
    have hbit : (vertexMaskOfFinset D).testBit v.val = true := by
      rw [← hCD]
      exact (testBit_vertexMaskOfFinset C v).mpr hv
    exact (testBit_vertexMaskOfFinset D v).mp hbit
  · intro hv
    have hbit : (vertexMaskOfFinset C).testBit v.val = true := by
      rw [hCD]
      exact (testBit_vertexMaskOfFinset D v).mpr hv
    exact (testBit_vertexMaskOfFinset C v).mp hbit

/-- Canonical kernel row assigned to a semantic clique. -/
noncomputable def rowOfClique (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) : Fin 79 :=
  Classical.choose (candidate_row_exists_of_finset C hcard2 hcard5 hclique)

theorem rowOfClique_spec (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) :
    candVertices.getD (rowOfClique C hcard2 hcard5 hclique).val 0 = vertexMaskOfFinset C ∧
    candEdges.getD (rowOfClique C hcard2 hcard5 hclique).val 0 =
      edgeMaskOf (vertexMaskOfFinset C) ∧
    candIncAdd.getD (rowOfClique C hcard2 hcard5 hclique).val 0 =
      incAddOf (vertexMaskOfFinset C) ∧
    candShapeAdd.getD (rowOfClique C hcard2 hcard5 hclique).val 0 =
      shapeAddOf (vertexMaskOfFinset C) :=
  Classical.choose_spec (candidate_row_exists_of_finset C hcard2 hcard5 hclique)

/-- Distinct semantic cliques cannot reindex to the same kernel row. -/
theorem rowOfClique_eq_implies_clique_eq
    {C D : Finset (Fin 8)}
    {hC2 : 2 ≤ C.card} {hC5 : C.card ≤ 5}
    {hD2 : 2 ≤ D.card} {hD5 : D.card ≤ 5}
    {hCcl : isCliqueMask (vertexMaskOfFinset C) = true}
    {hDcl : isCliqueMask (vertexMaskOfFinset D) = true}
    (hrow : rowOfClique C hC2 hC5 hCcl = rowOfClique D hD2 hD5 hDcl) :
    C = D := by
  have hsC := rowOfClique_spec C hC2 hC5 hCcl
  have hsD := rowOfClique_spec D hD2 hD5 hDcl
  have hmask : vertexMaskOfFinset C = vertexMaskOfFinset D := by
    rw [← hsC.1, ← hsD.1, hrow]
  exact vertexMaskOfFinset_injective hmask

/-!
## Precise missing reflection statements

The following are the exact interfaces still needed before this file can feed the
strengthened exact-cover completion directly:

1. Reindexing an exact cover of geometric point-cliques into distinct kernel rows:
```
theorem rowIndexed_completion_of_pointClique_cover
    (T : Finset (Finset (Fin 8))) ... :
    ExactCoverCompletion (order8Problem target) rowState
```
where the map sends each `C ∈ T` to the row supplied by
`candidate_row_exists_of_finset`, and proves injectivity from distinct vertex masks.

2. Viability transfer:
```
theorem auxValid_of_geometric_profile ... :
    incOk packedIncidence = true ∧ lcost packedIncidence ≤ 23
```
using `Order8GeometricProfile` plus `Order8CoverProfileGlue`, including the still-open
support-filter justification or a certificate/filter revised to use the proved slack form.
-/

#print axioms testBit_vertexMaskOfFinset
#print axioms popcount_vertexMaskOfFinset
#print axioms candidate_row_exists_of_mask
#print axioms candidate_row_exists_of_finset
#print axioms isCliqueMask_vertexMaskOfFinset_iff
#print axioms vertexMaskOfFinset_injective
#print axioms rowOfClique_spec
#print axioms rowOfClique_eq_implies_clique_eq

end Order8BitDFS
