import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Order8LowcliqueKernelCert
import Order8CandidateReindexing

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Order8BitDFS

/-!
# Bit-mask reflection for order-8 candidate rows

This file gives finite semantic meaning to the three packed row quantities used by the
order-8 exact-cover kernel certificate:

* `edgeMaskOf` bits are exactly endpoint membership bits;
* `incAddOf` nibbles are exactly vertex-membership indicators;
* `shapeAddOf` nibbles are exactly the indicator of the executable shape index.

The proofs use the already established clique/popcount side conditions to reduce the
256 bitwise cases to the 79 actual candidate rows.
-/

def endpointOf (e : Fin 23) : Nat × Nat :=
  edgeEndpoints.getD e.val (0,0)

def endpointFin1 (e : Fin 23) : Fin 8 :=
  ⟨(endpointOf e).1, by fin_cases e <;> decide⟩

def endpointFin2 (e : Fin 23) : Fin 8 :=
  ⟨(endpointOf e).2, by fin_cases e <;> decide⟩

theorem endpointFin1_val (e : Fin 23) :
    (endpointFin1 e).val = (endpointOf e).1 := rfl

theorem endpointFin2_val (e : Fin 23) :
    (endpointFin2 e).val = (endpointOf e).2 := rfl

theorem endpoint_lt (e : Fin 23) :
    (endpointOf e).1 < (endpointOf e).2 := by
  fin_cases e <;> decide

theorem endpoint_ne (e : Fin 23) :
    endpointFin1 e ≠ endpointFin2 e := by
  intro h
  have hv := congrArg Fin.val h
  rw [endpointFin1_val, endpointFin2_val] at hv
  have hlt := endpoint_lt e
  omega

theorem endpoint_adjacent_mask (e : Fin 23) :
    Nat.testBit (adjMasks.getD (endpointOf e).1 0) (endpointOf e).2 = true := by
  fin_cases e <;> decide

/-- Reflection of one edge bit of `edgeMaskOf`: it is set exactly when both endpoints
occur in the vertex mask. -/
theorem edgeMaskOf_testBit_endpoint (vm : Nat) (hlt : vm < 256)
    (hpc2 : 2 ≤ popcount8 vm) (hpc5 : popcount8 vm ≤ 5)
    (hclique : isCliqueMask vm = true) (e : Fin 23) :
    (edgeMaskOf vm).testBit e.val =
      (vm.testBit (endpointOf e).1 && vm.testBit (endpointOf e).2) := by
  interval_cases vm <;> first
    | contradiction
    | (fin_cases e <;> decide)

/-- Boolean form of vertex-mask membership reflection. -/
theorem testBit_vertexMaskOfFinset_eq_decide (C : Finset (Fin 8)) (i : Nat) (hi : i < 8) :
    (vertexMaskOfFinset C).testBit i = decide ((⟨i,hi⟩ : Fin 8) ∈ C) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    exact decide_eq_true ((testBit_vertexMaskOfFinset_nat C i hi).mp h)
  · intro h
    exact (testBit_vertexMaskOfFinset_nat C i hi).mpr (of_decide_eq_true h)

/-- Edge-bit reflection specialized to a semantic finset of vertices. -/
theorem edgeMaskOf_testBit_vertexMaskOfFinset (C : Finset (Fin 8))
    (hpc2 : 2 ≤ C.card) (hpc5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) (e : Fin 23) :
    (edgeMaskOf (vertexMaskOfFinset C)).testBit e.val =
      decide (endpointFin1 e ∈ C ∧ endpointFin2 e ∈ C) := by
  let vm := vertexMaskOfFinset C
  have hlt : vm < 256 := vertexMaskOfFinset_lt_256 C
  have hp2 : 2 ≤ popcount8 vm := by
    simpa [vm, popcount_vertexMaskOfFinset C] using hpc2
  have hp5 : popcount8 vm ≤ 5 := by
    simpa [vm, popcount_vertexMaskOfFinset C] using hpc5
  rw [edgeMaskOf_testBit_endpoint vm hlt hp2 hp5 hclique e]
  have h1 : vm.testBit (endpointOf e).1 = decide (endpointFin1 e ∈ C) := by
    exact testBit_vertexMaskOfFinset_eq_decide C (endpointOf e).1 (endpointFin1 e).isLt
  have h2 : vm.testBit (endpointOf e).2 = decide (endpointFin2 e ∈ C) := by
    exact testBit_vertexMaskOfFinset_eq_decide C (endpointOf e).2 (endpointFin2 e).isLt
  rw [h1, h2]
  cases hA : decide (endpointFin1 e ∈ C) <;> cases hB : decide (endpointFin2 e ∈ C) <;> simp [hA, hB]

/-- Reflection of one incidence nibble: it is exactly the vertex-membership indicator. -/
theorem incAddOf_nib_vertex (vm : Nat) (hlt : vm < 256)
    (hpc2 : 2 ≤ popcount8 vm) (hpc5 : popcount8 vm ≤ 5)
    (hclique : isCliqueMask vm = true) (v : Fin 8) :
    nib (incAddOf vm) v.val = if vm.testBit v.val then 1 else 0 := by
  interval_cases vm <;> first
    | contradiction
    | (fin_cases v <;> decide)

theorem incAddOf_nib_vertexMaskOfFinset (C : Finset (Fin 8))
    (hpc2 : 2 ≤ C.card) (hpc5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) (v : Fin 8) :
    nib (incAddOf (vertexMaskOfFinset C)) v.val = if v ∈ C then 1 else 0 := by
  let vm := vertexMaskOfFinset C
  have hlt : vm < 256 := vertexMaskOfFinset_lt_256 C
  have hp2 : 2 ≤ popcount8 vm := by
    simpa [vm, popcount_vertexMaskOfFinset C] using hpc2
  have hp5 : popcount8 vm ≤ 5 := by
    simpa [vm, popcount_vertexMaskOfFinset C] using hpc5
  rw [incAddOf_nib_vertex vm hlt hp2 hp5 hclique v]
  have hv : vm.testBit v.val = decide (v ∈ C) :=
    testBit_vertexMaskOfFinset_eq_decide C v.val v.isLt
  rw [hv]
  by_cases hvc : v ∈ C <;> simp [hvc]

/-- Reflection of one packed shape nibble at the executable shape-index level. -/
theorem shapeAddOf_nib_shapeIndex (vm : Nat) (hlt : vm < 256)
    (hpc2 : 2 ≤ popcount8 vm) (hpc5 : popcount8 vm ≤ 5)
    (hclique : isCliqueMask vm = true) (k : Fin 9) :
    nib (shapeAddOf vm) k.val = if shapeIndexOf vm = k.val then 1 else 0 := by
  interval_cases vm <;> first
    | contradiction
    | (fin_cases k <;> decide)

#print axioms edgeMaskOf_testBit_endpoint
#print axioms edgeMaskOf_testBit_vertexMaskOfFinset
#print axioms incAddOf_nib_vertex
#print axioms incAddOf_nib_vertexMaskOfFinset
#print axioms shapeAddOf_nib_shapeIndex
#print axioms endpoint_adjacent_mask

end Order8BitDFS
