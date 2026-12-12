import BitplaneLaneGeometry
import E19m.Mod

namespace BitplaneMaskCandidates

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 SizeInterMaximality E19AtomicMask

/-- Executable vertex-index list of a 13-bit candidate mask.  Unlike
`vertValList (decode 13 mask)`, this is pure kernel arithmetic/list recursion. -/
def maskVertices13 (mask : Nat) : List Nat :=
  (List.range 13).filter fun v => mask.testBit v

theorem mem_maskVertices13 (mask v : Nat) :
    v ∈ maskVertices13 mask ↔ v < 13 ∧ mask.testBit v = true := by
  simp [maskVertices13]

theorem mem_decode13 (mask : Nat) (v : Fin 13) :
    v ∈ decode 13 mask ↔ mask.testBit v.val = true := by
  simp [decode]

/-- Executable candidate lists have exactly the same lane-intersection meaning as the
semantic finset they decode to. -/
theorem icValFor_maskVertices13_eq_intersects
    (lv : List Nat) (lane mask : Nat) :
    icValFor lv (maskVertices13 mask) lane = true ↔
      Intersects (laneLine lv lane) (decode 13 mask) := by
  unfold icValFor Intersects
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨v, hv, hbit⟩
    rw [mem_maskVertices13] at hv
    let a : Fin 13 := ⟨v, hv.1⟩
    have haL : a ∈ laneLine lv lane := by
      rw [mem_laneLine]
      exact hbit
    refine ⟨a, Finset.mem_inter.mpr ⟨haL, ?_⟩⟩
    rw [mem_decode13]
    exact hv.2
  · intro h
    rcases h with ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    apply List.any_eq_true.mpr
    refine ⟨a.val, ?_, ?_⟩
    · rw [mem_maskVertices13]
      exact ⟨a.isLt, (mem_decode13 mask a).mp ha.2⟩
    · exact (mem_laneLine lv lane a).mp ha.1

/-- Pointwise equality with the noncomputable semantic vertex list.  This lets kernel
artifacts use executable mask-derived candidates while reusing all existing semantic
scan bridges unchanged. -/
theorem icValFor_maskVertices13_eq_vertValList_decode
    (lv : List Nat) (lane mask : Nat) :
    icValFor lv (maskVertices13 mask) lane =
      icValFor lv (vertValList (decode 13 mask)) lane := by
  apply Bool.eq_iff_iff.mpr
  rw [icValFor_maskVertices13_eq_intersects, icValFor_vertValList_eq_intersects]

theorem icPlanes_maskVertices13_eq_vertValList_decode
    (rows : List (List Nat)) (mask : Nat) :
    icPlanes' rows (maskVertices13 mask) =
      icPlanes' rows (vertValList (decode 13 mask)) := by
  unfold icPlanes'
  apply List.map_congr_left
  intro lv hl
  apply Nat.eq_of_testBit_eq
  intro lane
  change laneBit (icPlaneFor lv (maskVertices13 mask)) lane =
    laneBit (icPlaneFor lv (vertValList (decode 13 mask))) lane
  rw [laneBit_icPlaneFor, laneBit_icPlaneFor,
    icValFor_maskVertices13_eq_vertValList_decode lv lane mask]

#print axioms icValFor_maskVertices13_eq_intersects
#print axioms icPlanes_maskVertices13_eq_vertValList_decode

end BitplaneMaskCandidates
