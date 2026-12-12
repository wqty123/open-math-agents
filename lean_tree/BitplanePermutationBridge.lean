import BitplaneWindowEquality
import E19m.Bridge

namespace BitplanePermutationBridge

open BitplaneCount4 BitplaneLaneGeometry E19Atomic E19AtomicMask

/-- Apply a packed vertex permutation to one row of vertex planes.  At target vertex
`j`, the plane is the source plane indexed by `pos w j`; because `w` is a permutation,
this is exactly the inverse/permutation-pullback direction. -/
def permutePlanesPos (w : Nat) (lv : List Nat) : List Nat :=
  (List.range 13).map fun j => lv.getD (pos w j) 0

/-- Apply the same packed permutation to every row plane vector. -/
def permuteRowsPos (w : Nat) (rows : List (List Nat)) : List (List Nat) :=
  rows.map (permutePlanesPos w)

theorem laneBit_permutePlanesPos (w : Nat) (lv : List Nat) (lane : Nat) (j : Fin 13) :
    laneBit ((permutePlanesPos w lv).getD j.val 0) lane =
      laneBit (lv.getD (pos w j.val) 0) lane := by
  unfold permutePlanesPos
  have hj : j.val < ((List.range 13).map fun j => lv.getD (pos w j) 0).length := by
    simp [j.isLt]
  rw [List.getD_eq_getElem _ 0 hj]
  rw [List.getElem_map]
  have hjr : j.val < (List.range 13).length := by simp [j.isLt]
  rw [List.getElem_range hjr]

theorem laneLine_permutePlanesPos
    (hn : 0 < 13) {w : Nat} (hperm : permOK 13 w = true)
    (lv : List Nat) (lane : Nat) :
    laneLine (permutePlanesPos w lv) lane =
      (laneLine lv lane).map (posEquiv hn hperm).symm.toEmbedding := by
  apply Finset.ext
  intro j
  rw [mem_laneLine]
  have hjbit := laneBit_permutePlanesPos w lv lane j
  rw [hjbit]
  let f := posEquiv hn hperm
  have hval : (f j).val = pos w j.val := posFun_val hn hperm j
  have horig : laneBit (lv.getD (pos w j.val) 0) lane = true ↔ f j ∈ laneLine lv lane := by
    have hm := mem_laneLine lv lane (f j)
    rw [hval] at hm
    exact hm.symm
  rw [horig]
  constructor
  · intro h
    exact Finset.mem_map.mpr ⟨f j, h, f.symm_apply_apply j⟩
  · intro h
    rcases Finset.mem_map.mp h with ⟨i, hi, hij⟩
    have hij' : f.symm i = j := by
      simpa using hij
    have hcongr := congrArg f hij'
    have hfi : i = f j := by
      simpa using hcongr
    rw [hfi] at hi
    exact hi

#print axioms BitplanePermutationBridge.laneLine_permutePlanesPos

end BitplanePermutationBridge
