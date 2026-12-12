import E19m.LowcliqueCandidateTableCert

open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
open E19LowcliqueCandidateTableCert

namespace E19LowcliquePairColumnCert

/-- Ordered vertex pairs `(u,v)`, `u < v < 13`. -/
def pairList : List (Nat × Nat) :=
  (List.range 13).flatMap fun u =>
    ((List.range 13).filter fun v => u < v).map fun v => (u,v)

/-- Extensional correctness of one pair column: bit `i` is set exactly when candidate `i`
contains both endpoints. -/
def pairEntryOK (u v : Nat) : Bool :=
  (List.range ncand35).all fun i =>
    decide ((pairColumn (pairId u v)).testBit i =
      ((candAt i).testBit u && (candAt i).testBit v))

def pairTableOK : Bool := pairList.all fun p => pairEntryOK p.1 p.2

set_option maxHeartbeats 20000000 in
theorem pairTableOK_true : pairTableOK = true := by
  decide +kernel

theorem mem_pairList {u v : Nat} (hu : u < 13) (huv : u < v) (hv : v < 13) :
    (u,v) ∈ pairList := by
  unfold pairList
  rw [List.mem_flatMap]
  refine ⟨u, List.mem_range.mpr hu, ?_⟩
  rw [List.mem_map]
  refine ⟨v, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨List.mem_range.mpr hv, decide_eq_true huv⟩

theorem pairColumn_correct {u v : Nat}
    (hu : u < 13) (huv : u < v) (hv : v < 13) {i : Nat} (hi : i < ncand35) :
    (pairColumn (pairId u v)).testBit i =
      ((candAt i).testBit u && (candAt i).testBit v) := by
  have hp := mem_pairList hu huv hv
  have hpair := (List.all_eq_true.mp pairTableOK_true) (u,v) hp
  have himem : i ∈ List.range ncand35 := List.mem_range.mpr hi
  have h := (List.all_eq_true.mp hpair) i himem
  simpa using h

#print axioms pairColumn_correct

end E19LowcliquePairColumnCert
