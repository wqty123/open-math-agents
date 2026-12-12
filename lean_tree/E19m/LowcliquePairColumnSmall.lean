import E19m.LowcliquePairColumnCert
import E19m.LowcliqueLegalCompute

open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
open E19LowcliqueCandidateTableCert E19LowcliquePairColumnCert E19LowcliqueLegalCompute

namespace E19LowcliquePairColumnSmall

/-- Small indexed pair-column table.  The executable table lives in the computation-only
module so row chunks do not import the semantic reflection stack. -/
def pairColSmallById (pid : Nat) : Nat := pairColSmallCById pid

/-- Finite equality certificate against the original packed columns. -/
def pairColSmallEntryOK (u v : Nat) : Bool :=
  decide (pairColSmallById (pairId u v) = pairColumn (pairId u v))

def pairColSmallTableOK : Bool := pairList.all fun p => pairColSmallEntryOK p.1 p.2

set_option maxHeartbeats 20000000 in
theorem pairColSmallTableOK_true : pairColSmallTableOK = true := by
  decide +kernel

theorem pairColSmallById_correct {u v : Nat}
    (hu : u < 13) (huv : u < v) (hv : v < 13) :
    pairColSmallById (pairId u v) = pairColumn (pairId u v) := by
  have hp := mem_pairList hu huv hv
  have h := (List.all_eq_true.mp pairColSmallTableOK_true) (u,v) hp
  simp [pairColSmallEntryOK] at h
  exact h

theorem pairColSmall_correct {u v i : Nat}
    (hu : u < 13) (huv : u < v) (hv : v < 13) (hi : i < ncand35) :
    (pairColSmallById (pairId u v)).testBit i =
      ((candAt i).testBit u && (candAt i).testBit v) := by
  rw [pairColSmallById_correct hu huv hv]
  exact pairColumn_correct hu huv hv hi


/-- Explicit literal pair list, shared with computation-only scan chunks. -/
def pairListFast : List (Nat × Nat) := pairListFastC

theorem pairListFast_eq : pairListFast = pairList := by
  decide +kernel

#print axioms pairListFast_eq

#print axioms pairColSmall_correct

end E19LowcliquePairColumnSmall
