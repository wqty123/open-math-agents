import E19m.ScanPassEnumeration
import E19m.TerminalCompute

open E19ScanPassEnumeration
open E19Atomic E19AtomicMask E19Sat

theorem scanCandidateMasks_eq_rootCandList : scanCandidateMasks = candList [] := by
  decide +kernel

#print axioms scanCandidateMasks_eq_rootCandList
