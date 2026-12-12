import E19m.LFCS13KCatD10

open E19LowcliqueKeyTree

namespace LFCS13KSpecD10

theorem terminal_rowsOK : keyTreeRowsOK 11 LFCS13KCatD10.terminalTargetsKeyTree = true := by
  decide +kernel

#print axioms terminal_rowsOK

end LFCS13KSpecD10
