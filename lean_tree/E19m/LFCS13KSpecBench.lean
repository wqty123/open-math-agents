import E19m.LFCS13KCatD10
open E19LowcliqueKeyTree E19LowcliqueForwardFast2
namespace LFCS13KSpecBench

def packOnlyOK : KeyTree → Bool
 | .empty => true
 | .node _ key l r => decide (key = packL (unpackP key 11)) && packOnlyOK l && packOnlyOK r

def wfOnlyOK : KeyTree → Bool
 | .empty => true
 | .node _ key l r => E19Sat.wfBlocks (unpackP key 11) && wfOnlyOK l && wfOnlyOK r

theorem pack_only : packOnlyOK LFCS13KCatD10.terminalTargetsKeyTree = true := by decide +kernel
theorem wf_only : wfOnlyOK LFCS13KCatD10.terminalTargetsKeyTree = true := by decide +kernel
#print axioms pack_only
end LFCS13KSpecBench
