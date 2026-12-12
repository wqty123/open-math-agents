import E19m.SplitCompute
import E19m.TerminalBPValidateCore

/-!
# Alignment of terminal fixed89 pair slots with the certificate pair order

The terminal bitplane validator and the executable `completeBlocks` construction each
define the same lexicographic pair enumeration in different namespaces.  These small
computational theorems freeze that alignment.
-/

namespace E19TerminalPairSlotAlignment

/-- The production validator's pair enumeration is definitionally the certificate order. -/
theorem terminal_pairIndicesX_eq_split :
    TerminalBP.pairIndicesX = E19Split.pairIndicesX := rfl

theorem pairIndicesX13_length :
    (TerminalBP.pairIndicesX 13).length = 78 := by
  decide +kernel

theorem pairIndicesX13_all_ordered :
    (TerminalBP.pairIndicesX 13).all fun ij =>
      decide (ij.1 < ij.2 ∧ ij.2 < 13) := by
  decide +kernel

theorem pairIndicesX13_nodup :
    (TerminalBP.pairIndicesX 13).Nodup := by
  decide +kernel

#print axioms terminal_pairIndicesX_eq_split
#print axioms pairIndicesX13_length
#print axioms pairIndicesX13_all_ordered
#print axioms pairIndicesX13_nodup

end E19TerminalPairSlotAlignment
