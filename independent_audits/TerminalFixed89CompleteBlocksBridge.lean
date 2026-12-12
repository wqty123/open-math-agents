import TerminalObjectColorReflection
import TerminalCompleteBlocksReflection

namespace TerminalFixed89CompleteBlocksBridge

open TerminalBP TerminalObjectColor TerminalCompleteBlocksReflection E19TerminalColoringBridge E19AtomicMask E19Split

/-- Direct fixed89 terminal certificate reflection into the algorithm-independent
`completeBlocks` proper-coloring endpoint.  The row bitplanes are bound to the
scalar canonical row list `large` only through exact equality of decoded active
families; empty fixed11 padding is erased. -/
theorem properColoring_completeBlocks_of_valid89pair_rowFamily
    {full lane : Nat} {rows colors : List (List Nat)} {large : List Nat}
    (hvalid : valid89pair full rows colors = true)
    (hf : laneBit full lane = true)
    (hshape : ∀ i < 11, (rowAt rows i).length = 13)
    (hbig : ∀ A ∈ (rowFamily11 rows lane).erase ∅, A.card ≠ 2)
    (hfam : (rowFamily11 rows lane).erase ∅ = large.toFinset.image (decode 13)) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have hterm := terminalCertificateColoring_of_valid89pair_rowFamily hvalid hf hshape hbig
  rw [hfam] at hterm
  exact properColoring_completeBlocks_of_terminalCertificate hterm

#print axioms TerminalFixed89CompleteBlocksBridge.properColoring_completeBlocks_of_valid89pair_rowFamily

end TerminalFixed89CompleteBlocksBridge
