import FiniteH4MasterIntegration
import BiglineCompletionInterface
import E19m.TerminalColoringBridge

/-!
Exact-H4 large-block completion reconstruction glue.

The mathematical inverse theorem already exists as
`SAT2023EFLInterface.biglineCompletion_bigLinesOf_eq`.  This file instantiates it directly
at the reduced `ExactH4Input` structure and records the terminal-coloring transport in the
same vocabulary, so the canonical-row certificate interface does not need to reconstruct
pair lines or re-prove permutation transport.
-/

namespace ExactH4CompletionReconstruction

open Finset
open FiniteH4MasterIntegration
open Order8LowcliqueOMAAdapter
open SAT2023EFLInterface
open E19TerminalColoringBridge

theorem largeBlocks_eq_bigLinesOf (L : Finset (Finset (Fin 13))) :
    largeBlocks L = bigLinesOf L := rfl

/-- An exact finite-H4 input is exactly the implicit-pair completion of its large blocks.
This is a Finset equality, so ordering, sorting, and mask/list encoding choices are
semantically irrelevant. -/
theorem biglineCompletion_largeBlocks_eq_of_exactH4Input
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) :
    biglineCompletion (largeBlocks L) = L := by
  have hL : LinearSpace13 L := ⟨h.hsize, h.hlin, h.hcov⟩
  exact biglineCompletion_bigLinesOf_eq L hL

/-- A terminal certificate coloring of the large blocks is exactly sufficient to color the
ambient exact-H4 input.  No separate pair-line reconstruction proof is needed downstream. -/
theorem coverProperColoring_of_exactH4Input_terminal_largeBlocks
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L)
    (hcert : TerminalCertificateColoring (largeBlocks L)) :
    CoverProperColoring L := by
  exact coverProperColoring_of_terminalCertificate L (largeBlocks L)
    rfl h.hsize h.hlin hcert

/-- Completion-coloring and exact-cover coloring are interchangeable through the
reconstruction equality. -/
theorem coverProperColoring_of_completionColorable_exactH4Input
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L)
    (hcol : CompletionColorable (largeBlocks L)) :
    CoverProperColoring L := by
  have hcomp := biglineCompletion_largeBlocks_eq_of_exactH4Input h
  have hedge := edgeColorable13_of_completionColorable_eq L (largeBlocks L) hcomp hcol
  exact hedge

/-- Representative-image form of the terminal orbit transport: if the certified
representative permutes forward to the actual large-block family, its terminal certificate
colors the exact-H4 input. -/
theorem coverProperColoring_of_exactH4Input_representative_image
    {L W : Finset (Finset (Fin 13))} (h : ExactH4Input L) (e : Fin 13 ≃ Fin 13)
    (himage : largeBlocks L = W.image (Finset.map e.toEmbedding))
    (hcertW : TerminalCertificateColoring W) :
    CoverProperColoring L := by
  exact coverProperColoring_of_terminalCertificate_image L (largeBlocks L) W e
    himage rfl h.hsize h.hlin hcertW

/-- Enumeration-image form of the same transport: if the certified state is a permutation
image of the actual large-block family, its terminal certificate also transports back.
Having both orientations removes any CertOrbit direction ambiguity downstream. -/
theorem coverProperColoring_of_exactH4Input_certified_image
    {L W : Finset (Finset (Fin 13))} (h : ExactH4Input L) (e : Fin 13 ≃ Fin 13)
    (hrep : W = (largeBlocks L).image (Finset.map e.toEmbedding))
    (hcertW : TerminalCertificateColoring W) :
    CoverProperColoring L := by
  have hcertimg : TerminalCertificateColoring ((largeBlocks L).image (Finset.map e.toEmbedding)) := by
    rwa [← hrep]
  have hcertH : TerminalCertificateColoring (largeBlocks L) :=
    terminalCertificateColoring_of_image (largeBlocks L) e hcertimg
  exact coverProperColoring_of_exactH4Input_terminal_largeBlocks h hcertH

#print axioms biglineCompletion_largeBlocks_eq_of_exactH4Input
#print axioms coverProperColoring_of_exactH4Input_terminal_largeBlocks
#print axioms coverProperColoring_of_completionColorable_exactH4Input
#print axioms coverProperColoring_of_exactH4Input_representative_image
#print axioms coverProperColoring_of_exactH4Input_certified_image

end ExactH4CompletionReconstruction
