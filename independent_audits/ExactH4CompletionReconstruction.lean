import FiniteH4MasterIntegration
import BiglineCompletionInterface
import E19m.TerminalColoringBridge
import E19m.TerminalColorCertificateReflection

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
open E19AtomicMask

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


/-- Encoding each line of a finite family and decoding the resulting mask list recovers the
family exactly.  In particular, the ordering of `Finset.toList` is semantically irrelevant. -/
theorem decode_encoded_toList_eq (W : Finset (Finset (Fin 13))) :
    ((W.toList.map encode).toFinset.image (decode 13)) = W := by
  ext A
  simp [decode_encode]

/-- Decoded mask lists depend only on their underlying finite set, so any permutation of the
row order represents the same big-line family. -/
theorem decoded_finset_eq_of_perm {bs cs : List ℕ} (hperm : bs.Perm cs) :
    bs.toFinset.image (decode 13) = cs.toFinset.image (decode 13) := by
  rw [List.toFinset_eq_of_perm bs cs hperm]

/-- If a row mask list is any permutation of the encoded lines of `W`, it decodes exactly to
`W`; no canonical ordering side condition is needed. -/
theorem decoded_finset_eq_of_perm_encoded
    {W : Finset (Finset (Fin 13))} {bs : List ℕ}
    (hperm : bs.Perm (W.toList.map encode)) :
    bs.toFinset.image (decode 13) = W := by
  rw [decoded_finset_eq_of_perm hperm, decode_encoded_toList_eq]

/-- Mask-level certified-image terminal transport.  This is the endpoint form needed by a
compressed catalog row: the row may store representative masks in any order; only the decoded
finite family and the permutation relation to `largeBlocks L` matter. -/
theorem coverProperColoring_of_exactH4Input_certified_masks
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) (e : Fin 13 ≃ Fin 13)
    (bs : List ℕ)
    (hrep : bs.toFinset.image (decode 13) =
      (largeBlocks L).image (Finset.map e.toEmbedding))
    (hcert : TerminalCertificateColoring (bs.toFinset.image (decode 13))) :
    CoverProperColoring L := by
  exact coverProperColoring_of_exactH4Input_certified_image h e hrep hcert

/-- Mask-level representative-image form, for the opposite CertOrbit orientation. -/
theorem coverProperColoring_of_exactH4Input_representative_masks
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) (e : Fin 13 ≃ Fin 13)
    (bs : List ℕ)
    (hrep : (largeBlocks L) =
      (bs.toFinset.image (decode 13)).image (Finset.map e.toEmbedding))
    (hcert : TerminalCertificateColoring (bs.toFinset.image (decode 13))) :
    CoverProperColoring L := by
  exact coverProperColoring_of_exactH4Input_representative_image h e hrep hcert


/-- Direct compressed-terminal endpoint: a checked cyclic/modular terminal row for the
certified mask list colors the ambient exact-H4 input.  This is the certified-image
orientation used when the row is a permutation image of the actual large blocks. -/
theorem coverProperColoring_of_exactH4Input_certified_termRow
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) (e : Fin 13 ≃ Fin 13)
    (bs : List ℕ) (w packed : ℕ)
    (hrep : bs.toFinset.image (decode 13) =
      (largeBlocks L).image (Finset.map e.toEmbedding))
    (hrow : E19AtomicMask.termRowOK 13 w bs packed = true) :
    CoverProperColoring L := by
  exact coverProperColoring_of_exactH4Input_certified_masks h e bs hrep
    (E19Split.terminalCertificateColoring_of_termRowOK hrow)

/-- Opposite orbit orientation of the same compressed-terminal endpoint. -/
theorem coverProperColoring_of_exactH4Input_representative_termRow
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) (e : Fin 13 ≃ Fin 13)
    (bs : List ℕ) (w packed : ℕ)
    (hrep : (largeBlocks L) =
      (bs.toFinset.image (decode 13)).image (Finset.map e.toEmbedding))
    (hrow : E19AtomicMask.termRowOK 13 w bs packed = true) :
    CoverProperColoring L := by
  exact coverProperColoring_of_exactH4Input_representative_masks h e bs hrep
    (E19Split.terminalCertificateColoring_of_termRowOK hrow)

#print axioms biglineCompletion_largeBlocks_eq_of_exactH4Input
#print axioms coverProperColoring_of_exactH4Input_terminal_largeBlocks
#print axioms coverProperColoring_of_completionColorable_exactH4Input
#print axioms coverProperColoring_of_exactH4Input_representative_image
#print axioms coverProperColoring_of_exactH4Input_certified_image
#print axioms decode_encoded_toList_eq
#print axioms decoded_finset_eq_of_perm_encoded
#print axioms coverProperColoring_of_exactH4Input_certified_masks
#print axioms coverProperColoring_of_exactH4Input_representative_masks
#print axioms coverProperColoring_of_exactH4Input_certified_termRow
#print axioms coverProperColoring_of_exactH4Input_representative_termRow

end ExactH4CompletionReconstruction
