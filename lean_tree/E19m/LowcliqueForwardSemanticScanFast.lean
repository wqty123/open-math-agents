import E19m.LowcliqueForwardSemanticScan
import E19m.LowcliqueLegalBitsetReflection
import E19m.LowcliqueLegalComputeBridge

/-!
Index-based semantic scan using the proved compressed legal bitset.

This is the first sound replacement for the prototype `candList` scan: it preserves the
same positive-only stream semantics, but candidate completeness comes from
`legalIndicesR_complete` rather than re-filtering all 8192 masks in the kernel.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E E19BS
open E19LowcliqueForwardReflection E19LowcliqueListEvidence
open E19LowcliqueForwardFast2 E19LowcliqueForwardEvidence E19LowcliqueForwardReplay
open E19LowcliqueForwardScan E19LowcliqueViableIso E19LowcliqueForwardSemanticScan
open E19LowcliqueLegalBitsetReflection E19LowcliqueLegalCompute E19LowcliqueLegalComputeBridge

namespace E19LowcliqueForwardSemanticScanFast

/-- Semantic legality gives a passing `legalBits` candidate in representative coordinates. -/
theorem encode_map_legalBits_of_legal {row : List Nat} (hwf : wfBlocks row = true)
    {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : stateOfMasks row = img e W)
    (hlegal : Legal W B) :
    legalBits row (encode (Finset.map e.toEmbedding B)) = true := by
  have hlegalimg : Legal (img e W) (B.map e.toEmbedding) := legal_img hlegal
  have hlegalrow : Legal (row.toFinset.image (decode 13)) (B.map e.toEmbedding) := by
    rwa [← stateOfMasks_eq_image_decode row, hstate]
  exact legalBits_of_legal hwf hlegalrow

/-- Row checker over compressed candidate indices.  The index list itself is now backed
by the proved legal-bitset reflection, not by the trusted implementation enumerator. -/
def checkRowCertR (parentTargets terminalTargets : List (List Nat))
    (rowP depth targetBits : Nat) (s : BS) : Bool × BS :=
  let parent := unpackP rowP depth
  consumeCertScan parentTargets terminalTargets rowP depth (costL parent) targetBits
    (legalIndicesC parent (costL parent)) s

/-- Representative-coordinate no-omission theorem for the compressed-index scan. -/
theorem childDisposition_of_checkRowCertR {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : List (List Nat)}
    (hrepP : ∀ row ∈ parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ terminalTargets, RepresentedState ι states (stateOfMasks row))
    (rowP depth targetBits : Nat) {s : BS}
    (haccept : (checkRowCertR parentTargets terminalTargets rowP depth targetBits s).1 = true)
    (hwf : wfBlocks (unpackP rowP depth) = true)
    {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : stateOfMasks (unpackP rowP depth) = img e W)
    (hlegal : Legal W B) :
    ChildDisposition ι states (insert B W) := by
  let parent := unpackP rowP depth
  let cand := encode (Finset.map e.toEmbedding B)
  have hlegalbits : legalBits parent cand = true :=
    encode_map_legalBits_of_legal hwf hstate hlegal
  obtain ⟨si, hsi, hcandeq⟩ := legalIndicesR_complete (row := parent) (cost := costL parent)
    rfl hlegalbits
  rw [legalIndicesR_eq_legalIndicesC] at hsi
  change (consumeCertScan parentTargets terminalTargets rowP depth (costL parent) targetBits
    (legalIndicesC parent (costL parent)) s).1 = true at haccept
  obtain ⟨a, payload, haction⟩ :=
    consumeCertScan_sound_scan parentTargets terminalTargets rowP depth (costL parent) targetBits
      (legalIndicesC parent (costL parent)) s haccept si hsi
  have hactioncand : scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload = true := by
    simpa [parent, hcandeq] using haction
  have hdisp := childDisposition_of_scanActionSemOK states hrepP hrepT hactioncand
  have hdec : decode 13 cand = Finset.map e.toEmbedding B := decode_encode (A := Finset.map e.toEmbedding B)
  rw [hdec, hstate] at hdisp
  exact childDisposition_transport_img states e hdisp

#print axioms childDisposition_of_checkRowCertR

end E19LowcliqueForwardSemanticScanFast
