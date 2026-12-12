import E19m.SIBatchCertificateInterface

/-!
# Count alignment for state-major scan-edge coverage

This module isolates the finite no-omission argument behind the proposed scan layout.
For each certified parent, full-candidate scan shards determine a finite set of passing
insertions.  State-major edge shards determine the finite set of insertions that have an
explicit edge witness.  If every edge insertion passes and the two counts agree, the edge
set is the entire pass set; no target-definition cursor or catalog lookup is needed.
-/

namespace ScanCountAlignment

open E19SIBatchCertificateInterface

abbrev Fam := Finset (Finset (Fin 13))

/-- Abstract count-aligned scan-edge coverage.

`passCandidates R` is the finite universe of scan-accepted insertions computed by the
full-candidate scan shards.  `edgeCandidates R` is the finite set of insertions for
which the state-major edge stream contains a lane.  Both are proof-internal finite
evidence; neither needs to occur in an OMA reduction surface. -/
structure CountAlignedScanCertificate (Cert : Fam → Prop) where
  passCandidates : Fam → Finset (Finset (Fin 13))
  edgeCandidates : Fam → Finset (Finset (Fin 13))
  hpassmem : ∀ R B, Cert R → E19WeightedDegreeDeletion.ValidFam R →
    E19SIScanInsertionBridge.SIScanInsertionOK R B → B ∈ passCandidates R
  hedgesound : ∀ R B, Cert R → E19WeightedDegreeDeletion.ValidFam R →
    B ∈ edgeCandidates R →
    E19SIScanInsertionBridge.SIScanInsertionOK R B ∧
      ∃ child : Fam, Cert child ∧
        ∃ π : Fin 13 ≃ Fin 13, child = E19Sat.img π (insert B R)
  hcount : ∀ R, Cert R → E19WeightedDegreeDeletion.ValidFam R →
    (passCandidates R).card ≤ (edgeCandidates R).card

theorem edgeCandidates_eq_passCandidates {Cert : Fam → Prop}
    (h : CountAlignedScanCertificate Cert) {R : Fam}
    (hcert : Cert R) (hvalid : E19WeightedDegreeDeletion.ValidFam R) :
    h.edgeCandidates R = h.passCandidates R := by
  apply Finset.eq_of_subset_of_card_le
  · intro B hb
    have hsound := h.hedgesound R B hcert hvalid hb
    exact h.hpassmem R B hcert hvalid hsound.1
  · exact h.hcount R hcert hvalid

theorem edge_mem_of_scanInsertionOK {Cert : Fam → Prop}
    (h : CountAlignedScanCertificate Cert) {R : Fam} {B : Finset (Fin 13)}
    (hcert : Cert R) (hvalid : E19WeightedDegreeDeletion.ValidFam R)
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK R B) :
    B ∈ h.edgeCandidates R := by
  rw [edgeCandidates_eq_passCandidates h hcert hvalid]
  exact h.hpassmem R B hcert hvalid hscan

/-- Count-aligned state-major edge coverage is sufficient for the existing batch scan
closure interface. -/
theorem batchScanCertificate_of_countAligned {Cert : Fam → Prop}
    (hvalidcert : ∀ R, Cert R → E19WeightedDegreeDeletion.ValidFam R)
    (h : CountAlignedScanCertificate Cert) :
    BatchScanCertificate Cert where
  hcertvalid := hvalidcert
  hlane := by
    intro R B hcert hvalid hscan
    have hb := edge_mem_of_scanInsertionOK h hcert hvalid hscan
    exact (h.hedgesound R B hcert hvalid hb).2

#print axioms edgeCandidates_eq_passCandidates
#print axioms edge_mem_of_scanInsertionOK
#print axioms batchScanCertificate_of_countAligned

end ScanCountAlignment
