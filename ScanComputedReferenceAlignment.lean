import E19m.SIBatchCertificateInterface

/-!
# Alignment between computed scan children and canonical reference witnesses

This file isolates the simplified scan architecture in which the deterministic
full-candidate scan computation is responsible for pass/no-omission.  The external
edge/reference stream is not trusted for scan-pass correctness; it only has to provide,
for every computed passing insertion, a certified canonical child in the same permutation
orbit as the kernel-constructed insertion child.
-/

namespace ScanComputedReferenceAlignment

open E19SIBatchCertificateInterface

abbrev Fam := Finset (Finset (Fin 13))
abbrev Row := Finset (Fin 13)

/-- Proof-internal deterministic scan/reference alignment evidence.

`scanPass R` is the exact finite set of candidates produced by the deterministic scan.
`childOf R B` is the kernel-constructed insertion child for a passing candidate.
The only external-stream obligation is `hrefwitness`: every such computed child has a
certified canonical representative up to permutation. -/
structure ComputedReferenceAlignment (Cert : Fam → Prop) where
  scanPass : Fam → Finset Row
  childOf : Fam → Row → Fam
  hpasscomplete : ∀ R B, Cert R → E19WeightedDegreeDeletion.ValidFam R →
    E19SIScanInsertionBridge.SIScanInsertionOK R B → B ∈ scanPass R
  hpasssound : ∀ R B, Cert R → E19WeightedDegreeDeletion.ValidFam R →
    B ∈ scanPass R → E19SIScanInsertionBridge.SIScanInsertionOK R B
  hchildcorrect : ∀ R B, Cert R → E19WeightedDegreeDeletion.ValidFam R →
    B ∈ scanPass R → childOf R B = insert B R
  hrefwitness : ∀ R B, Cert R → E19WeightedDegreeDeletion.ValidFam R →
    B ∈ scanPass R →
    ∃ child : Fam, Cert child ∧
      ∃ π : Fin 13 ≃ Fin 13, child = E19Sat.img π (childOf R B)

/-- Once deterministic scan pass reflection is exact, reference-witness completeness
alone yields the existing batch scan closure.  No edge-wise scan-pass count alignment is
needed at this abstraction layer. -/
theorem batchScanCertificate_of_computedReferenceAlignment {Cert : Fam → Prop}
    (hvalidcert : ∀ R, Cert R → E19WeightedDegreeDeletion.ValidFam R)
    (h : ComputedReferenceAlignment Cert) :
    BatchScanCertificate Cert where
  hcertvalid := hvalidcert
  hlane := by
    intro R B hcert hvalid hscan
    have hb : B ∈ h.scanPass R := h.hpasscomplete R B hcert hvalid hscan
    rcases h.hrefwitness R B hcert hvalid hb with ⟨child, hcertchild, π, hchild⟩
    refine ⟨child, hcertchild, π, ?_⟩
    rw [hchild, h.hchildcorrect R B hcert hvalid hb]

#print axioms batchScanCertificate_of_computedReferenceAlignment

end ScanComputedReferenceAlignment
