import ExactH4BiglineExtraction
import SizeInterCoverageInterface
import CompletableScanCoverage

/-!
# Enumeration interface specialized to exact finite-H4 inputs

The exact finite-H4 input determines its large-block family.  If the size/intersection
enumeration certificate is scan-complete, that family is necessarily in the orbit of a
certified representative.  This file is the direct bridge from finite-H4 geometry to
DVFEC-style enumeration coverage.
-/

namespace ExactH4EnumerationInterface

open Finset
open scoped Classical
open FiniteH4MasterIntegration
open Order8LowcliqueOMAAdapter
open BiglineFamilyBasic SizeInterScanSemantics PermutationNoOmission
open ExactH4BiglineExtraction SizeInterCoverageInterface

/-- Scan-complete enumeration covers the large-block family of every exact finite-H4 input. -/
theorem exactH4_largeBlocks_certOrbit_of_scanCoverage
    (Certified : Finset (Finset (Fin 13)) → Prop)
    (hroot : Certified ∅)
    (hcertvalid : ∀ R, Certified R → ValidBigline R)
    (hcover : ∀ R x, Certified R → ScanInsertionOK R x →
      CertOrbit Certified (insert x R))
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) :
    CertOrbit Certified (largeBlocks L) := by
  exact all_validBigline_certOrbit_of_scanInsertionCoverage Certified hroot hcertvalid hcover
    (largeBlocks L) (validBigline_largeBlocks_of_exactH4Input h)

/-- Unpacked form used by terminal-coloring transport: some certified representative maps
by an explicit vertex permutation onto the actual large-block family. -/
theorem exists_certified_representative_of_exactH4
    (Certified : Finset (Finset (Fin 13)) → Prop)
    (hroot : Certified ∅)
    (hcertvalid : ∀ R, Certified R → ValidBigline R)
    (hcover : ∀ R x, Certified R → ScanInsertionOK R x →
      CertOrbit Certified (insert x R))
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) :
    ∃ R, Certified R ∧ ∃ e : Fin 13 ≃ Fin 13,
      PermutationAction.permFamily e R = largeBlocks L := by
  obtain ⟨R,hR,π,hπ⟩ := exactH4_largeBlocks_certOrbit_of_scanCoverage Certified hroot hcertvalid hcover h
  exact ⟨R,hR,π,hπ⟩

/-- Completable scan-complete enumeration also covers exact finite-H4 inputs, because
their large-block families are already dense targets.  This is the production form:
low-support terminal branches may be omitted, while internal dead states need not be
pruned. -/
theorem exactH4_largeBlocks_certOrbit_of_completableScanCoverage
    (Certified : Finset (Finset (Fin 13)) → Prop)
    (hroot : Certified ∅)
    (hcertvalid : ∀ R, Certified R → ValidBigline R)
    (hcover : ∀ R x, Certified R → ScanInsertionOK R x →
      CompletableBigline.Completable (insert x R) → CertOrbit Certified (insert x R))
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) :
    CertOrbit Certified (largeBlocks L) := by
  exact CompletableScanCoverage.all_completable_certOrbit_of_scanInsertionCoverage
    Certified hroot hcertvalid hcover (largeBlocks L)
    (completable_largeBlocks_of_exactH4Input h)

theorem exists_certified_representative_of_exactH4_completable
    (Certified : Finset (Finset (Fin 13)) → Prop)
    (hroot : Certified ∅)
    (hcertvalid : ∀ R, Certified R → ValidBigline R)
    (hcover : ∀ R x, Certified R → ScanInsertionOK R x →
      CompletableBigline.Completable (insert x R) → CertOrbit Certified (insert x R))
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) :
    ∃ R, Certified R ∧ ∃ e : Fin 13 ≃ Fin 13,
      PermutationAction.permFamily e R = largeBlocks L := by
  obtain ⟨R,hR,π,hπ⟩ := exactH4_largeBlocks_certOrbit_of_completableScanCoverage
    Certified hroot hcertvalid hcover h
  exact ⟨R,hR,π,hπ⟩

#print axioms exactH4_largeBlocks_certOrbit_of_completableScanCoverage
#print axioms exists_certified_representative_of_exactH4_completable

#print axioms exactH4_largeBlocks_certOrbit_of_scanCoverage
#print axioms exists_certified_representative_of_exactH4

end ExactH4EnumerationInterface
