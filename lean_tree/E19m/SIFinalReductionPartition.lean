import E19m.SIFinalReductionScanInsertion
import E19m.ScanStepPartitionCore

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19SIFinalReductionPartition

abbrev Fam := Finset (Finset (Fin 13))

/-- Catalog certification induced by the chosen representative indexing. -/
def CatalogCertified {ι : Type*} (states : ι → Fam) : Fam → Prop :=
  fun F => ∃ i, states i = F

/-- Scan insertions that production must cover: executable acceptance plus exact
semantic completability.  Non-completable/dead insertions are outside the contract. -/
def ProductionAccepted (R : Fam) (x : Finset (Fin 13)) : Prop :=
  E19SIScanInsertionBridge.SIScanInsertionOK R x ∧
    E19SIScanStepInterface.CompletableDense (insert x R)

/-- End-to-end reduction for a finite covering family of parent/candidate partitions.
This is the OMA reduction-tree interface: leaves own scan chunks, while child
certificates are shared through the indexed catalog rather than copied. -/
theorem finiteDenseH4_of_scan_partitions
    {ι : Type*} (states : ι → Fam)
    (parts : List (Fam → Finset (Fin 13) → Prop))
    (hcoverp : ∀ R x, CatalogCertified states R → ProductionAccepted R x →
      ∃ P, P ∈ parts ∧ P R x)
    (hleaves : ∀ P, P ∈ parts →
      E19ScanStepPartitionCore.ScanStepOn2 (CatalogCertified states) ProductionAccepted P)
    (hterm : ∀ i,
      6 ≤ (states i).card ∧ (states i).card ≤ 11 ∧ 12 ≤ ((states i).biUnion id).card →
      E19TerminalColoringBridge.TerminalCertificateColoring (states i))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    FiniteH4ExactLeafInterface.FiniteDenseH4 := by
  apply E19SIFinalReductionScanInsertion.finiteDenseH4_of_scanInsertionOK_completable_coverage
    states _ hterm (i0 := i0) (e0 := e0) hroot
  intro i B hs hcomp
  have hcert : CatalogCertified states (states i) := ⟨i, rfl⟩
  have hacc : ProductionAccepted (states i) B := ⟨hs, hcomp⟩
  have hstream :=
    E19ScanStepPartitionCore.scanStep_all_of_partition2
      (CatalogCertified states) ProductionAccepted parts hcoverp hleaves
      (states i) B hcert hacc
  rcases hstream with ⟨Q, hQcert, π, hπ⟩
  rcases hQcert with ⟨j, hj⟩
  refine ⟨j, π, ?_⟩
  rw [hj]
  exact hπ

#print axioms finiteDenseH4_of_scan_partitions

end E19SIFinalReductionPartition
