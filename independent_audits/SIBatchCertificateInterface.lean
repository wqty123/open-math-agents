import E19m.CertifiedCoverageDAG
import E19m.SIScanInsertionBridge
import E19m.SIMaximalEquivalence

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19SIBatchCertificateInterface

abbrev Fam := Finset (Finset (Fin 13))

/-- Exact compressed-certificate lane obligation.

`hlane` is the only scan/data-dependent coverage fact: for every certified parent,
every fresh legal size/intersection-pass insertion must be represented by a certified
child under an explicit permutation.  It may use parent validity; compressed certificate
implementations therefore normally also maintain `hcertvalid`. -/
structure BatchScanCertificate (Cert : Fam → Prop) : Prop where
  hcertvalid : ∀ R, Cert R → E19WeightedDegreeDeletion.ValidFam R
  hlane : ∀ R x, Cert R → E19WeightedDegreeDeletion.ValidFam R →
    E19SIScanInsertionBridge.SIScanInsertionOK R x →
    ∃ child : Fam, Cert child ∧
      ∃ π : Fin 13 ≃ Fin 13, child = img π (insert x R)

/-- Batch lane closure implies the representation-independent `SigGood` closure used by
the rooted no-omission theorem.  This is the precise semantic bridge from bitplane
scan predicates to the old exact-key final reduction. -/
theorem siggood_closure_of_batchScanCertificate
    {Cert : Fam → Prop} (hcert : BatchScanCertificate Cert) :
    ∀ W, Cert W → ∀ B,
      E19InvariantSignatureDeletion.SigGood E19SIExactKey.sikey W B →
      ∃ child : Fam, Cert child ∧
        ∃ π : Fin 13 ≃ Fin 13, child = img π (insert B W) := by
  intro W hcertW B hgood
  have hlegal : E19Sat.Legal W B := hgood.1
  have hfresh : B ∉ W := E19SIScanInsertionBridge.not_mem_of_legal hlegal
  have hmem : B ∈ insert B W := Finset.mem_insert_self B W
  have hmaximal : SizeInterMaximality.MaximalSI (insert B W) B :=
    (E19SIMaximalEquivalence.maximalSI_iff_sigmax_sikey (insert B W) B).mpr
      ⟨hmem, hgood.2⟩
  have hpass : SizeInterMaximality.SizeDominates W B ∧
      SizeInterMaximality.TiedPass W B :=
    (SizeInterMaximality.pass_iff_maximalSI_insert W B hfresh).mpr hmaximal
  exact hcert.hlane W B hcertW (hcert.hcertvalid W hcertW)
    ⟨hfresh, hlegal, hpass.1, hpass.2⟩

/-- A compressed batch certificate plus a certified root gives orbit-level coverage of
every valid labeled family. -/
theorem si_reach_of_batchScanCertificate
    {Cert : Fam → Prop} (hcert : BatchScanCertificate Cert)
    (hrootcert : Cert (∅ : Fam)) :
    ∀ H, E19WeightedDegreeDeletion.ValidFam H →
      ∃ W : Fam, Cert W ∧ ∃ e : Fin 13 ≃ Fin 13, W = img e H := by
  exact E19CertifiedCoverageDAG.si_reach_of_scanClosed_predicate Cert
    (siggood_closure_of_batchScanCertificate hcert) hrootcert

#print axioms siggood_closure_of_batchScanCertificate
#print axioms si_reach_of_batchScanCertificate

end E19SIBatchCertificateInterface
