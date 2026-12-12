import E19m.SIFinalReductionCompletable
import E19m.SIScanToSigGood

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19SIFinalReductionScanInsertion

abbrev Fam := Finset (Finset (Fin 13))

/-- Production-facing finite-dense reduction: scan coverage may be phrased entirely
in the executable `SIScanInsertionOK` predicate, with semantic completability as the
only permitted dead-branch filter. -/
theorem finiteDenseH4_of_scanInsertionOK_completable_coverage
    {ι : Type*} (states : ι → Fam)
    (hcover : ∀ i B, E19SIScanInsertionBridge.SIScanInsertionOK (states i) B →
      E19SIScanStepInterface.CompletableDense (insert B (states i)) →
      ∃ j π, states j = img π (insert B (states i)))
    (hterm : ∀ i,
      6 ≤ (states i).card ∧ (states i).card ≤ 11 ∧ 12 ≤ ((states i).biUnion id).card →
      E19TerminalColoringBridge.TerminalCertificateColoring (states i))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    FiniteH4ExactLeafInterface.FiniteDenseH4 := by
  apply E19SIFinalReductionCompletable.finiteDenseH4_of_completable_si_certificates
    states _ hterm (i0 := i0) (e0 := e0) hroot
  intro i B hsig hcomp
  exact hcover i B
    (E19SIScanToSigGood.scanInsertionOK_of_sigGood hsig) hcomp

#print axioms finiteDenseH4_of_scanInsertionOK_completable_coverage

end E19SIFinalReductionScanInsertion
