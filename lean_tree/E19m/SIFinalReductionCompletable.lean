import E19m.SICompletableReach

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19SIFinalReductionCompletable

abbrev Fam := Finset (Finset (Fin 13))

/-- Final finite-dense reduction using the correct completability-aware scan contract.
Unlike the older unconditional interface, scan transitions are required only for
insertions that can still complete to a dense target. -/
theorem biglineCompletionDenseSAT_of_completable_si_certificates
    {ι : Type*} (states : ι → Fam)
    (hscan : ∀ i B, E19InvariantSignatureDeletion.SigGood E19SIExactKey.sikey (states i) B →
      E19SIScanStepInterface.CompletableDense (insert B (states i)) →
      ∃ j π, states j = img π (insert B (states i)))
    (hterm : ∀ i,
      6 ≤ (states i).card ∧ (states i).card ≤ 11 ∧ 12 ≤ ((states i).biUnion id).card →
      E19TerminalColoringBridge.TerminalCertificateColoring (states i))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    SAT2023EFLInterface.BiglineCompletionDenseSAT := by
  intro B hB
  obtain ⟨i,e,hrep⟩ :=
    E19SICompletableReach.si_exactchild_reach_dense states hscan (i0 := i0) (e0 := e0) hroot B hB
  obtain ⟨hsize,hlin,hm6,hm11,hsupport,hcost⟩ := hB
  have hcardi : (states i).card = B.card := by
    rw [hrep]
    exact Finset.card_image_of_injective B (Finset.map_injective e.toEmbedding)
  have hsuppi : ((states i).biUnion id).card = (B.biUnion id).card := by
    rw [hrep]
    exact E19TerminalColoringBridge.card_support_image_perm B e
  have htarget : 6 ≤ (states i).card ∧ (states i).card ≤ 11 ∧
      12 ≤ ((states i).biUnion id).card := by
    rw [hcardi,hsuppi]
    exact ⟨hm6,hm11,hsupport⟩
  have hcerti := hterm i htarget
  have hcertimg0 : E19TerminalColoringBridge.TerminalCertificateColoring (img e B) :=
    hrep ▸ hcerti
  have hcertimg : E19TerminalColoringBridge.TerminalCertificateColoring
      (B.image (Finset.map e.toEmbedding)) := hcertimg0
  have hcertB : E19TerminalColoringBridge.TerminalCertificateColoring B :=
    E19TerminalColoringBridge.terminalCertificateColoring_of_image B e hcertimg
  exact E19SIFinalReduction.completionColorable_of_terminalCertificateColoring B hcertB

/-- Conditional finite-dense-H4 leaf using only completable scan coverage. -/
theorem finiteDenseH4_of_completable_si_certificates
    {ι : Type*} (states : ι → Fam)
    (hscan : ∀ i B, E19InvariantSignatureDeletion.SigGood E19SIExactKey.sikey (states i) B →
      E19SIScanStepInterface.CompletableDense (insert B (states i)) →
      ∃ j π, states j = img π (insert B (states i)))
    (hterm : ∀ i,
      6 ≤ (states i).card ∧ (states i).card ≤ 11 ∧ 12 ≤ ((states i).biUnion id).card →
      E19TerminalColoringBridge.TerminalCertificateColoring (states i))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    FiniteH4ExactLeafInterface.FiniteDenseH4 := by
  exact SAT2023EFLInterface.finiteDenseH4_of_biglineCompletionSAT
    (biglineCompletionDenseSAT_of_completable_si_certificates states hscan hterm
      (i0 := i0) (e0 := e0) hroot)

#print axioms biglineCompletionDenseSAT_of_completable_si_certificates
#print axioms finiteDenseH4_of_completable_si_certificates

end E19SIFinalReductionCompletable
