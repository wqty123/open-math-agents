import BiglineCompletionInterface
import E19m.TerminalColoringBridge
import E19m.DVFECCorrectness

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19WeightedFinalReduction

abbrev Fam := Finset (Finset (Fin 13))


/-- On size-3/4/5 big lines, the atomic scan cost is exactly `choose 2 - 1`. -/
theorem costF_eq_biglineCost_of_size35 (B : Finset (Finset (Fin 13)))
    (hsize : ∀ b ∈ B, 3 ≤ b.card ∧ b.card ≤ 5) :
    E19Sat.costF B = SAT2023EFLInterface.biglineCost B := by
  unfold E19Sat.costF SAT2023EFLInterface.biglineCost
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨h3,h5⟩ := hsize u hu
  unfold E19Sat.costof
  by_cases hc3 : u.card = 3
  · simp [hc3]
  · by_cases hc4 : u.card = 4
    · simp [hc4]
      norm_num [Nat.choose]
    · have hc5 : u.card = 5 := by omega
      simp [hc5]
      norm_num [Nat.choose]

/-- Terminal greedy certificates colour exactly the blocks of the uncovered-pair completion. -/
theorem completionColorable_of_terminalCertificateColoring
    (B : Finset (Finset (Fin 13)))
    (hcert : E19TerminalColoringBridge.TerminalCertificateColoring B) :
    SAT2023EFLInterface.CompletionColorable B := by
  obtain ⟨c,hc⟩ := hcert
  refine ⟨c,?_⟩
  intro a ha b hb hne hmeet
  apply hc
  · rw [SAT2023EFLInterface.biglineCompletion, Finset.mem_union] at ha
    rcases ha with haB | haP
    · exact Or.inl haB
    · rw [SAT2023EFLInterface.uncoveredPairs, Finset.mem_filter] at haP
      rw [SAT2023EFLInterface.allPairs13, Finset.mem_powersetCard] at haP
      refine Or.inr ⟨haP.1.2,?_⟩
      intro U hU
      rw [Finset.inter_comm]
      exact SAT2023EFLInterface.card_inter_le_one_of_big_uncovered_pair haP.1.2 (haP.2 U hU)
  · rw [SAT2023EFLInterface.biglineCompletion, Finset.mem_union] at hb
    rcases hb with hbB | hbP
    · exact Or.inl hbB
    · rw [SAT2023EFLInterface.uncoveredPairs, Finset.mem_filter] at hbP
      rw [SAT2023EFLInterface.allPairs13, Finset.mem_powersetCard] at hbP
      refine Or.inr ⟨hbP.1.2,?_⟩
      intro U hU
      rw [Finset.inter_comm]
      exact SAT2023EFLInterface.card_inter_le_one_of_big_uncovered_pair hbP.1.2 (hbP.2 U hU)
  · exact hne
  · exact hmeet

/-- The exact finite dense branch follows from the weighted enumeration step and terminal
certificate step.  The two hypotheses are precisely the two executable-certificate interfaces:
`hscan` for DVWM0004 and `hterm` for D13G-style terminal witnesses. -/
theorem biglineCompletionDenseSAT_of_weighted_certificates
    {ι : Type*} (states : ι → Fam)
    (hscan : ∀ i B, E19WeightedDegreeDeletion.DegGoodW (fun n => 5*n) (states i) B →
      ∃ j π, states j = img π (insert B (states i)))
    (hterm : ∀ i,
      6 ≤ (states i).card ∧ (states i).card ≤ 11 ∧ 12 ≤ ((states i).biUnion id).card →
      E19TerminalColoringBridge.TerminalCertificateColoring (states i))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    SAT2023EFLInterface.BiglineCompletionDenseSAT := by
  intro B hB
  obtain ⟨hsize,hlin,hm6,hm11,hsupport,hcost⟩ := hB
  have hcostF : E19Sat.costF B ≤ 23 := by
    rw [costF_eq_biglineCost_of_size35 B hsize]
    exact hcost
  have hV : E19WeightedDegreeDeletion.ValidFam B := ⟨hsize,hlin,hcostF⟩
  obtain ⟨i,e,hrep⟩ :=
    E19DVFECCorrectness.weighted_dvfec_reach states (fun n => 5*n) hscan (i0 := i0) (e0 := e0) hroot B hV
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
  exact completionColorable_of_terminalCertificateColoring B hcertB

/-- Final finite-dense-H4 reduction, conditional only on the two executable certificate facts. -/
theorem finiteDenseH4_of_weighted_certificates
    {ι : Type*} (states : ι → Fam)
    (hscan : ∀ i B, E19WeightedDegreeDeletion.DegGoodW (fun n => 5*n) (states i) B →
      ∃ j π, states j = img π (insert B (states i)))
    (hterm : ∀ i,
      6 ≤ (states i).card ∧ (states i).card ≤ 11 ∧ 12 ≤ ((states i).biUnion id).card →
      E19TerminalColoringBridge.TerminalCertificateColoring (states i))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    FiniteH4ExactLeafInterface.FiniteDenseH4 := by
  exact SAT2023EFLInterface.finiteDenseH4_of_biglineCompletionSAT
    (biglineCompletionDenseSAT_of_weighted_certificates states hscan hterm (i0 := i0) (e0 := e0) hroot)

#print axioms completionColorable_of_terminalCertificateColoring
#print axioms biglineCompletionDenseSAT_of_weighted_certificates
#print axioms finiteDenseH4_of_weighted_certificates

end E19WeightedFinalReduction
