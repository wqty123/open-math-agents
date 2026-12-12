import E19m.AnchorVacuity
import E19m.IntegratedC0T12
import E19m.IntegratedC0T13
import E19m.IntegratedC1T12
import E19m.IntegratedC1T13
import E19m.IntegratedC2T12
import E19m.IntegratedC2T13
import E19m.IntegratedC3T12
import E19m.IntegratedC4T12
import E19m.IntegratedC4T13
import E19m.IntegratedC5T12
import E19m.IntegratedC5T13
import E19m.IntegratedC6T12
import E19m.IntegratedC6T13
import E19m.IntegratedC7T12
import E19m.IntegratedC7T13
import E19m.IntegratedC8T12
import E19m.IntegratedC8T13
import E19m.IntegratedC9T12
import E19m.IntegratedC9T13
import E19m.IntegratedC10T12
import E19m.IntegratedC11T12
import E19m.IntegratedC11T13
import E19m.IntegratedC12T12
import E19m.IntegratedC12T13
import E19m.IntegratedC13T13
import E19m.IntegratedC14T12
import E19m.IntegratedC14T13

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Universal dispatcher for all 15 anchored core representatives at exact supports 12/13.
-/

open Finset E19Sat E19TerminalColoringBridge E19CliqueCoreRepresentatives

namespace E19AnchorCertificateDispatcher

theorem anchored_certificate_universal
    (ci : Fin 15) (T : ℕ) (hT12 : 12 ≤ T)
    (H : Finset (Finset (Fin 13)))
    (hsize2 : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card = T)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13,
      img σ (stateOf (coreMaskList ci) [] []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    CoverProperColoring H := by
  have hTle : T ≤ 13 := by
    rw [← hsupp]
    exact Finset.card_le_univ _
  have hTcases : T = 12 ∨ T = 13 := by omega
  fin_cases ci
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC0T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC0T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC1T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC1T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC2T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC2T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC3T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19AnchorVacuity.vacuous_c3_t13 H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC4T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC4T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC5T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC5T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC6T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC6T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC7T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC7T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC8T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC8T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC9T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC9T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC10T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19AnchorVacuity.vacuous_c10_t13 H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC11T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC11T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC12T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC12T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19AnchorVacuity.vacuous_c13_t12 H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC13T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
  · rcases hTcases with rfl | rfl
    · exact E19IntegratedC14T12.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore
    · exact E19IntegratedC14T13.cert_coloring H hsize2 hlinear hle5 hcost hsupp hcore

#print axioms anchored_certificate_universal

end E19AnchorCertificateDispatcher
