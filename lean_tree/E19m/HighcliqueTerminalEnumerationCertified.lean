import E19m.HighcliqueAbstractStates
import E19m.AnchorVacuity
import E19m.LinearCoverCostBridge
import E19m.TerminalCertC0T12
import E19m.TerminalCertC1T12
import E19m.TerminalCertC2T12
import E19m.TerminalCertC3T12
import E19m.TerminalCertC4T12
import E19m.TerminalCertC5T12
import E19m.TerminalCertC6T12
import E19m.TerminalCertC7T12
import E19m.TerminalCertC8T12
import E19m.TerminalCertC9T12
import E19m.TerminalCertC10T12
import E19m.TerminalCertC11T12
import E19m.TerminalCertC12T12
import E19m.TerminalCertC14T12
import E19m.TerminalCertC0T13
import E19m.TerminalCertC1T13
import E19m.TerminalCertC2T13
import E19m.TerminalCertC4T13
import E19m.TerminalCertC5T13
import E19m.TerminalCertC6T13
import E19m.TerminalCertC7T13
import E19m.TerminalCertC8T13
import E19m.TerminalCertC9T13
import E19m.TerminalCertC11T13
import E19m.TerminalCertC12T13
import E19m.TerminalCertC13T13
import E19m.TerminalCertC14T13

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Finite tagged union of all terminal enumeration certificates at exact supports 12 and 13.
-/

open Finset E19Sat E19TerminalColoringBridge E19HighcliqueAbstractStates
open E19HighcliqueLegality E19SupportReachability E19LinearCoverCostBridge
open E19CliqueCoreRepresentatives E19AnchorVacuity

namespace E19HighcliqueTerminalEnumerationCertified

theorem costF_eq_familyCost_of_size (W : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ W, 3 ≤ a.card ∧ a.card ≤ 5) :
    costF W = familyCost W := by
  unfold costF familyCost excessCost
  apply Finset.sum_congr rfl
  intro a ha
  exact costof_eq_choose_two_sub_one (hsize a ha).1 (hsize a ha).2

inductive TerminalIndex12
  | c0 (j : E19TerminalCertC0T12.TerminalNode)
  | c1 (j : E19TerminalCertC1T12.TerminalNode)
  | c2 (j : E19TerminalCertC2T12.TerminalNode)
  | c3 (j : E19TerminalCertC3T12.TerminalNode)
  | c4 (j : E19TerminalCertC4T12.TerminalNode)
  | c5 (j : E19TerminalCertC5T12.TerminalNode)
  | c6 (j : E19TerminalCertC6T12.TerminalNode)
  | c7 (j : E19TerminalCertC7T12.TerminalNode)
  | c8 (j : E19TerminalCertC8T12.TerminalNode)
  | c9 (j : E19TerminalCertC9T12.TerminalNode)
  | c10 (j : E19TerminalCertC10T12.TerminalNode)
  | c11 (j : E19TerminalCertC11T12.TerminalNode)
  | c12 (j : E19TerminalCertC12T12.TerminalNode)
  | c14 (j : E19TerminalCertC14T12.TerminalNode)

def terminalStates12 (j : TerminalIndex12) : Finset (Finset (Fin 13)) :=
  match j with
  | TerminalIndex12.c0 x => E19TerminalCertC0T12.terminalStates x
  | TerminalIndex12.c1 x => E19TerminalCertC1T12.terminalStates x
  | TerminalIndex12.c2 x => E19TerminalCertC2T12.terminalStates x
  | TerminalIndex12.c3 x => E19TerminalCertC3T12.terminalStates x
  | TerminalIndex12.c4 x => E19TerminalCertC4T12.terminalStates x
  | TerminalIndex12.c5 x => E19TerminalCertC5T12.terminalStates x
  | TerminalIndex12.c6 x => E19TerminalCertC6T12.terminalStates x
  | TerminalIndex12.c7 x => E19TerminalCertC7T12.terminalStates x
  | TerminalIndex12.c8 x => E19TerminalCertC8T12.terminalStates x
  | TerminalIndex12.c9 x => E19TerminalCertC9T12.terminalStates x
  | TerminalIndex12.c10 x => E19TerminalCertC10T12.terminalStates x
  | TerminalIndex12.c11 x => E19TerminalCertC11T12.terminalStates x
  | TerminalIndex12.c12 x => E19TerminalCertC12T12.terminalStates x
  | TerminalIndex12.c14 x => E19TerminalCertC14T12.terminalStates x

theorem terminal_certificate12 (j : TerminalIndex12) :
    TerminalCertificateColoring (terminalStates12 j) := by
  cases j with
  | c0 x => exact E19TerminalCertC0T12.terminal_certificate_state x
  | c1 x => exact E19TerminalCertC1T12.terminal_certificate_state x
  | c2 x => exact E19TerminalCertC2T12.terminal_certificate_state x
  | c3 x => exact E19TerminalCertC3T12.terminal_certificate_state x
  | c4 x => exact E19TerminalCertC4T12.terminal_certificate_state x
  | c5 x => exact E19TerminalCertC5T12.terminal_certificate_state x
  | c6 x => exact E19TerminalCertC6T12.terminal_certificate_state x
  | c7 x => exact E19TerminalCertC7T12.terminal_certificate_state x
  | c8 x => exact E19TerminalCertC8T12.terminal_certificate_state x
  | c9 x => exact E19TerminalCertC9T12.terminal_certificate_state x
  | c10 x => exact E19TerminalCertC10T12.terminal_certificate_state x
  | c11 x => exact E19TerminalCertC11T12.terminal_certificate_state x
  | c12 x => exact E19TerminalCertC12T12.terminal_certificate_state x
  | c14 x => exact E19TerminalCertC14T12.terminal_certificate_state x

theorem terminalEnumerationComplete12 :
    TerminalEnumerationComplete 12 terminalStates12 := by
  intro s hs
  have hsize : ∀ a ∈ s.1, 3 ≤ a.card ∧ a.card ≤ 5 := s.2.1.1
  have hlin : ∀ a ∈ s.1, ∀ b ∈ s.1, a ≠ b → (a ∩ b).card ≤ 1 := s.2.1.2.1
  have hcostfam : familyCost s.1 ≤ 23 := s.2.1.2.2.1
  have hcostF : costF s.1 ≤ 23 := by
    rw [costF_eq_familyCost_of_size s.1 hsize]
    exact hcostfam
  obtain ⟨ci, f, hfcore⟩ := s.2.2
  have hcoreState : ∃ σ : Fin 13 ≃ Fin 13,
      img σ (stateOf (coreMaskList ci) [] []) ⊆ s.1 := by
    refine ⟨f, ?_⟩
    change (stateOf (coreMaskList ci) [] []).image (Finset.map f.toEmbedding) ⊆ s.1
    rw [← canonicalCore_family_eq_stateOf ci]
    exact hfcore
  fin_cases ci
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC0T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c0 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC1T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c1 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC2T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c2 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC3T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c3 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC4T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c4 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC5T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c5 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC6T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c6 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC7T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c7 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC8T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c8 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC9T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c9 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC10T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c10 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC11T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c11 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC12T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c12 j, e, hj⟩
  · obtain ⟨σ, hσ⟩ := hcoreState
    exact False.elim (impossible_of_core_support_gt s.1 12 13 _ σ hs hσ
      core13_support_card (by norm_num))
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC14T12.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex12.c14 j, e, hj⟩

#print axioms terminal_certificate12
#print axioms terminalEnumerationComplete12

inductive TerminalIndex13
  | c0 (j : E19TerminalCertC0T13.TerminalNode)
  | c1 (j : E19TerminalCertC1T13.TerminalNode)
  | c2 (j : E19TerminalCertC2T13.TerminalNode)
  | c4 (j : E19TerminalCertC4T13.TerminalNode)
  | c5 (j : E19TerminalCertC5T13.TerminalNode)
  | c6 (j : E19TerminalCertC6T13.TerminalNode)
  | c7 (j : E19TerminalCertC7T13.TerminalNode)
  | c8 (j : E19TerminalCertC8T13.TerminalNode)
  | c9 (j : E19TerminalCertC9T13.TerminalNode)
  | c11 (j : E19TerminalCertC11T13.TerminalNode)
  | c12 (j : E19TerminalCertC12T13.TerminalNode)
  | c13 (j : E19TerminalCertC13T13.TerminalNode)
  | c14 (j : E19TerminalCertC14T13.TerminalNode)

def terminalStates13 (j : TerminalIndex13) : Finset (Finset (Fin 13)) :=
  match j with
  | TerminalIndex13.c0 x => E19TerminalCertC0T13.terminalStates x
  | TerminalIndex13.c1 x => E19TerminalCertC1T13.terminalStates x
  | TerminalIndex13.c2 x => E19TerminalCertC2T13.terminalStates x
  | TerminalIndex13.c4 x => E19TerminalCertC4T13.terminalStates x
  | TerminalIndex13.c5 x => E19TerminalCertC5T13.terminalStates x
  | TerminalIndex13.c6 x => E19TerminalCertC6T13.terminalStates x
  | TerminalIndex13.c7 x => E19TerminalCertC7T13.terminalStates x
  | TerminalIndex13.c8 x => E19TerminalCertC8T13.terminalStates x
  | TerminalIndex13.c9 x => E19TerminalCertC9T13.terminalStates x
  | TerminalIndex13.c11 x => E19TerminalCertC11T13.terminalStates x
  | TerminalIndex13.c12 x => E19TerminalCertC12T13.terminalStates x
  | TerminalIndex13.c13 x => E19TerminalCertC13T13.terminalStates x
  | TerminalIndex13.c14 x => E19TerminalCertC14T13.terminalStates x

theorem terminal_certificate13 (j : TerminalIndex13) :
    TerminalCertificateColoring (terminalStates13 j) := by
  cases j with
  | c0 x => exact E19TerminalCertC0T13.terminal_certificate_state x
  | c1 x => exact E19TerminalCertC1T13.terminal_certificate_state x
  | c2 x => exact E19TerminalCertC2T13.terminal_certificate_state x
  | c4 x => exact E19TerminalCertC4T13.terminal_certificate_state x
  | c5 x => exact E19TerminalCertC5T13.terminal_certificate_state x
  | c6 x => exact E19TerminalCertC6T13.terminal_certificate_state x
  | c7 x => exact E19TerminalCertC7T13.terminal_certificate_state x
  | c8 x => exact E19TerminalCertC8T13.terminal_certificate_state x
  | c9 x => exact E19TerminalCertC9T13.terminal_certificate_state x
  | c11 x => exact E19TerminalCertC11T13.terminal_certificate_state x
  | c12 x => exact E19TerminalCertC12T13.terminal_certificate_state x
  | c13 x => exact E19TerminalCertC13T13.terminal_certificate_state x
  | c14 x => exact E19TerminalCertC14T13.terminal_certificate_state x

theorem terminalEnumerationComplete13 :
    TerminalEnumerationComplete 13 terminalStates13 := by
  intro s hs
  have hsize : ∀ a ∈ s.1, 3 ≤ a.card ∧ a.card ≤ 5 := s.2.1.1
  have hlin : ∀ a ∈ s.1, ∀ b ∈ s.1, a ≠ b → (a ∩ b).card ≤ 1 := s.2.1.2.1
  have hcostfam : familyCost s.1 ≤ 23 := s.2.1.2.2.1
  have hcostF : costF s.1 ≤ 23 := by
    rw [costF_eq_familyCost_of_size s.1 hsize]
    exact hcostfam
  obtain ⟨ci, f, hfcore⟩ := s.2.2
  have hcoreState : ∃ σ : Fin 13 ≃ Fin 13,
      img σ (stateOf (coreMaskList ci) [] []) ⊆ s.1 := by
    refine ⟨f, ?_⟩
    change (stateOf (coreMaskList ci) [] []).image (Finset.map f.toEmbedding) ⊆ s.1
    rw [← canonicalCore_family_eq_stateOf ci]
    exact hfcore
  fin_cases ci
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC0T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c0 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC1T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c1 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC2T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c2 j, e, hj⟩
  · obtain ⟨σ, hσ⟩ := hcoreState
    exact False.elim (impossible_of_core_bounds s.1 13 9 21 _ σ hsize hcostF hs hσ
      core3_support_card core3_cost (by norm_num))
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC4T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c4 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC5T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c5 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC6T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c6 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC7T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c7 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC8T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c8 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC9T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c9 j, e, hj⟩
  · obtain ⟨σ, hσ⟩ := hcoreState
    exact False.elim (impossible_of_core_bounds s.1 13 12 22 _ σ hsize hcostF hs hσ
      core10_support_card core10_cost (by norm_num))
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC11T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c11 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC12T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c12 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC13T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c13 j, e, hj⟩
  · obtain ⟨j, e, hj⟩ := E19TerminalCertC14T13.canonical_terminal_coverage_upToPerm
        s.1 hsize hlin hcostF hs hcoreState
    exact ⟨TerminalIndex13.c14 j, e, hj⟩

#print axioms terminal_certificate13
#print axioms terminalEnumerationComplete13

theorem coverProperColoring_highclique_exact_support
    (T : ℕ)
    (L C : Finset (Finset (Fin 13))) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsizeL : ∀ a ∈ L, 2 ≤ a.card)
    (hlinL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : familyCost (L.filter fun b => 3 ≤ b.card) ≤ 23)
    (hsupport : (familySupport (L.filter fun b => 3 ≤ b.card)).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    CoverProperColoring L := by
  have hTle : T ≤ 13 := by
    rw [← hsupport]
    exact Finset.card_le_univ _
  have hTcases : T = 12 ∨ T = 13 := by omega
  rcases hTcases with rfl | rfl
  · exact coverProperColoring_of_highclique_terminal_enumeration
      12 terminalStates12 terminalEnumerationComplete12 terminal_certificate12
      L C hC hsub hsizeL hlinL hsize hcost hsupport hT12 hlinC hpairC
  · exact coverProperColoring_of_highclique_terminal_enumeration
      13 terminalStates13 terminalEnumerationComplete13 terminal_certificate13
      L C hC hsub hsizeL hlinL hsize hcost hsupport hT12 hlinC hpairC

#print axioms coverProperColoring_highclique_exact_support

end E19HighcliqueTerminalEnumerationCertified
