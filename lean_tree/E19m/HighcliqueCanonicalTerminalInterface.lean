import E19m.HighcliqueTerminalEnumerationCompleteness

/-!
Canonical terminal-certificate interface.

After the abstract anchored-state reduction, finite terminal proofcert data only has to cover
canonical-coordinate families.  This file separates the two remaining kernel obligations:
coverage (every canonical feasible terminal family is represented by a certified state) and
terminal-row correctness (every represented terminal state has a certificate colouring).
-/

namespace E19HighcliqueCanonicalTerminalInterface

open Finset
open E19HighcliqueAbstractStates
open E19HighcliqueTerminalEnumerationCompleteness
open E19HighcliqueLegality
open E19HighcliqueCensusTransport
open E19TerminalColoringBridge

/-- The finite certified state list covers every canonical feasible terminal family.  In the
bitstream instantiation, `certStates` are the trie nodes and `certCoreOf` identifies which of
the 15 anchored cores generated that node. -/
def CanonicalTerminalCoverage {ι : Type*}
    (certStates : ι → Finset (Finset (Fin 13)))
    (certCoreOf : ι → Fin 15) (T : ℕ) : Prop :=
  ∀ (ci : Fin 15) (W : Finset (Finset (Fin 13))),
    coreCanonicalFamily ci ⊆ W →
    FeasibleHighcliqueFamily T W →
    (familySupport W).card = T →
    ∃ i : ι, certCoreOf i = ci ∧ certStates i = W

/-- Every certified terminal state has the required terminal colouring. -/
def TerminalRowsCorrect {ι : Type*}
    (certStates : ι → Finset (Finset (Fin 13))) (T : ℕ) : Prop :=
  ∀ i : ι, ((certStates i).biUnion id).card = T →
    TerminalCertificateColoring (certStates i)

/-- Coverage plus row correctness proves the canonical terminal obligation. -/
theorem terminalCertificateColoring_canonical_of_coverage
    {ι : Type*} (certStates : ι → Finset (Finset (Fin 13)))
    (certCoreOf : ι → Fin 15) (T : ℕ)
    (hcover : CanonicalTerminalCoverage certStates certCoreOf T)
    (hrows : TerminalRowsCorrect certStates T) :
    ∀ ci : Fin 15, ∀ W : Finset (Finset (Fin 13)),
      coreCanonicalFamily ci ⊆ W →
      FeasibleHighcliqueFamily T W →
      (familySupport W).card = T →
      TerminalCertificateColoring W := by
  intro ci W hcore hfeas hsup
  obtain ⟨i,hci,hstate⟩ := hcover ci W hcore hfeas hsup
  have hterm := hrows i (by
    rw [hstate]
    exact hsup)
  rwa [hstate] at hterm

/-- Final compression of terminal proofcert obligations: canonical coverage and terminal-row
correctness imply the universal terminal obligation on all abstract anchored states. -/
theorem terminalCertificateColoring_abstract_of_certificate
    {ι : Type*} (certStates : ι → Finset (Finset (Fin 13)))
    (certCoreOf : ι → Fin 15) (T : ℕ)
    (hcover : CanonicalTerminalCoverage certStates certCoreOf T)
    (hrows : TerminalRowsCorrect certStates T)
    (i : AbstractHighcliqueState T)
    (hsupport : ((abstractStates T i).biUnion id).card = T) :
    TerminalCertificateColoring (abstractStates T i) := by
  apply terminalCertificateColoring_abstract_of_canonical T _ i hsupport
  exact terminalCertificateColoring_canonical_of_coverage certStates certCoreOf T hcover hrows


/-- Canonical coverage implies the terminal-only enumeration-completeness interface.  The
permutation needed for an arbitrary abstract terminal state is exactly the inverse of its
anchor permutation. -/
theorem terminalEnumerationComplete_of_canonicalCoverage
    {ι : Type*} (certStates : ι → Finset (Finset (Fin 13)))
    (certCoreOf : ι → Fin 15) (T : ℕ)
    (hcover : CanonicalTerminalCoverage certStates certCoreOf T) :
    TerminalEnumerationComplete T certStates := by
  intro s hs
  let W0 := abstractStates T s
  have hfeas : FeasibleHighcliqueFamily T W0 := s.2.1
  obtain ⟨ci,f,hanchor⟩ := s.2.2
  have hready := terminal_anchor_canonical_enumeration_ready W0 T hfeas hs ci f hanchor
  let Wc := W0.image (Finset.map f.symm.toEmbedding)
  obtain ⟨j,hjc,hstate⟩ := hcover ci Wc hready.2.2.1 hready.1 hready.2.1
  refine ⟨j,f.symm,?_⟩
  rw [hstate]

#print axioms terminalEnumerationComplete_of_canonicalCoverage

#print axioms terminalCertificateColoring_abstract_of_certificate
#print axioms terminalCertificateColoring_canonical_of_coverage

end E19HighcliqueCanonicalTerminalInterface
