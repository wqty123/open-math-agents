import E19m.HighcliqueTerminalEnumerationCompleteness
import E19m.AnchoredCoordinateLifting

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

/-- Coverage up to an unimportant vertex permutation.  This is the form naturally produced by
anchored saturation: a reachable state may be a core-fixing relabeling of the target family
rather than the target family literally.  It is sufficient because both terminal enumeration
and terminal colourings are permutation-invariant. -/
def CanonicalTerminalCoverageUpToPerm {ι : Type*}
    (certStates : ι → Finset (Finset (Fin 13)))
    (certCoreOf : ι → Fin 15) (T : ℕ) : Prop :=
  ∀ (ci : Fin 15) (W : Finset (Finset (Fin 13))),
    coreCanonicalFamily ci ⊆ W →
    FeasibleHighcliqueFamily T W →
    (familySupport W).card = T →
    ∃ i : ι, ∃ σ : Fin 13 ≃ Fin 13,
      certCoreOf i = ci ∧ certStates i = W.image (Finset.map σ.toEmbedding)

/-- Exact coverage is a special case of coverage up to permutation. -/
theorem canonicalTerminalCoverageUpToPerm_of_exact
    {ι : Type*} (certStates : ι → Finset (Finset (Fin 13)))
    (certCoreOf : ι → Fin 15) (T : ℕ)
    (hcover : CanonicalTerminalCoverage certStates certCoreOf T) :
    CanonicalTerminalCoverageUpToPerm certStates certCoreOf T := by
  intro ci W hcore hfeas hsup
  obtain ⟨i,hci,hstate⟩ := hcover ci W hcore hfeas hsup
  refine ⟨i,Equiv.refl _,hci,?_⟩
  rw [hstate]
  ext A
  simp

/-- Permutation coverage plus row correctness proves the canonical terminal obligation. -/
theorem terminalCertificateColoring_canonical_of_coverageUpToPerm
    {ι : Type*} (certStates : ι → Finset (Finset (Fin 13)))
    (certCoreOf : ι → Fin 15) (T : ℕ)
    (hcover : CanonicalTerminalCoverageUpToPerm certStates certCoreOf T)
    (hrows : TerminalRowsCorrect certStates T) :
    ∀ ci : Fin 15, ∀ W : Finset (Finset (Fin 13)),
      coreCanonicalFamily ci ⊆ W →
      FeasibleHighcliqueFamily T W →
      (familySupport W).card = T →
      TerminalCertificateColoring W := by
  intro ci W hcore hfeas hsup
  obtain ⟨i,σ,hci,hstate⟩ := hcover ci W hcore hfeas hsup
  have hsupportCert : ((certStates i).biUnion id).card = T := by
    rw [hstate, card_support_image_perm]
    exact hsup
  have hcert : TerminalCertificateColoring (certStates i) := hrows i hsupportCert
  rw [hstate] at hcert
  exact terminalCertificateColoring_of_image W σ hcert

/-- Permutation coverage implies the terminal-only enumeration-completeness interface.  The
extra certificate permutation is absorbed into the existential permutation already present in
`TerminalEnumerationComplete`. -/
theorem terminalEnumerationComplete_of_canonicalCoverageUpToPerm
    {ι : Type*} (certStates : ι → Finset (Finset (Fin 13)))
    (certCoreOf : ι → Fin 15) (T : ℕ)
    (hcover : CanonicalTerminalCoverageUpToPerm certStates certCoreOf T) :
    TerminalEnumerationComplete T certStates := by
  intro s hs
  let W0 := abstractStates T s
  have hfeas : FeasibleHighcliqueFamily T W0 := s.2.1
  obtain ⟨ci,f,hanchor⟩ := s.2.2
  have hready := terminal_anchor_canonical_enumeration_ready W0 T hfeas hs ci f hanchor
  let Wc := W0.image (Finset.map f.symm.toEmbedding)
  obtain ⟨j,σ,hjc,hstate⟩ := hcover ci Wc hready.2.2.1 hready.1 hready.2.1
  refine ⟨j,f.symm.trans σ,?_⟩
  rw [hstate]
  dsimp [Wc,W0]
  rw [Finset.image_image]
  apply Finset.image_congr
  intro A hA
  change Finset.map σ.toEmbedding (Finset.map f.symm.toEmbedding A) =
    Finset.map (f.symm.trans σ).toEmbedding A
  rw [Finset.map_map]
  ext x
  simp [Finset.mem_map]

/-- Final compression using the permutation-stable form of canonical coverage. -/
theorem terminalCertificateColoring_abstract_of_certificateUpToPerm
    {ι : Type*} (certStates : ι → Finset (Finset (Fin 13)))
    (certCoreOf : ι → Fin 15) (T : ℕ)
    (hcover : CanonicalTerminalCoverageUpToPerm certStates certCoreOf T)
    (hrows : TerminalRowsCorrect certStates T)
    (i : AbstractHighcliqueState T)
    (hsupport : ((abstractStates T i).biUnion id).card = T) :
    TerminalCertificateColoring (abstractStates T i) := by
  apply terminalCertificateColoring_abstract_of_canonical T _ i hsupport
  exact terminalCertificateColoring_canonical_of_coverageUpToPerm certStates certCoreOf T hcover hrows

#print axioms terminalEnumerationComplete_of_canonicalCoverageUpToPerm
#print axioms terminalCertificateColoring_abstract_of_certificateUpToPerm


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
