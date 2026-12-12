import PermutationNoOmission
import SizeInterScanSemantics

namespace CertifiedTerminalSplit

open PermutationNoOmission SizeInterScanSemantics BiglineFamilyBasic

/-- Certified states can be split into scan-closed nodes and terminal nodes.  Terminal
nodes need no edge certificate because cost alone rules out every semantic insertion. -/
def SplitCertified (scanCert terminalCert : Finset (Finset (Fin 13)) → Prop)
    (H : Finset (Finset (Fin 13))) : Prop :=
  scanCert H ∨ terminalCert H

theorem certOrbit_mono {V : Type} [DecidableEq V]
    {C D : Finset (Finset V) → Prop} {H : Finset (Finset V)}
    (hincl : ∀ R, C R → D R) :
    CertOrbit C H → CertOrbit D H := by
  intro h
  rcases h with ⟨R, hR, horb⟩
  exact ⟨R, hincl R hR, horb⟩

/-- Generic terminal-split coverage theorem.  This is the architectural reason the
millions of cost-22/23 DVFEC states do not need scan-node/edge certificates: they only
need terminal certification and coloring; cost rules out insertions. -/
theorem scanInsertionCoverage_split
    {scanCert terminalCert : Finset (Finset (Fin 13)) → Prop}
    (hscanCover : ∀ R x, scanCert R → ScanInsertionOK R x →
      CertOrbit scanCert (insert x R))
    (hterminalNoScan : ∀ R x, terminalCert R → ¬ ScanInsertionOK R x) :
    ∀ R x, SplitCertified scanCert terminalCert R → ScanInsertionOK R x →
      CertOrbit (SplitCertified scanCert terminalCert) (insert x R) := by
  intro R x hcert hscan
  rcases hcert with hs | ht
  · apply certOrbit_mono
    · intro Q hQ
      exact Or.inl hQ
    · exact hscanCover R x hs hscan
  · exact False.elim (hterminalNoScan R x ht hscan)

/-- Standard cost terminal predicate. -/
def CostTerminal (H : Finset (Finset (Fin 13))) : Prop :=
  ValidBigline H ∧ 22 ≤ familyCost H

theorem not_scanInsertionOK_of_costTerminal
    {R : Finset (Finset (Fin 13))} {x : Finset (Fin 13)} (h : CostTerminal R) :
    ¬ ScanInsertionOK R x := by
  exact not_scanInsertionOK_of_familyCost_ge22 h.2

#print axioms scanInsertionCoverage_split
#print axioms not_scanInsertionOK_of_costTerminal

end CertifiedTerminalSplit
