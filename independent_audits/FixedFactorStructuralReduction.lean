import HighPairFournierConcrete

/-!
# Fixed-factor structural reduction for exact-five high-pair rows

This file records the precise proposition-level interface for the fixed round-robin factor
method.  It does not prove the structural existence theorem; it isolates exactly what remains
to be proved after the already formalized Fournier reduction.
-/

namespace FixedFactorStructuralReduction

open Finset
open scoped Classical
open HighPairFournierReduction
open HighPairFournierConcrete
open HighPairListEdgeColorReduction
open HighPairEdgeColorReduction
open Order8LowcliqueOMAAdapter

/-- Canonical representative of a residue modulo 13. -/
def mod13 (n : Nat) : Fin 13 := ⟨n % 13, Nat.mod_lt _ (by norm_num)⟩

/-- The opposite pair at offset `z ∈ {1,…,6}` in round-robin factor `r`. -/
def factorPair (r : Fin 5) (z : Nat) : Finset (Fin 13) :=
  {mod13 (r.val + z), mod13 (r.val + 13 - z)}

/-- Membership in fixed round-robin factor `r`. -/
def IsFactorEdge (r : Fin 5) (e : Finset (Fin 13)) : Prop :=
  ∃ z : Nat, z ∈ Finset.Icc 1 6 ∧ e = factorPair r z

/-- Both endpoints of `e` avoid every large block of color `c`. -/
def EndpointsAvoidColor (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5) (e : Finset (Fin 13)) (c : Fin 5) : Prop :=
  ∀ B : largeBlocks L, c5 B = c → ¬ (e ∩ B.1).Nonempty

/-- No large block contains the pair edge `e`.  For exact peeled rows this is normally
redundant because size-two blocks are precisely uncovered pair lines, but keeping it explicit
makes the fixed-factor rule independent of that convention. -/
def UncoveredByLarge (L : Finset (Finset (Fin 13))) (e : Finset (Fin 13)) : Prop :=
  ∀ B ∈ L, ¬ e ⊆ B

/-- Eligibility of a pair edge for its fixed factor color. -/
def FixedFactorEligible (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5) (e : Finset (Fin 13)) (c : Fin 5) : Prop :=
  IsFactorEdge c e ∧ EndpointsAvoidColor L c5 e c ∧ UncoveredByLarge L e

/-- Canonical low-edge assignment induced by the five fixed round-robin factors. -/
noncomputable def fixedFactorLow (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5) : pairBlocks L → Option (Fin 5) :=
  fun E =>
    if h : ∃ c : Fin 5, FixedFactorEligible L c5 E.1 c then
      some (Classical.choose h)
    else
      none

/-- The exact finite structural obligation for the fixed-factor method.  The first conjunct
says that independently chosen eligible factor edges form valid disjoint low matchings; the
other two are the Fournier degree and critical-forest invariants. -/
def FixedFactorCertificate (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5) : Prop :=
  LowMatchingCertificate L c5 (fixedFactorLow L c5) ∧
    (∀ v : Fin 13,
      ((residualPairEdges L (fixedFactorLow L c5)).filter fun e => v ∈ e).card ≤ 8) ∧
    (∀ B : Finset (Fin 13),
      B ⊆ Finset.univ.filter (fun v =>
        ((residualPairEdges L (fixedFactorLow L c5)).filter fun e => v ∈ e).card = 8) →
      B.Nonempty →
      ∃ x ∈ B,
        ((residualPairEdges L (fixedFactorLow L c5)).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)

/-- Fixed-factor certificates instantiate the already concrete Fournier low-matching chain. -/
theorem pairListColoring_of_fixedFactorCertificate
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (hcert : FixedFactorCertificate L c5) :
    ∃ cp : pairBlocks L → Fin 13, PairEdgeListColoring L c5 cp := by
  exact HighPairFournierConcrete.pairListColoring_of_lowMatching_concreteFourier
    L c5 (fixedFactorLow L c5) hcert.1 hcert.2.1 hcert.2.2

/-- The remaining mathematical theorem: existence of a proper large-block coloring whose
fixed-factor low edges satisfy the matching, degree, and forest obligations. -/
def FixedFactorStructuralSolution (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ c5 : largeBlocks L → Fin 5,
    ProperLarge5Coloring L c5 ∧ FixedFactorCertificate L c5

/-- A structural fixed-factor solution is a complete large-five/pair-list certificate. -/
theorem large5PairListCertificate_of_fixedFactorStructuralSolution
    (L : Finset (Finset (Fin 13)))
    (hsol : FixedFactorStructuralSolution L) :
    Large5PairListCertificate L := by
  obtain ⟨c5,hproper,hcert⟩ := hsol
  obtain ⟨cp,hcp⟩ := pairListColoring_of_fixedFactorCertificate L c5 hcert
  exact ⟨c5,hproper,cp,hcp⟩

end FixedFactorStructuralReduction
