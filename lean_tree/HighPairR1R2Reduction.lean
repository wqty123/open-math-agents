import HighPairSupport13Cases
import FiniteH4SupportSplitSharpened

/-!
# Reduction of the high-pair endpoint to the `r=1` and `r=2` local cases

Support thirteen rules out the one-point (`r=0`) case.  Hence the sharpened high-pair endpoint
splits exactly into the unique-enlarged-line case and the two-enlarged-lines case.  This file is
only the geometric case split; it deliberately leaves the two residual coloring problems as
separate endpoints.
-/

namespace HighPairR1R2Reduction

open Finset
open scoped Classical
open LowcliqueHighPairLocalCases
open LowcliqueColorableMasterSplit
open LowcliqueOnePointExtension
open HighPairSupport13Cases
open FiniteH4SupportSplitSharpened
open Order8LowcliqueOMAAdapter
open LowcliqueCriticalOrHighPairDichotomy

/-- High-pair support-thirteen instances with exactly one incident large block. -/
def HighPairR1ColorableEndpoint : Prop :=
  ∀ (L S : Finset (Finset (Fin 13))) (v : Fin 13) (B : Finset (Fin 13)),
    IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((largeBlocks L).biUnion id).card = 13 →
    (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card →
    largeIncident L v = {B} →
    ((B.card = 3 ∧ pairDeg L v = 10) ∨
     (B.card = 4 ∧ pairDeg L v = 9) ∨
     (B.card = 5 ∧ pairDeg L v = 8)) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- High-pair support-thirteen instances with exactly two incident large blocks, both triples. -/
def HighPairR2ColorableEndpoint : Prop :=
  ∀ (L S : Finset (Finset (Fin 13))) (v : Fin 13) (B₁ B₂ : Finset (Fin 13)),
    IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((largeBlocks L).biUnion id).card = 13 →
    (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card →
    B₁ ≠ B₂ →
    largeIncident L v = {B₁, B₂} →
    B₁.card = 3 →
    B₂.card = 3 →
    pairDeg L v = 8 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The sharpened high-pair endpoint reduces exactly to its two support-thirteen local cases. -/
theorem highPairColorableSupport13Endpoint_of_r1r2
    (hr1 : HighPairR1ColorableEndpoint)
    (hr2 : HighPairR2ColorableEndpoint) :
    HighPairColorableSupport13ColorableEndpoint := by
  intro L S hcore hsize hle5 hlin hcov hsupport13 hcolor hpvexist
  rcases hpvexist with ⟨v, hpv⟩
  rcases highPairDegree_support13_cases L S hcore.1 hsize hle5 hlin hcov hsupport13 hpv with h1 | h2
  · rcases h1 with ⟨B, hinc, hsizes⟩
    exact hr1 L S v B hcore hsize hle5 hlin hcov hsupport13 hcolor hpv hinc hsizes
  · rcases h2 with ⟨B₁, B₂, hne, hinc, hB1, hB2, hpdeg⟩
    exact hr2 L S v B₁ B₂ hcore hsize hle5 hlin hcov hsupport13 hcolor hpv hne hinc hB1 hB2 hpdeg

#print axioms highPairColorableSupport13Endpoint_of_r1r2

end HighPairR1R2Reduction
