import LowcliqueHighPairLocalCases
import LowcliqueCriticalOrHighPairDichotomy
import Order8LowcliqueOMAAdapter

/-!
# r1/r2 high-pair endpoint interfaces

This lightweight reconstruction records the residual r2 coloring endpoint used by the
edge-coloring and list-edge-coloring reductions.
-/

namespace HighPairR1R2Reduction

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open LowcliqueCriticalOrHighPairDichotomy
open LowcliqueHighPairLocalCases

/-- Residual r2 coloring endpoint after prioritizing the r1 local geometry. -/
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

end HighPairR1R2Reduction
