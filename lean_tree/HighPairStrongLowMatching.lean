import HighPairFournierConcrete
import HighPairSupport13Cases

/-!
# Strong low-matching route for high-pair support thirteen

A strong low-matching certificate uses the five large-block colors on enough pair edges that
every residual pair degree is at most seven.  Then the degree-eight critical set in Fournier's
theorem is empty, so no forest argument is needed.  This file isolates that remaining combinatorial
existence problem as a single endpoint and shows that it closes both high-pair local cases.
-/

namespace HighPairStrongLowMatching

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open LowcliqueCriticalOrHighPairDichotomy
open LowcliqueHighPairLocalCases
open HighPairSupport13Cases
open FiniteH4SupportSplitSharpened
open HighPairR1R2Reduction
open HighPairEdgeColorReduction
open HighPairListEdgeColorReduction
open HighPairFournierReduction
open HighPairFournierConcrete

/-- Residual degree cap seven makes Fournier's critical forest condition vacuous. -/
theorem pairListColoring_of_lowMatching_residual7
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (low : pairBlocks L → Option (Fin 5))
    (hlow : LowMatchingCertificate L c5 low)
    (hdeg7 : ∀ v : Fin 13,
      ((residualPairEdges L low).filter fun e => v ∈ e).card ≤ 7) :
    ∃ cp : pairBlocks L → Fin 13, PairEdgeListColoring L c5 cp := by
  classical
  apply pairListColoring_of_lowMatching L c5 low hlow
  · intro v
    exact Nat.le_trans (hdeg7 v) (by norm_num)
  · intro B hsub hne
    rcases hne with ⟨x,hx⟩
    have hxdeg : ((residualPairEdges L low).filter fun e => x ∈ e).card = 8 := by
      have hxs := hsub hx
      simpa using hxs
    have hxle := hdeg7 x
    omega

/-- Arithmetic form of the defect amplification used by the strong route.  If a vertex has
pair degree `p`, large replication `r`, and receives fewer than `p-7` low-colored incident
edges, then among the `5-r` large colors absent at that vertex at least `r+1` colors fail to
cover it.  Support thirteen has `r≥1`, so a deficient high vertex misses at least two available
colors; this is the key leverage for the weighted maximum-matching analysis. -/
theorem strongLowMatching_miss_arithmetic {p r hit : ℕ}
    (hp : p + 2 * r ≤ 12) (_hp8 : 8 ≤ p) (hhit : hit + 7 < p) :
    r + 1 ≤ 5 - r - hit := by
  omega

/-- The remaining combinatorial theorem: after choosing a proper five-coloring of the large
blocks, one can precolor enough pair edges by the five large colors that residual pair degree is
at most seven everywhere.  No separate r1/r2 hypothesis is used. -/
def StrongLowMatchingEndpoint : Prop :=
  ∀ L S : Finset (Finset (Fin 13)),
    IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((largeBlocks L).biUnion id).card = 13 →
    (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    ∃ c5 : largeBlocks L → Fin 5,
      ProperLarge5Coloring L c5 ∧
      ∃ low : pairBlocks L → Option (Fin 5),
        LowMatchingCertificate L c5 low ∧
        ∀ v : Fin 13,
          ((residualPairEdges L low).filter fun e => v ∈ e).card ≤ 7

/-- A strong low-matching construction yields the large-five/pair-list certificate. -/
theorem large5PairListCertificate_of_strongLowMatching
    (L S : Finset (Finset (Fin 13)))
    (hcore : IsH4PeeledCore L S)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupport13 : ((largeBlocks L).biUnion id).card = 13)
    (hcolor : (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5)
    (hstrong : StrongLowMatchingEndpoint) :
    Large5PairListCertificate L := by
  classical
  obtain ⟨c5,hc5,low,hlow,hdeg7⟩ :=
    hstrong L S hcore hsize hle5 hlin hcov hsupport13 hcolor
  refine ⟨c5, hc5, ?_⟩
  exact pairListColoring_of_lowMatching_residual7 L c5 low hlow hdeg7

/-- The single strong construction closes the r1 high-pair endpoint. -/
theorem highPairR1ColorableEndpoint_of_strongLowMatching
    (hstrong : StrongLowMatchingEndpoint) :
    HighPairR1ColorableEndpoint := by
  intro L S v B hcore hsize hle5 hlin hcov hsupport13 hcolor hpv hinc hsizes
  exact exists_coloring_of_large5PairListCertificate L hsize hle5
    (large5PairListCertificate_of_strongLowMatching L S hcore hsize hle5 hlin hcov
      hsupport13 hcolor hstrong)

/-- The single strong construction also closes the r2 high-pair endpoint. -/
theorem highPairR2ColorableEndpoint_of_strongLowMatching
    (hstrong : StrongLowMatchingEndpoint) :
    HighPairR2ColorableEndpoint := by
  intro L S v B₁ B₂ hcore hsize hle5 hlin hcov hsupport13 hcolor hpv hne hinc hB1 hB2 hpdeg
  exact exists_coloring_of_large5PairListCertificate L hsize hle5
    (large5PairListCertificate_of_strongLowMatching L S hcore hsize hle5 hlin hcov
      hsupport13 hcolor hstrong)

/-- Consequently the whole sharpened high-pair support-thirteen endpoint follows from the one
remaining strong low-matching theorem. -/
theorem highPairColorableSupport13Endpoint_of_strongLowMatching
    (hstrong : StrongLowMatchingEndpoint) :
    HighPairColorableSupport13ColorableEndpoint :=
  highPairColorableSupport13Endpoint_of_r1r2
    (highPairR1ColorableEndpoint_of_strongLowMatching hstrong)
    (highPairR2ColorableEndpoint_of_strongLowMatching hstrong)

#print axioms pairListColoring_of_lowMatching_residual7
#print axioms large5PairListCertificate_of_strongLowMatching
#print axioms highPairColorableSupport13Endpoint_of_strongLowMatching

end HighPairStrongLowMatching
