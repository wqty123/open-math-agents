import HighPairEdgeColorReduction

/-!
# List-edge-coloring form of the r2 high-pair endpoint

The disjoint-palette reduction is only a sufficient special case: exact-five r2 rows can have
class-II pair graphs requiring nine edge colors.  The correct residual problem is therefore a
list-edge-coloring problem after choosing a proper five-coloring of the large blocks.  A pair
edge may reuse a large-block color exactly when no incident large block of either endpoint has
that color.
-/

namespace HighPairListEdgeColorReduction

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open LowcliqueCriticalOrHighPairDichotomy
open LowcliqueHighPairLocalCases
open HighPairR1R2Reduction
open HighPairEdgeColorReduction

/-- Properness predicate for a five-coloring of the large-block intersection family. -/
def ProperLarge5Coloring (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5) : Prop :=
  ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B

/-- A list edge coloring of the pair blocks relative to a fixed large-block coloring.
The list constraint is expressed negatively: a pair edge cannot use the color of any large
block it intersects.  Pair colors are already in the ambient thirteen-color palette. -/
def PairEdgeListColoring (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5) (cp : pairBlocks L → Fin 13) : Prop :=
  (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cp A ≠ cp B) ∧
    ∀ E : pairBlocks L, ∀ B : largeBlocks L,
      (E.1 ∩ B.1).Nonempty → cp E ≠ largePalette (c5 B)

/-- Combined list-edge-coloring certificate. -/
def Large5PairListCertificate (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ c5 : largeBlocks L → Fin 5, ProperLarge5Coloring L c5 ∧
    ∃ cp : pairBlocks L → Fin 13, PairEdgeListColoring L c5 cp

/-- A large-five/pair-list certificate yields the OMA proper coloring by using the fixed
large-block colors on large blocks and the list colors on pair blocks. -/
theorem exists_coloring_of_large5PairListCertificate
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hcert : Large5PairListCertificate L) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨c5,hc5,cp,hcp,hcp_large⟩ := hcert
  let color : L → Fin 13 := fun A =>
    if h3 : 3 ≤ A.1.card then
      largePalette (c5 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h3⟩⟩)
    else
      have h2 : A.1.card = 2 := by
        have hlo := hsize A.1 A.2
        have hhi := hle5 A.1 A.2
        omega
      cp ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h2⟩⟩
  refine ⟨color, ?_⟩
  intro A B hne hinter
  by_cases hA3 : 3 ≤ A.1.card <;> by_cases hB3 : 3 ≤ B.1.card
  · have hAmem : A.1 ∈ largeBlocks L := Finset.mem_filter.mpr ⟨A.2, hA3⟩
    have hBmem : B.1 ∈ largeBlocks L := Finset.mem_filter.mpr ⟨B.2, hB3⟩
    have hneL : (⟨A.1,hAmem⟩ : largeBlocks L) ≠ ⟨B.1,hBmem⟩ := by
      intro h
      exact hne (Subtype.ext (congrArg (fun z : largeBlocks L => z.1) h))
    have base := hc5 ⟨A.1,hAmem⟩ ⟨B.1,hBmem⟩ hneL hinter
    dsimp [color]
    rw [dif_pos hA3, dif_pos hB3]
    intro hpalette
    apply base
    apply Fin.ext
    have hv : (c5 ⟨A.1,hAmem⟩).1 = (c5 ⟨B.1,hBmem⟩).1 := by
      simpa [largePalette] using congrArg Fin.val hpalette
    exact hv
  · have hAmem : A.1 ∈ largeBlocks L := Finset.mem_filter.mpr ⟨A.2, hA3⟩
    have hB2 : B.1.card = 2 := by
      have hlo := hsize B.1 B.2
      have hhi := hle5 B.1 B.2
      omega
    have hBmem : B.1 ∈ pairBlocks L := Finset.mem_filter.mpr ⟨B.2, hB2⟩
    dsimp [color]
    rw [dif_pos hA3, dif_neg hB3]
    exact (hcp_large ⟨B.1,hBmem⟩ ⟨A.1,hAmem⟩ (by
      simpa [Finset.inter_comm] using hinter)).symm
  · have hBmem : B.1 ∈ largeBlocks L := Finset.mem_filter.mpr ⟨B.2, hB3⟩
    have hA2 : A.1.card = 2 := by
      have hlo := hsize A.1 A.2
      have hhi := hle5 A.1 A.2
      omega
    have hAmem : A.1 ∈ pairBlocks L := Finset.mem_filter.mpr ⟨A.2, hA2⟩
    dsimp [color]
    rw [dif_neg hA3, dif_pos hB3]
    exact hcp_large ⟨A.1,hAmem⟩ ⟨B.1,hBmem⟩ hinter
  · have hA2 : A.1.card = 2 := by
      have hlo := hsize A.1 A.2
      have hhi := hle5 A.1 A.2
      omega
    have hB2 : B.1.card = 2 := by
      have hlo := hsize B.1 B.2
      have hhi := hle5 B.1 B.2
      omega
    have hAmem : A.1 ∈ pairBlocks L := Finset.mem_filter.mpr ⟨A.2, hA2⟩
    have hBmem : B.1 ∈ pairBlocks L := Finset.mem_filter.mpr ⟨B.2, hB2⟩
    have hneP : (⟨A.1,hAmem⟩ : pairBlocks L) ≠ ⟨B.1,hBmem⟩ := by
      intro h
      exact hne (Subtype.ext (congrArg (fun z : pairBlocks L => z.1) h))
    have base := hcp ⟨A.1,hAmem⟩ ⟨B.1,hBmem⟩ hneP hinter
    dsimp [color]
    rw [dif_neg hA3, dif_neg hB3]
    exact base

/-- Residual r2 endpoint in list-edge-coloring form. -/
def HighPairR2ListEdgeColoringEndpoint : Prop :=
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
    Large5PairListCertificate L

/-- The list-edge-coloring residual endpoint implies the original r2 coloring endpoint. -/
theorem highPairR2ColorableEndpoint_of_listEdgeColoring
    (hlist : HighPairR2ListEdgeColoringEndpoint) :
    HighPairR2ColorableEndpoint := by
  intro L S v B₁ B₂ hcore hsize hle5 hlin hcov hsupport13 hcolor hpv hne hinc hB1 hB2 hpdeg
  exact exists_coloring_of_large5PairListCertificate L hsize hle5
    (hlist L S v B₁ B₂ hcore hsize hle5 hlin hcov hsupport13 hcolor hpv hne hinc hB1 hB2 hpdeg)

#print axioms exists_coloring_of_large5PairListCertificate
#print axioms highPairR2ColorableEndpoint_of_listEdgeColoring

end HighPairListEdgeColorReduction
