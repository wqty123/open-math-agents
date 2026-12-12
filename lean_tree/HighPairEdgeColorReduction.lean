import HighPairR1R2Reduction

/-!
# Edge-coloring reduction for the high-pair support-thirteen lane

If the large blocks are properly five-colored and the pair blocks have a proper eight-coloring
(as edges of the pair graph), then the two palettes can be placed disjointly inside `Fin 13`.
This isolates the genuinely graph-theoretic part of the r2 lane: proving that the pair graph
is eight-edge-colorable.  No list-coloring or missing-color argument is used in the reduction
itself.
-/

namespace HighPairEdgeColorReduction

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open LowcliqueCriticalOrHighPairDichotomy
open HighPairR1R2Reduction
open LowcliqueHighPairLocalCases

/-- The pair blocks of the ambient complete family. -/
def pairBlocks (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun e => e.card = 2

/-- A proper eight-coloring of the pair blocks, equivalently an eight-edge-coloring of the
simple graph formed by the uncovered pairs. -/
def PairEdgeColorable8 (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ cp : pairBlocks L → Fin 8,
    ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cp A ≠ cp B

/-- Embed the five large-block colors into the first part of the thirteen-color palette. -/
def largePalette (c : Fin 5) : Fin 13 := ⟨c.1, by omega⟩

/-- Embed the eight pair-edge colors into the disjoint upper part of the palette. -/
def pairPalette (c : Fin 8) : Fin 13 := ⟨c.1 + 5, by omega⟩

theorem largePalette_ne_pairPalette (a : Fin 5) (b : Fin 8) :
    largePalette a ≠ pairPalette b := by
  intro h
  have hv : a.1 = b.1 + 5 := congrArg Fin.val h
  omega

/-- Disjoint-palette combination of a large-block five-coloring and a pair-block
edge-eight-coloring. -/
theorem exists_coloring_of_largeColorable5_pairEdgeColorable8
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlarge5 : (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5)
    (hpair8 : PairEdgeColorable8 L) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨c5,hc5⟩ := (colorable5_finsetBlockIntersectionGraph_iff_exists_coloring
    (largeBlocks L)).mp hlarge5
  obtain ⟨cp,hcp⟩ := hpair8
  let largeOf : largeBlocks L → Fin 5 := c5
  let color : L → Fin 13 := fun A =>
    if h3 : 3 ≤ A.1.card then
      largePalette (largeOf ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h3⟩⟩)
    else
      have h2 : A.1.card = 2 := by
        have hlo := hsize A.1 A.2
        have hhi := hle5 A.1 A.2
        omega
      pairPalette (cp ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h2⟩⟩)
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
    exact base (by
      apply Fin.ext
      simpa [largePalette, largeOf] using congrArg Fin.val hpalette)
  · have hB2 : B.1.card = 2 := by
      have hlo := hsize B.1 B.2
      have hhi := hle5 B.1 B.2
      omega
    dsimp [color]
    rw [dif_pos hA3, dif_neg hB3]
    exact largePalette_ne_pairPalette _ _
  · have hA2 : A.1.card = 2 := by
      have hlo := hsize A.1 A.2
      have hhi := hle5 A.1 A.2
      omega
    dsimp [color]
    rw [dif_neg hA3, dif_pos hB3]
    exact (largePalette_ne_pairPalette _ _).symm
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
    intro hpalette
    apply base
    apply Fin.ext
    have hv : (cp ⟨A.1, hAmem⟩).1 + 5 = (cp ⟨B.1, hBmem⟩).1 + 5 := by
      simpa [pairPalette] using congrArg Fin.val hpalette
    have hv2 : (cp ⟨A.1, hAmem⟩).1 = (cp ⟨B.1, hBmem⟩).1 := by omega
    exact hv2

/-- The remaining graph-theoretic endpoint for the r2 case.  It says that the uncovered-pair
graph of every admissible r2 instance has a proper eight-edge-coloring. -/
def HighPairR2PairEdge8Endpoint : Prop :=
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
    PairEdgeColorable8 L

/-- Once the pair graph is eight-edge-colorable, the r2 endpoint follows immediately by the
disjoint-palette construction. -/
theorem highPairR2ColorableEndpoint_of_pairEdge8
    (hpair : HighPairR2PairEdge8Endpoint) :
    HighPairR2ColorableEndpoint := by
  intro L S v B₁ B₂ hcore hsize hle5 hlin hcov hsupport13 hcolor hpv hne hinc hB1 hB2 hpdeg
  exact exists_coloring_of_largeColorable5_pairEdgeColorable8 L hsize hle5 hcolor
    (hpair L S v B₁ B₂ hcore hsize hle5 hlin hcov hsupport13 hcolor hpv hne hinc hB1 hB2 hpdeg)

#print axioms exists_coloring_of_largeColorable5_pairEdgeColorable8
#print axioms highPairR2ColorableEndpoint_of_pairEdge8

end HighPairEdgeColorReduction
