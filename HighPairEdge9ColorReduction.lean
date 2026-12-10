import LowcliqueCriticalOrHighPairDichotomy

/-!
# Nine-edge-coloring reduction for four-colorable large-block rows

When the large-block intersection graph is four-colorable, colors `0,...,3` can be used for
large blocks and colors `4,...,12` form a disjoint nine-color palette for pair edges.  This is
the correct disjoint-palette special case; unlike the false universal eight-palette route, it
matches the elementary Vizing bound for pair graphs of maximum degree at most eight.
-/

namespace HighPairEdge9ColorReduction

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter

/-- The pair blocks of the ambient complete family. -/
def pairBlocks (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun e => e.card = 2

/-- Function-style proper four-colorings of large blocks are exactly graph four-colorings. -/
theorem colorable4_finsetBlockIntersectionGraph_iff_exists_coloring
    {n : Nat} (C : Finset (Finset (Fin n))) :
    (finsetBlockIntersectionGraph C).Colorable 4 ↔
      ∃ c : C → Fin 4, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  constructor
  · intro hc
    obtain ⟨col⟩ := hc
    refine ⟨fun x => col x, ?_⟩
    intro A B hne hinter
    apply col.valid
    exact ⟨hne, hinter⟩
  · intro hc
    obtain ⟨c, hcproper⟩ := hc
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro A B hab
    exact hcproper A B hab.1 hab.2

/-- A proper nine-coloring of the pair blocks. -/
def PairEdgeColorable9 (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ cp : pairBlocks L → Fin 9,
    ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cp A ≠ cp B

/-- Embed the four large-block colors into the first part of the thirteen-color palette. -/
def largePalette4 (c : Fin 4) : Fin 13 := ⟨c.1, by omega⟩

/-- Embed nine pair-edge colors into the disjoint upper part `4,...,12`. -/
def pairPalette9 (c : Fin 9) : Fin 13 := ⟨c.1 + 4, by omega⟩

theorem largePalette4_ne_pairPalette9 (a : Fin 4) (b : Fin 9) :
    largePalette4 a ≠ pairPalette9 b := by
  intro h
  have hv : a.1 = b.1 + 4 := congrArg Fin.val h
  omega

/-- Disjoint-palette combination of a large-block four-coloring and a pair-block
edge-nine-coloring. -/
theorem exists_coloring_of_largeColorable4_pairEdgeColorable9
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlarge4 : (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 4)
    (hpair9 : PairEdgeColorable9 L) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨c4,hc4⟩ := (colorable4_finsetBlockIntersectionGraph_iff_exists_coloring
    (largeBlocks L)).mp hlarge4
  obtain ⟨cp,hcp⟩ := hpair9
  let largeOf : largeBlocks L → Fin 4 := c4
  let color : L → Fin 13 := fun A =>
    if h3 : 3 ≤ A.1.card then
      largePalette4 (largeOf ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h3⟩⟩)
    else
      have h2 : A.1.card = 2 := by
        have hlo := hsize A.1 A.2
        have hhi := hle5 A.1 A.2
        omega
      pairPalette9 (cp ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h2⟩⟩)
  refine ⟨color, ?_⟩
  intro A B hne hinter
  by_cases hA3 : 3 ≤ A.1.card <;> by_cases hB3 : 3 ≤ B.1.card
  · have hAmem : A.1 ∈ largeBlocks L := Finset.mem_filter.mpr ⟨A.2, hA3⟩
    have hBmem : B.1 ∈ largeBlocks L := Finset.mem_filter.mpr ⟨B.2, hB3⟩
    have hneL : (⟨A.1,hAmem⟩ : largeBlocks L) ≠ ⟨B.1,hBmem⟩ := by
      intro h
      exact hne (Subtype.ext (congrArg (fun z : largeBlocks L => z.1) h))
    have base := hc4 ⟨A.1,hAmem⟩ ⟨B.1,hBmem⟩ hneL hinter
    dsimp [color]
    rw [dif_pos hA3, dif_pos hB3]
    intro hpalette
    exact base (by
      apply Fin.ext
      simpa [largePalette4, largeOf] using congrArg Fin.val hpalette)
  · have hB2 : B.1.card = 2 := by
      have hlo := hsize B.1 B.2
      have hhi := hle5 B.1 B.2
      omega
    dsimp [color]
    rw [dif_pos hA3, dif_neg hB3]
    exact largePalette4_ne_pairPalette9 _ _
  · have hA2 : A.1.card = 2 := by
      have hlo := hsize A.1 A.2
      have hhi := hle5 A.1 A.2
      omega
    dsimp [color]
    rw [dif_neg hA3, dif_pos hB3]
    exact (largePalette4_ne_pairPalette9 _ _).symm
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
    have hv : (cp ⟨A.1, hAmem⟩).1 + 4 = (cp ⟨B.1, hBmem⟩).1 + 4 := by
      simpa [pairPalette9] using congrArg Fin.val hpalette
    have hv2 : (cp ⟨A.1, hAmem⟩).1 = (cp ⟨B.1, hBmem⟩).1 := by omega
    exact hv2

#print axioms exists_coloring_of_largeColorable4_pairEdgeColorable9

end HighPairEdge9ColorReduction
