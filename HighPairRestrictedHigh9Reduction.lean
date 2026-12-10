import HighPairEdge9ColorReduction

/-!
# Restricted high-nine pair-coloring reduction

Empirically, exact-five r2 rows do not need the full mixed thirteen-color list-edge problem.
Pair edges can be colored only with `4,...,12`; color `4` is forbidden precisely at vertices of
large blocks already colored `4`.  This file gives the exact semantic interface that turns such a
restricted pair coloring into a proper thirteen-coloring.
-/

namespace HighPairRestrictedHigh9Reduction

open Finset
open scoped Classical
open HighPairEdge9ColorReduction
open Order8LowcliqueOMAAdapter

/-- A proper five-coloring of the large blocks. -/
def ProperLarge5Coloring (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5) : Prop :=
  ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B

/-- Embed a large five-palette color into the low part of the thirteen-color palette. -/
def largePalette5 (c : Fin 5) : Fin 13 := ⟨c.1, by omega⟩

/-- Embed the restricted pair palette index `0,...,8` as actual colors `4,...,12`. -/
def restrictedPairPalette (c : Fin 9) : Fin 13 := ⟨c.1 + 4, by omega⟩

/-- Proper restricted high-nine coloring.  Index `0` is actual color `4` and may not touch any
large block whose large color is also `4`.  Indices `1,...,8` are automatically disjoint from the
large palette. -/
def RestrictedHigh9PairColoring (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5) (cp : pairBlocks L → Fin 9) : Prop :=
  (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cp A ≠ cp B) ∧
    ∀ E : pairBlocks L, cp E = 0 →
      ∀ B : largeBlocks L, c5 B = 4 → (E.1 ∩ B.1).Nonempty → False

/-- Combine a proper large-five coloring with a restricted high-nine pair coloring. -/
theorem exists_coloring_of_large5_restrictedHigh9
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (c5 : largeBlocks L → Fin 5)
    (hc5 : ProperLarge5Coloring L c5)
    (cp : pairBlocks L → Fin 9)
    (hcp : RestrictedHigh9PairColoring L c5 cp) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let color : L → Fin 13 := fun A =>
    if h3 : 3 ≤ A.1.card then
      largePalette5 (c5 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h3⟩⟩)
    else
      have h2 : A.1.card = 2 := by
        have hlo := hsize A.1 A.2
        have hhi := hle5 A.1 A.2
        omega
      restrictedPairPalette (cp ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h2⟩⟩)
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
      simpa [largePalette5] using congrArg Fin.val hpalette
    exact hv
  · have hB2 : B.1.card = 2 := by
      have hlo := hsize B.1 B.2
      have hhi := hle5 B.1 B.2
      omega
    have hBmem : B.1 ∈ pairBlocks L := Finset.mem_filter.mpr ⟨B.2, hB2⟩
    have hAmem : A.1 ∈ largeBlocks L := Finset.mem_filter.mpr ⟨A.2, hA3⟩
    dsimp [color]
    rw [dif_pos hA3, dif_neg hB3]
    intro hpalette
    have hv : (c5 ⟨A.1,hAmem⟩).1 = (cp ⟨B.1,hBmem⟩).1 + 4 := by
      simpa [largePalette5, restrictedPairPalette] using congrArg Fin.val hpalette
    have hci : (c5 ⟨A.1,hAmem⟩).1 = 4 := by omega
    have hcp0 : cp ⟨B.1,hBmem⟩ = 0 := by
      apply Fin.ext
      omega
    have hc4 : c5 ⟨A.1,hAmem⟩ = 4 := by
      apply Fin.ext
      exact hci
    have hinter' : (B.1 ∩ A.1).Nonempty := by
      rwa [Finset.inter_comm]
    exact hcp.2 ⟨B.1,hBmem⟩ hcp0 ⟨A.1,hAmem⟩ hc4 hinter' 
  · have hA2 : A.1.card = 2 := by
      have hlo := hsize A.1 A.2
      have hhi := hle5 A.1 A.2
      omega
    have hAmem : A.1 ∈ pairBlocks L := Finset.mem_filter.mpr ⟨A.2, hA2⟩
    have hBmem : B.1 ∈ largeBlocks L := Finset.mem_filter.mpr ⟨B.2, hB3⟩
    dsimp [color]
    rw [dif_neg hA3, dif_pos hB3]
    intro hpalette
    have hv : (cp ⟨A.1,hAmem⟩).1 + 4 = (c5 ⟨B.1,hBmem⟩).1 := by
      simpa [largePalette5, restrictedPairPalette] using congrArg Fin.val hpalette
    have hci : (c5 ⟨B.1,hBmem⟩).1 = 4 := by omega
    have hcp0 : cp ⟨A.1,hAmem⟩ = 0 := by
      apply Fin.ext
      omega
    have hc4 : c5 ⟨B.1,hBmem⟩ = 4 := by
      apply Fin.ext
      exact hci
    exact hcp.2 ⟨A.1,hAmem⟩ hcp0 ⟨B.1,hBmem⟩ hc4 hinter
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
    have base := hcp.1 ⟨A.1,hAmem⟩ ⟨B.1,hBmem⟩ hneP hinter
    dsimp [color]
    rw [dif_neg hA3, dif_neg hB3]
    intro hpalette
    apply base
    apply Fin.ext
    have hv : (cp ⟨A.1,hAmem⟩).1 + 4 = (cp ⟨B.1,hBmem⟩).1 + 4 := by
      simpa [restrictedPairPalette] using congrArg Fin.val hpalette
    omega

#print axioms exists_coloring_of_large5_restrictedHigh9

end HighPairRestrictedHigh9Reduction
