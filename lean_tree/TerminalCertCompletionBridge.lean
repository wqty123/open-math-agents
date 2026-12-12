import CompletionMaskReconstructionMin
import E19m.Bridge

/-!
Restriction of a terminal large-block certificate coloring to the decoded computational
pair-completion.  The certificate colors every large block and every pair edge linear against
that large family; members of the semantic pair completion are exactly such objects.
-/

namespace TerminalCertCompletionBridge

open Finset
open scoped Classical
open E19Split
open E19Atomic E19AtomicMask
open CompletionMaskReconstructionMin

theorem eligible_of_mem_semanticPairCompletion
    {B : Finset (Finset (Fin 13))} {A : Finset (Fin 13)} (hA : A ∈ semanticPairCompletion B) :
    eligible B A := by
  classical
  unfold semanticPairCompletion at hA
  rw [Finset.mem_union] at hA
  rcases hA with hA | hA
  · exact Or.inl hA
  · right
    rw [uncoveredPairLines, Finset.mem_filter] at hA
    have hp2raw : A ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hA.1
    have hcard2 : A.card = 2 := by
      have hs : A ⊆ (Finset.univ : Finset (Fin 13)) ∧ A.card = 2 := by
        simpa using hp2raw
      exact hs.2
    refine ⟨hcard2, ?_⟩
    intro U hU
    by_contra hle
    have hge : 2 ≤ (A ∩ U).card := by omega
    have hsub : A ∩ U ⊆ A := Finset.inter_subset_left
    have heq : A ∩ U = A := by
      apply Finset.eq_of_subset_of_card_le hsub
      omega
    have hAU : A ⊆ U := by
      intro x hx
      have hxint : x ∈ A ∩ U := by rw [heq]; exact hx
      exact (Finset.mem_inter.mp hxint).2
    exact hA.2 U hU hAU

theorem proper_coloring_semanticPairCompletion_of_colored
    {B : Finset (Finset (Fin 13))} (hcol : Colored B) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A Bc,
      A ∈ semanticPairCompletion B →
      Bc ∈ semanticPairCompletion B →
      A ≠ Bc → (A ∩ Bc).Nonempty → c A ≠ c Bc := by
  obtain ⟨c,hc⟩ := hcol
  refine ⟨c, ?_⟩
  intro A Bc hA hB hne hmeet
  exact hc A Bc
    (eligible_of_mem_semanticPairCompletion hA)
    (eligible_of_mem_semanticPairCompletion hB)
    hne hmeet

theorem proper_coloring_completeBlocks_of_colored_largeFamily
    {large : List Nat}
    (hbound : ∀ m ∈ large, m < 8192)
    (hcol : Colored (large.toFinset.image (decode 13))) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let Bfam : Finset (Finset (Fin 13)) := large.toFinset.image (decode 13)
  have hcomp := image_decode_completeBlocks_maskList large Bfam hbound rfl
  obtain ⟨c,hc⟩ := proper_coloring_semanticPairCompletion_of_colored hcol
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet
  have hA' : A ∈ semanticPairCompletion Bfam := by
    rw [← hcomp]
    exact hA
  have hB' : B ∈ semanticPairCompletion Bfam := by
    rw [← hcomp]
    exact hB
  exact hc A B hA' hB' hne hmeet

#print axioms proper_coloring_completeBlocks_of_colored_largeFamily

end TerminalCertCompletionBridge
