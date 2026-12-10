import LinearSpacePuncturedCompletion

/-!
`completionIn` commutes with injective vertex embeddings.
-/

namespace CompletionMapCommute

open Finset
open scoped Classical
open LinearSpacePuncturedCompletion

theorem exists_pair_preimage_of_subset_map
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (U : Finset α) {Q : Finset β}
    (hcard : Q.card = 2) (hsub : Q ⊆ U.map e) :
    ∃ p : Finset α, p ⊆ U ∧ p.card = 2 ∧ Q = p.map e := by
  classical
  rcases Finset.card_eq_two.mp hcard with ⟨x,y,hxy,rfl⟩
  have hxU : x ∈ U.map e := hsub (by simp)
  have hyU : y ∈ U.map e := hsub (by simp)
  rcases Finset.mem_map.mp hxU with ⟨x0,hx0,rfl⟩
  rcases Finset.mem_map.mp hyU with ⟨y0,hy0,rfl⟩
  refine ⟨{x0,y0}, ?_, ?_, ?_⟩
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx0
    · exact hy0
  · have hx0y0 : x0 ≠ y0 := by
      intro h
      apply hxy
      rw [← congrArg e h]
    exact Finset.card_pair hx0y0
  · ext z
    simp

theorem pairCompletionIn_map
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (U : Finset α) (large : Finset (Finset α)) :
    pairCompletionIn (U.map e) (large.image (Finset.map e)) =
      (pairCompletionIn U large).image (Finset.map e) := by
  classical
  ext Q
  constructor
  · intro hQ
    have hQU : Q ∈ (U.map e).powersetCard 2 := (Finset.mem_filter.mp hQ).1
    have hunc : ∀ B ∈ large.image (Finset.map e), ¬ Q ⊆ B := (Finset.mem_filter.mp hQ).2
    rcases Finset.mem_powersetCard.mp hQU with ⟨hsubU,hcard⟩
    rcases exists_pair_preimage_of_subset_map e U hcard hsubU with ⟨p,hpU,hpcard,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨p, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_powersetCard.mpr ⟨hpU,hpcard⟩
    · intro B hB hsub
      exact hunc (B.map e) (Finset.mem_image.mpr ⟨B,hB,rfl⟩) ((Finset.map_subset_map).mpr hsub)
  · intro hQ
    rcases Finset.mem_image.mp hQ with ⟨p,hp,rfl⟩
    have hpU0 : p ∈ U.powersetCard 2 := (Finset.mem_filter.mp hp).1
    have hunc : ∀ B ∈ large, ¬ p ⊆ B := (Finset.mem_filter.mp hp).2
    rcases Finset.mem_powersetCard.mp hpU0 with ⟨hpU,hpcard⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powersetCard.mpr
      constructor
      · intro z hz
        rcases Finset.mem_map.mp hz with ⟨x,hx,rfl⟩
        exact Finset.mem_map.mpr ⟨x,hpU hx,rfl⟩
      · rw [Finset.card_map]
        exact hpcard
    · intro B hB hsub
      rcases Finset.mem_image.mp hB with ⟨B0,hB0,rfl⟩
      have hpre : p ⊆ B0 := (Finset.map_subset_map).mp hsub
      exact hunc B0 hB0 hpre

theorem completionIn_map
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (U : Finset α) (large : Finset (Finset α)) :
    completionIn (U.map e) (large.image (Finset.map e)) =
      (completionIn U large).image (Finset.map e) := by
  classical
  rw [completionIn, completionIn, pairCompletionIn_map, Finset.image_union]

#print axioms completionIn_map

end CompletionMapCommute
