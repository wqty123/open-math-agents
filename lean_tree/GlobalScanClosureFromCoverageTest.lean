import Mathlib

namespace GlobalScanClosureFromCoverageTest

abbrev Fam13 := Finset (Finset (Fin 13))

def V (F : Fam13) : Prop :=
  (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
  (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23

theorem map_equivOne_apply (a : Finset (Fin 13)) :
    a.map (Equiv.refl (Fin 13)).toEmbedding = a := by
  ext v
  simp

theorem scanStep_redundant_of_globalCoverage
    (C : Finset Fam13)
    (coverage : ∀ G : Fam13, V G → G ∈ C)
    {F : Fam13} {x : Finset (Fin 13)}
    (_hF : F ∈ C) (_hxnot : x ∉ F)
    (hsize : ∀ a ∈ insert x F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ insert x F, ∀ b ∈ insert x F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ insert x F, (a.card.choose 2 - 1)) ≤ 23) :
    ∃ F' ∈ C, ∃ e : Fin 13 ≃ Fin 13,
      insert x F = F'.image (Finset.map e.toEmbedding) := by
  have hv : V (insert x F) := ⟨hsize, hlinear, hcost⟩
  refine ⟨insert x F, coverage _ hv, Equiv.refl _, ?_⟩
  ext A
  simp

#print axioms scanStep_redundant_of_globalCoverage

end GlobalScanClosureFromCoverageTest
