import FiniteH4SupportSplitIntegration

namespace TestSupport12
open Finset
open scoped Classical

theorem exists_unique_not_mem_of_card12 (U : Finset (Fin 13)) (hU : U.card = 12) :
    ∃! v : Fin 13, v ∉ U := by
  classical
  have hcompcard : ((Finset.univ : Finset (Fin 13)) \ U).card = 1 := by
    rw [Finset.card_univ_diff U]
    simp [hU]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcompcard
  refine ⟨v, ?_, ?_⟩
  · have hvu : v ∈ (Finset.univ : Finset (Fin 13)) \ U := by rw [hv]; simp
    exact (Finset.mem_sdiff.mp hvu).2
  · intro y hy
    have hyu : y ∈ (Finset.univ : Finset (Fin 13)) \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
    rw [hv] at hyu
    exact Finset.mem_singleton.mp hyu

end TestSupport12
