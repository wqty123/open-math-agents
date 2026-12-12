import FiniteH4SupportSplitIntegration

namespace TestPos
open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter

theorem exists_unique_not_mem_of_card12 (U : Finset (Fin 13)) (hU : U.card = 12) :
    ∃! v : Fin 13, v ∉ U := by
  classical
  have hcompcard : ((Finset.univ : Finset (Fin 13)) \ U).card = 1 := by
    rw [Finset.card_univ_sdiff U]
    simp [hU]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcompcard
  refine ⟨v, ?_, ?_⟩
  · have hvu : v ∈ (Finset.univ : Finset (Fin 13)) \ U := by rw [hv]; simp
    exact (Finset.mem_sdiff.mp hvu).2
  · intro y hy
    have hyu : y ∈ (Finset.univ : Finset (Fin 13)) \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
    rw [hv] at hyu
    exact Finset.mem_singleton.mp hyu

def supportNatPos (U : Finset (Fin 13)) (x : Fin 13) : ℕ :=
  if x ∈ U then (U.sort (· ≤ ·)).idxOf x + 1 else 13

theorem supportNatPos_mem_range {U : Finset (Fin 13)} {x : Fin 13} (hx : x ∈ U) :
    1 ≤ supportNatPos U x ∧ supportNatPos U x ≤ U.card := by
  rw [supportNatPos, if_pos hx]
  have hxl : x ∈ U.sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
  have hlt := List.idxOf_lt_length_of_mem hxl
  have hlen : (U.sort (· ≤ ·)).length = U.card := Finset.length_sort (· ≤ ·)
  constructor
  · omega
  · rw [← hlen]
    omega

theorem supportNatPos_not_mem {U : Finset (Fin 13)} {x : Fin 13} (hx : x ∉ U) :
    supportNatPos U x = 13 := by
  rw [supportNatPos, if_neg hx]

theorem supportNatPos_injective (U : Finset (Fin 13)) (hU : U.card = 12) :
    Function.Injective (supportNatPos U) := by
  classical
  obtain ⟨v, hvout, hvuniq⟩ := exists_unique_not_mem_of_card12 U hU
  intro x y hxy
  unfold supportNatPos at hxy
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · rw [if_pos hx, if_pos hy] at hxy
    have hidx : (U.sort (· ≤ ·)).idxOf x = (U.sort (· ≤ ·)).idxOf y := by omega
    have hxl : x ∈ U.sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
    exact (List.idxOf_inj hxl).mp hidx
  · rw [if_pos hx, if_neg hy] at hxy
    have hxr := supportNatPos_mem_range (U:=U) (x:=x) hx
    have hval : (U.sort (· ≤ ·)).idxOf x + 1 ≤ 12 := by
      have := hxr.2
      rw [hU] at this
      simpa [supportNatPos, if_pos hx] using this
    omega
  · rw [if_neg hx, if_pos hy] at hxy
    have hyr := supportNatPos_mem_range (U:=U) (x:=y) hy
    have hval : (U.sort (· ≤ ·)).idxOf y + 1 ≤ 12 := by
      have := hyr.2
      rw [hU] at this
      simpa [supportNatPos, if_pos hy] using this
    omega
  · rw [if_neg hx, if_neg hy] at hxy
    have hxv : x = v := hvuniq x hx
    have hyv : y = v := hvuniq y hy
    exact hxv.trans hyv.symm

def supportPosEmbedding (U : Finset (Fin 13)) (hU : U.card = 12) : Fin 13 ↪ ℕ :=
  ⟨supportNatPos U, supportNatPos_injective U hU⟩

end TestPos

namespace TestPos
open Order8LowcliqueOMAAdapter

theorem pair_eq_of_card_two {A : Finset (Fin 13)} {v x : Fin 13}
    (hcard : A.card = 2) (hv : v ∈ A) (hx : x ∈ A) (hxv : x ≠ v) :
    A = {v, x} := by
  classical
  have hsub : ({v, x} : Finset (Fin 13)) ⊆ A := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hp : ({v, x} : Finset (Fin 13)).card = 2 := Finset.card_pair (Ne.symm hxv)
  have hle : A.card ≤ ({v, x} : Finset (Fin 13)).card := by rw [hcard, hp]
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

theorem block_through_unique_outside_is_pair
    (L : Finset (Finset (Fin 13))) (U : Finset (Fin 13)) (v x : Fin 13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hvout : v ∉ U)
    (houtside_unique : ∀ y : Fin 13, y ∉ U → y = v)
    (hULarge : U = (largeBlocks L).biUnion id)
    {A : Finset (Fin 13)} (hA : A ∈ L) (hvA : v ∈ A) (hvx : x ≠ v) (hxA : x ∈ A) :
    x ∈ U ∧ A = {v, x} := by
  classical
  have hvnotlarge : ¬ 3 ≤ A.card := by
    intro h3
    have hAlarge : A ∈ largeBlocks L := Finset.mem_filter.mpr ⟨hA, h3⟩
    have hvU0 : v ∈ (largeBlocks L).biUnion id :=
      Finset.mem_biUnion.mpr ⟨A, hAlarge, hvA⟩
    have hvU : v ∈ U := by rwa [← hULarge] at hvU0
    exact hvout hvU
  have hcard2 : A.card = 2 := by
    have h2 := hsize A hA
    omega
  have hxU : x ∈ U := by
    by_contra hxout
    have hxvEq : x = v := houtside_unique x hxout
    exact hvx hxvEq
  exact ⟨hxU, pair_eq_of_card_two hcard2 hvA hxA hvx⟩

end TestPos
