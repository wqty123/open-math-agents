import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Equiv.Fintype

/-!
Generic support transport for six-block clique cores.

If two six-block families have supports enumerated by equal-length injective maps whose
incidence in every block agrees exactly, then those enumerations extend to a global
permutation of the thirteen vertices transporting one family to the other.  The theorem
is independent of how the support enumerations were obtained; in particular, private
vertices may be matched by any bijection before applying it.
-/

namespace E19TransportSupports

open Finset
open scoped Classical

abbrev Fam := Finset (Finset (Fin 13))

theorem six_block_transport_exact {s : ℕ}
    (rep inp : Fin 6 → Finset (Fin 13))
    (x y : Fin s → Fin 13)
    (hxinj : Function.Injective x) (hyinj : Function.Injective y)
    (hxmem : ∀ j : Fin s, ∀ i : Fin 6, x j ∈ rep i ↔ y j ∈ inp i)
    (hxcover : ∀ z : Fin 13,
      z ∈ (Finset.univ : Finset (Fin 6)).biUnion rep → ∃ j : Fin s, z = x j)
    (hycover : ∀ z : Fin 13,
      z ∈ (Finset.univ : Finset (Fin 6)).biUnion inp → ∃ j : Fin s, z = y j) :
    ∃ σ : Fin 13 ≃ Fin 13,
      ∀ i : Fin 6, (rep i).map σ.toEmbedding = inp i := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair x y hxinj hyinj
  refine ⟨σ, ?_⟩
  intro i
  apply Finset.ext
  intro z
  constructor
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
    have hwU : w ∈ (Finset.univ : Finset (Fin 6)).biUnion rep := by
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hw⟩
    rcases hxcover w hwU with ⟨j, rfl⟩
    have hyq : y j ∈ inp i := (hxmem j i).mp hw
    have hmap : (Equiv.toEmbedding σ) (x j) = y j := hσ j
    rwa [hmap]
  · intro hz
    have hzU : z ∈ (Finset.univ : Finset (Fin 6)).biUnion inp := by
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hz⟩
    rcases hycover z hzU with ⟨j, rfl⟩
    have hq : x j ∈ rep i := (hxmem j i).mpr hz
    apply Finset.mem_map.mpr
    refine ⟨x j, hq, ?_⟩
    exact hσ j

/-- Family-level form of `six_block_transport_exact`. -/
theorem six_block_transport_state {s : ℕ}
    (rep inp : Fin 6 → Finset (Fin 13))
    (x y : Fin s → Fin 13)
    (hxinj : Function.Injective x) (hyinj : Function.Injective y)
    (hxmem : ∀ j : Fin s, ∀ i : Fin 6, x j ∈ rep i ↔ y j ∈ inp i)
    (hxcover : ∀ z : Fin 13,
      z ∈ (Finset.univ : Finset (Fin 6)).biUnion rep → ∃ j : Fin s, z = x j)
    (hycover : ∀ z : Fin 13,
      z ∈ (Finset.univ : Finset (Fin 6)).biUnion inp → ∃ j : Fin s, z = y j) :
    ∃ σ : Fin 13 ≃ Fin 13,
      ((Finset.univ : Finset (Fin 6)).image rep).image (Finset.map σ.toEmbedding) =
        (Finset.univ : Finset (Fin 6)).image inp := by
  obtain ⟨σ, hσ⟩ := six_block_transport_exact rep inp x y hxinj hyinj hxmem hxcover hycover
  refine ⟨σ, ?_⟩
  apply Finset.ext
  intro B
  constructor
  · intro hB
    rcases Finset.mem_image.mp hB with ⟨C, hC, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ i, (hσ i).symm⟩
  · intro hB
    rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨rep i, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · exact hσ i

end E19TransportSupports
