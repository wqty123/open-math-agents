import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-!
Standalone prototype for the explicit transport layer behind the six-clique core
classification.  It uses core9/D8 because that core has no private vertices: every
support vertex is determined by its incidence pattern in the six blocks.
-/

namespace E19Core9TransportProto

open Finset
open scoped Classical

abbrev Fam := Finset (Finset (Fin 13))

def fin8To13 (y : Fin 8) : Fin 13 := ⟨y.1, Nat.lt_trans y.2 (by decide)⟩

theorem fin8To13_injective : Function.Injective fin8To13 := by
  intro a b h
  apply Fin.ext
  simpa [fin8To13] using congrArg Fin.val h

/-- Incidence pattern of the eight core9 support vertices, in core-block indices. -/
def qOfRep (y : Fin 8) : Finset (Fin 6) :=
  match y.1 with
  | 0 => {0, 1, 4}
  | 1 => {0, 2, 5}
  | 2 => {0, 3}
  | 3 => {1, 2}
  | 4 => {1, 3, 5}
  | 5 => {2, 3, 4}
  | 6 => {4, 5}
  | _ => {5}

/-- The `i`th core9 block, presented through the incidence patterns above. -/
def core9Block (i : Fin 6) : Finset (Fin 13) :=
  ((Finset.univ : Finset (Fin 8)).filter fun y => i ∈ qOfRep y).image fin8To13

/-- Core9 as the family of its six blocks. -/
def core9State : Fam :=
  (Finset.univ : Finset (Fin 6)).image core9Block

/-- Exact positive transport theorem.

`x` is the semantic decomposition witness: its eight values are the input vertices
realizing the seven incidence patterns.  `hxmem` says that incidence in the input
blocks is exactly the representative incidence pattern, and `hxcover` says these
seven vertices cover the union of the input blocks. -/
theorem core9_transport_exact
    (A : Fin 6 → Finset (Fin 13))
    (x : Fin 8 → Fin 13)
    (hxinj : Function.Injective x)
    (hxmem : ∀ y : Fin 8, ∀ i : Fin 6, x y ∈ A i ↔ i ∈ qOfRep y)
    (hxcover : ∀ z : Fin 13,
      z ∈ (Finset.univ : Finset (Fin 6)).biUnion A → ∃ y : Fin 8, z = x y) :
    ∃ σ : Fin 13 ≃ Fin 13,
      ∀ i : Fin 6, (core9Block i).map σ.toEmbedding = A i := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair fin8To13 x fin8To13_injective hxinj
  refine ⟨σ, ?_⟩
  intro i
  apply Finset.ext
  intro z
  constructor
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
    unfold core9Block at hw
    rcases Finset.mem_image.mp hw with ⟨y, hyU, hwy⟩
    have hyq : i ∈ qOfRep y := (Finset.mem_filter.mp hyU).2
    have hmap : (Equiv.toEmbedding σ) w = x y := by
      change σ w = x y
      rw [← hwy]
      exact hσ y
    rw [hmap]
    exact (hxmem y i).mpr hyq
  · intro hz
    have hzU : z ∈ (Finset.univ : Finset (Fin 6)).biUnion A := by
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hz⟩
    rcases hxcover z hzU with ⟨y, rfl⟩
    have hyq : i ∈ qOfRep y := (hxmem y i).mp hz
    have hyb : fin8To13 y ∈ core9Block i := by
      unfold core9Block
      apply Finset.mem_image.mpr
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyq⟩, rfl⟩
    apply Finset.mem_map.mpr
    refine ⟨fin8To13 y, hyb, ?_⟩
    exact hσ y

/-- Core9 family transported exactly into the input family. -/
theorem core9_transport_state
    (A : Fin 6 → Finset (Fin 13))
    (x : Fin 8 → Fin 13)
    (hxinj : Function.Injective x)
    (hxmem : ∀ y : Fin 8, ∀ i : Fin 6, x y ∈ A i ↔ i ∈ qOfRep y)
    (hxcover : ∀ z : Fin 13,
      z ∈ (Finset.univ : Finset (Fin 6)).biUnion A → ∃ y : Fin 8, z = x y) :
    ∃ σ : Fin 13 ≃ Fin 13,
      core9State.image (Finset.map σ.toEmbedding) =
        (Finset.univ : Finset (Fin 6)).image A := by
  obtain ⟨σ, hσ⟩ := core9_transport_exact A x hxinj hxmem hxcover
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
    refine ⟨core9Block i, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · exact hσ i

end E19Core9TransportProto
