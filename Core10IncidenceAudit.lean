import Mathlib

/-!
Incidence-preserving permutations from finite type counts.

For six-block families on `Fin 13`, if two families have the same number of vertices of
every incidence type, then there is a global permutation of `Fin 13` preserving every
vertex's incidence type.  This is stronger and simpler than support transport: private
vertices are handled automatically, and unused vertices are just the empty incidence type.
-/

namespace E19IncidencePerm

open Finset
open scoped Classical

noncomputable section

def incSet (A : Fin 6 → Finset (Fin 13)) (z : Fin 13) : Finset (Fin 6) :=
  (Finset.univ : Finset (Fin 6)).filter fun i => z ∈ A i

lemma mem_incSet {A : Fin 6 → Finset (Fin 13)} {z : Fin 13} {i : Fin 6} :
    i ∈ incSet A z ↔ z ∈ A i := by
  simp [incSet]

def typedVertices (A : Fin 6 → Finset (Fin 13)) (q : Finset (Fin 6)) :=
  {z : Fin 13 // incSet A z = q}

instance typedVerticesFinite (A : Fin 6 → Finset (Fin 13)) (q : Finset (Fin 6)) :
    Finite (typedVertices A q) :=
  Finite.of_injective Subtype.val Subtype.val_injective

instance typedVerticesFintype (A : Fin 6 → Finset (Fin 13)) (q : Finset (Fin 6)) :
    Fintype (typedVertices A q) := Fintype.ofFinite _

/-- The finite partition lemma: equality of every incidence-type population gives a
global incidence-preserving permutation. -/
theorem exists_perm_preserving_incSet
    (rep inp : Fin 6 → Finset (Fin 13))
    (hcount : ∀ q : Finset (Fin 6),
      Fintype.card (typedVertices rep q) = Fintype.card (typedVertices inp q)) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ z : Fin 13,
      incSet inp (σ z) = incSet rep z := by
  let piece : ∀ q : Finset (Fin 6), typedVertices rep q ≃ typedVertices inp q :=
    fun q => Fintype.equivOfCardEq (hcount q)
  let mid :
      (Σ q : Finset (Fin 6), typedVertices rep q) ≃
      (Σ q : Finset (Fin 6), typedVertices inp q) :=
    Equiv.sigmaCongrRight piece
  let σ : Fin 13 ≃ Fin 13 :=
    (Equiv.sigmaFiberEquiv (incSet rep)).symm.trans
      (mid.trans (Equiv.sigmaFiberEquiv (incSet inp)))
  refine ⟨σ, ?_⟩
  intro z
  change incSet inp ((Equiv.sigmaFiberEquiv (incSet inp))
    (mid ((Equiv.sigmaFiberEquiv (incSet rep)).symm z))) = incSet rep z
  rw [show (Equiv.sigmaFiberEquiv (incSet rep)).symm z =
    ⟨incSet rep z, ⟨z, rfl⟩⟩ from rfl]
  change incSet inp ((Equiv.sigmaFiberEquiv (incSet inp))
    (mid ⟨incSet rep z, ⟨z, rfl⟩⟩)) = incSet rep z
  rw [show mid ⟨incSet rep z, ⟨z, rfl⟩⟩ =
    ⟨incSet rep z, piece (incSet rep z) ⟨z, rfl⟩⟩ from rfl]
  change incSet inp ((piece (incSet rep z) ⟨z, rfl⟩).1) = incSet rep z
  exact (piece (incSet rep z) ⟨z, rfl⟩).2

lemma mem_block_perm_of_incSet
    {rep inp : Fin 6 → Finset (Fin 13)} {σ : Fin 13 ≃ Fin 13}
    (hσ : ∀ z : Fin 13, incSet inp (σ z) = incSet rep z)
    (z : Fin 13) (i : Fin 6) :
    σ z ∈ inp i ↔ z ∈ rep i := by
  have h := hσ z
  constructor
  · intro hz
    have : i ∈ incSet inp (σ z) := (mem_incSet).mpr hz
    have : i ∈ incSet rep z := by rwa [h] at this
    exact (mem_incSet).mp this
  · intro hz
    have : i ∈ incSet rep z := (mem_incSet).mpr hz
    have : i ∈ incSet inp (σ z) := by rwa [← h] at this
    exact (mem_incSet).mp this

/-- The permutation transports each of the six blocks exactly. -/
theorem map_block_of_perm_incSet
    {rep inp : Fin 6 → Finset (Fin 13)} {σ : Fin 13 ≃ Fin 13}
    (hσ : ∀ z : Fin 13, incSet inp (σ z) = incSet rep z)
    (i : Fin 6) :
    (rep i).map σ.toEmbedding = inp i := by
  apply Finset.ext
  intro z
  constructor
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
    exact (mem_block_perm_of_incSet hσ w i).mpr hw
  · intro hz
    apply Finset.mem_map.mpr
    refine ⟨σ.symm z, (mem_block_perm_of_incSet hσ (σ.symm z) i).mp ?_, ?_⟩
    · rwa [σ.apply_symm_apply] at *
    · exact σ.apply_symm_apply z

/-- Combine the previous two results: equal incidence-type populations transport all six
blocks exactly by a global permutation. -/
theorem exists_perm_transport_blocks
    (rep inp : Fin 6 → Finset (Fin 13))
    (hcount : ∀ q : Finset (Fin 6),
      Fintype.card (typedVertices rep q) = Fintype.card (typedVertices inp q)) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin 6,
      (rep i).map σ.toEmbedding = inp i := by
  rcases exists_perm_preserving_incSet rep inp hcount with ⟨σ, hσ⟩
  exact ⟨σ, fun i => map_block_of_perm_incSet hσ i⟩


/-- Family-level form of `exists_perm_transport_blocks`. -/
theorem exists_perm_transport_family
    (rep inp : Fin 6 → Finset (Fin 13))
    (hcount : ∀ q : Finset (Fin 6),
      Fintype.card (typedVertices rep q) = Fintype.card (typedVertices inp q)) :
    ∃ σ : Fin 13 ≃ Fin 13,
      ((Finset.univ : Finset (Fin 6)).image rep).image (Finset.map σ.toEmbedding) =
        (Finset.univ : Finset (Fin 6)).image inp := by
  rcases exists_perm_transport_blocks rep inp hcount with ⟨σ, hσ⟩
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

end

end E19IncidencePerm



namespace E19Core10Audit

open Finset
open scoped Classical
open E19IncidencePerm

/-- Concrete representative blocks for core10/solution1 from the positive decomposition table. -/
def core10Block (i : Fin 6) : Finset (Fin 13) :=
  match i.1 with
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {0, 5, 6}
  | 3 => {0, 7, 8}
  | 4 => {0, 9, 10, 11}
  | _ => {1, 3, 5, 7, 9}

theorem core10_support_card :
    ((Finset.univ : Finset (Fin 6)).biUnion core10Block).card = 12 := by
  decide

/-- Multi-private transport smoke test: any input family with the same incidence-type
populations as core2 receives an exact global permutation transport.  Unlike the earlier core9
prototype, the representative has private vertices in two distinct singleton incidence types. -/
theorem core10_transport_same_index_private2
    (inp : Fin 6 → Finset (Fin 13))
    (hcount : ∀ q : Finset (Fin 6),
      Fintype.card (typedVertices core10Block q) = Fintype.card (typedVertices inp q)) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin 6,
      (core10Block i).map σ.toEmbedding = inp i :=
  exists_perm_transport_blocks core10Block inp hcount

end E19Core10Audit
