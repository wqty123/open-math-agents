import Mathlib

namespace Erdos19

/-- If two candidate blocks have the same intersection with the current support and the same
number of vertices outside it, some vertex permutation fixes the support pointwise and carries
one block to the other.  This is the semantic justification for quotienting one-block additions
by permutations of currently unused vertices. -/
theorem exists_perm_fixing_support {α : Type*} [DecidableEq α] [Fintype α]
    (S A B : Finset α)
    (hinter : A ∩ S = B ∩ S) (hcard : (A \ S).card = (B \ S).card) :
    ∃ σ : Equiv.Perm α, (∀ x ∈ S, σ x = x) ∧ A.map σ.toEmbedding = B := by
  classical
  let U := {x : α // x ∉ S}
  let As : Finset U := A.subtype (fun x => x ∉ S)
  let Bs : Finset U := B.subtype (fun x => x ∉ S)
  have hfilter : (A.filter (fun x => x ∉ S)).card = (B.filter (fun x => x ∉ S)).card := by
    simpa [Finset.sdiff_eq_filter] using hcard
  have hcardU : As.card = Bs.card := by
    change (Finset.subtype (fun x => x ∉ S) A).card =
      (Finset.subtype (fun x => x ∉ S) B).card
    rw [Finset.card_subtype, Finset.card_subtype]
    exact hfilter
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq As Bs hcardU
  let σ : Equiv.Perm α := Equiv.Perm.subtypeCongr (Equiv.refl {x : α // x ∈ S}) π
  have hfix : ∀ x ∈ S, σ x = x := by
    intro x hx
    simpa [σ] using
      (Equiv.Perm.subtypeCongr.left_apply (Equiv.refl {x : α // x ∈ S}) π hx)
  refine ⟨σ, hfix, ?_⟩
  have hABcard : A.card = B.card := by
    rw [← Finset.card_sdiff_add_card_inter A S, ← Finset.card_sdiff_add_card_inter B S,
      hcard, hinter]
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_map.1 hy with ⟨x, hxA, rfl⟩
    by_cases hxS : x ∈ S
    · change σ x ∈ B
      rw [hfix x hxS]
      have hx : x ∈ A ∩ S := Finset.mem_inter.2 ⟨hxA, hxS⟩
      rw [hinter] at hx
      exact (Finset.mem_inter.1 hx).1
    · have hxAs : (⟨x, hxS⟩ : U) ∈ As := by
        exact Finset.mem_subtype.2 hxA
      have hxmap : π ⟨x, hxS⟩ ∈ As.map π.toEmbedding := by
        exact Finset.mem_map.2 ⟨⟨x, hxS⟩, hxAs, rfl⟩
      rw [hπ] at hxmap
      have hvalB : (π ⟨x, hxS⟩ : α) ∈ B := Finset.mem_subtype.1 hxmap
      have happly : σ x = (π ⟨x, hxS⟩ : α) := by
        simpa [σ] using
          (Equiv.Perm.subtypeCongr.right_apply (Equiv.refl {x : α // x ∈ S}) π hxS)
      simpa [happly] using hvalB
  · rw [Finset.card_map]
    exact le_of_eq hABcard.symm


/-- The same unused-vertex equivalence transports a whole anchored insertion step:
the support-fixing permutation fixes every existing block of the family. -/
theorem exists_perm_insert_family_fixing {α : Type*} [DecidableEq α] [Fintype α]
    (S A B : Finset α) (W : Finset (Finset α))
    (hinter : A ∩ S = B ∩ S) (hcard : (A \ S).card = (B \ S).card)
    (hWS : ∀ U ∈ W, U ⊆ S) :
    ∃ σ : Equiv.Perm α, (∀ x ∈ S, σ x = x) ∧ A.map σ.toEmbedding = B ∧
      (insert A W).image (fun U => U.map σ.toEmbedding) = insert B W := by
  obtain ⟨σ, hfix, hmap⟩ := exists_perm_fixing_support S A B hinter hcard
  refine ⟨σ, hfix, hmap, ?_⟩
  have hUfix : ∀ U ∈ W, U.map σ.toEmbedding = U := by
    intro U hU
    ext x
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hyS : y ∈ S := hWS U hU hy
      have hyx' : σ y = x := hyx
      rw [hfix y hyS] at hyx'
      rw [← hyx']
      exact hy
    · intro hx
      exact ⟨x, hx, hfix x (hWS U hU hx)⟩
  rw [Finset.image_insert, hmap]
  congr 1
  ext X
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨U, hU, hUX⟩
    rw [← hUX, hUfix U hU]
    exact hU
  · intro hX
    exact ⟨X, hX, hUfix X hX⟩

end Erdos19
