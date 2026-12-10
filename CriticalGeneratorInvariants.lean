import Order8LowcliqueOMAAdapter

/-!
# Invariants used by forward critical-core generation

This file formalizes the replication bound used by the exact-isomorphism generator: if the
block-intersection graph is `K6`-free, at most five blocks can pass through any ambient point.
-/

namespace CriticalGeneratorInvariants

open scoped Classical
open Order8LowcliqueOMAAdapter

/-- In a `K6`-free block-intersection graph, replication at every ambient point is at most five:
six blocks through one point would be pairwise intersecting and hence form a six-clique. -/
theorem replication_card_le_five_of_cliqueFree6
    {n : Nat} (C : Finset (Finset (Fin n)))
    (hfree : (finsetBlockIntersectionGraph C).CliqueFree 6)
    (v : Fin n) :
    (C.filter fun b => v ∈ b).card ≤ 5 := by
  classical
  by_contra hnot
  have h6 : 6 ≤ (C.filter fun b => v ∈ b).card := by omega
  let D : Finset (Finset (Fin n)) := C.filter fun b => v ∈ b
  obtain ⟨T, hTD, hTcard⟩ := Finset.exists_subset_card_eq (s := D) h6
  let emb : (↥T) ↪ C :=
    ⟨fun x => ⟨x.1, by
      have hxD : x.1 ∈ D := hTD x.2
      exact (Finset.mem_filter.mp hxD).1⟩, by
      intro a b hab
      apply Subtype.ext
      exact congrArg (fun z : C => z.1) hab⟩
  let U : Finset C := T.attach.map emb
  have hUcard : U.card = 6 := by
    simp [U, hTcard]
  have hclique : (finsetBlockIntersectionGraph C).IsClique U := by
    rw [SimpleGraph.isClique_iff]
    intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    rw [Finset.mem_map] at hx hy
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    subst x
    subst y
    have haD : a.1 ∈ D := hTD a.2
    have hbD : b.1 ∈ D := hTD b.2
    have hav : v ∈ a.1 := (Finset.mem_filter.mp haD).2
    have hbv : v ∈ b.1 := (Finset.mem_filter.mp hbD).2
    constructor
    · exact hxy
    · exact ⟨v, Finset.mem_inter.mpr ⟨hav, hbv⟩⟩
  exact hfree U ⟨hclique, hUcard⟩

#print axioms replication_card_le_five_of_cliqueFree6

end CriticalGeneratorInvariants
