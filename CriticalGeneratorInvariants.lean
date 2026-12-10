import Order8LowcliqueOMAAdapter

/-!
# Invariants used by forward critical-core generation

This file formalizes the replication bound used by the exact-isomorphism generator: if the
block-intersection graph is `K6`-free, at most five blocks can pass through any ambient point.
-/

namespace CriticalGeneratorInvariants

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

namespace CriticalGeneratorInvariants

open Order8LowcliqueOMAAdapter


/-- Number of other blocks in `C` intersecting `b`.  This is the arithmetic degree measure used
by forward-generation degree-potential pruning. -/
def blockIntersectionDegree {n : Nat} (C : Finset (Finset (Fin n))) (b : Finset (Fin n)) : Nat :=
  ((C.erase b).filter fun a => (a ∩ b).Nonempty).card

open scoped Classical in
theorem degree_finsetBlockIntersectionGraph_eq_blockIntersectionDegree
    {n : Nat} (C : Finset (Finset (Fin n))) {b : Finset (Fin n)} (hb : b ∈ C)
    [Fintype ((finsetBlockIntersectionGraph C).neighborSet ⟨b, hb⟩)] :
    (finsetBlockIntersectionGraph C).degree ⟨b, hb⟩ = blockIntersectionDegree C b := by
  classical
  let x : C := ⟨b, hb⟩
  let G := finsetBlockIntersectionGraph C
  have hmap : (G.neighborFinset x).map (Function.Embedding.subtype _) =
      (C.erase b).filter fun a => (a ∩ b).Nonempty := by
    ext a
    constructor
    · intro ha
      obtain ⟨y, hy, hyval⟩ := Finset.mem_map.mp ha
      have hadj : G.Adj x y := by simpa [G] using hy
      have hya : y.1 = a := hyval
      subst a
      rw [Finset.mem_filter, Finset.mem_erase]
      have hne : y.1 ≠ b := by
        intro hyb
        apply hadj.1
        apply Subtype.ext
        exact hyb.symm
      have hinter : (y.1 ∩ b).Nonempty := by
        simpa [x, Finset.inter_comm] using hadj.2
      exact ⟨⟨hne, y.2⟩, hinter⟩
    · intro ha
      rw [Finset.mem_filter, Finset.mem_erase] at ha
      obtain ⟨⟨hane, haC⟩, hinter⟩ := ha
      let y : C := ⟨a, haC⟩
      refine Finset.mem_map.mpr ⟨y, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      change x ≠ y ∧ (x.1 ∩ y.1).Nonempty
      constructor
      · intro hxy
        exact hane (congrArg Subtype.val hxy).symm
      · simpa [Finset.inter_comm] using hinter
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc (G.neighborFinset x).card
      = ((G.neighborFinset x).map (Function.Embedding.subtype _)).card := by
          rw [Finset.card_map]
    _ = blockIntersectionDegree C b := by rw [hmap]; rfl

/-- Every proper subfamily of a vertex-critical block core is five-colorable.  This is the
semantic soundness theorem behind the forward generator's invariant that every strict prefix
must remain colorable: choose one omitted block, apply criticality to its deletion, and restrict
the resulting coloring to the smaller family. -/
theorem colorable_finsetBlockIntersectionGraph_of_proper_subset_of_critical
    {n : Nat} {P C : Finset (Finset (Fin n))}
    (hsub : P ⊆ C) (hproper : P ≠ C)
    (hcrit : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5) :
    (finsetBlockIntersectionGraph P).Colorable 5 := by
  classical
  have hss : P ⊂ C := (Finset.ssubset_iff_subset_ne).2 ⟨hsub, hproper⟩
  obtain ⟨x, hxC, hxP⟩ := Finset.exists_of_ssubset hss
  have hdel := hcrit.2 ⟨x, hxC⟩
  obtain ⟨col⟩ := hdel
  refine ⟨SimpleGraph.Coloring.mk
    (fun a : P => col ⟨⟨a.1, hsub a.2⟩, by
      intro hax
      apply hxP
      have hval : x = a.1 := (congrArg (fun z : C => z.1) hax).symm
      exact hval ▸ a.2⟩)
    ?_⟩
  intro a b hab
  apply col.valid
  change (finsetBlockIntersectionGraph C).Adj ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩
  refine ⟨?_, hab.2⟩
  intro heq
  apply hab.1
  apply Subtype.ext
  exact congrArg (fun z : C => z.1) heq

#print axioms colorable_finsetBlockIntersectionGraph_of_proper_subset_of_critical

#print axioms degree_finsetBlockIntersectionGraph_eq_blockIntersectionDegree

end CriticalGeneratorInvariants

namespace CriticalGeneratorInvariants

open Order8LowcliqueOMAAdapter

/-- Prefix degree-potential inequality: every final intersecting block either lies in the prefix
(and is counted by the prefix degree) or is one of the remaining blocks. -/
theorem blockIntersectionDegree_le_prefix_add_remaining
    {n : Nat} {P C : Finset (Finset (Fin n))} {b : Finset (Fin n)}
    (hsub : P ⊆ C) :
    blockIntersectionDegree C b ≤ blockIntersectionDegree P b + (C.card - P.card) := by
  classical
  let DC := (C.erase b).filter fun a => (a ∩ b).Nonempty
  let DP := (P.erase b).filter fun a => (a ∩ b).Nonempty
  have hu : DC ⊆ DP ∪ (C \ P) := by
    intro a ha
    have haC' : a ∈ (C.erase b).filter (fun a => (a ∩ b).Nonempty) := ha
    rw [Finset.mem_filter, Finset.mem_erase] at haC'
    obtain ⟨⟨hane, haC⟩, hinter⟩ := haC'
    rw [Finset.mem_union]
    by_cases haP : a ∈ P
    · left
      rw [Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨hane, haP⟩, hinter⟩
    · right
      rw [Finset.mem_sdiff]
      exact ⟨haC, haP⟩
  have hcard := Finset.card_le_card hu
  have hunion := Finset.card_union_le DP (C \ P)
  have hsdiff : (C \ P).card = C.card - P.card := Finset.card_sdiff_of_subset hsub
  calc blockIntersectionDegree C b = DC.card := rfl
    _ ≤ (DP ∪ (C \ P)).card := hcard
    _ ≤ DP.card + (C \ P).card := hunion
    _ = blockIntersectionDegree P b + (C.card - P.card) := by
        simp [DP, hsdiff, blockIntersectionDegree]

/-- Soundness of the forward generator's degree-potential prune.  If a final critical core `C`
extends a prefix `P`, then every prefix block must satisfy
`5 ≤ currentPrefixDegree + numberOfRemainingBlocks`; otherwise it cannot attain the critical
minimum degree five. -/
theorem five_le_prefix_degree_add_remaining_of_critical
    {n : Nat} {P C : Finset (Finset (Fin n))} {b : Finset (Fin n)}
    (hsub : P ⊆ C) (hb : b ∈ P)
    (hcrit : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5) :
    5 ≤ blockIntersectionDegree P b + (C.card - P.card) := by
  classical
  have hbC : b ∈ C := hsub hb
  have hdegcrit :=
    E19CriticalSubgraph.degree_ge_of_isVertexCritical hcrit ⟨b, hbC⟩
  rw [degree_finsetBlockIntersectionGraph_eq_blockIntersectionDegree C hbC] at hdegcrit
  exact hdegcrit.trans (blockIntersectionDegree_le_prefix_add_remaining (b := b) hsub)

#print axioms blockIntersectionDegree_le_prefix_add_remaining
#print axioms five_le_prefix_degree_add_remaining_of_critical

end CriticalGeneratorInvariants
