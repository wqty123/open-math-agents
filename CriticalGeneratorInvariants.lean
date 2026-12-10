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

/-- Cost of a generator state, using the true large-block cost `choose2-1`. -/
def generatorCost {n : Nat} (P : Finset (Finset (Fin n))) : Nat :=
  ∑ a ∈ P, (a.card.choose 2 - 1)

theorem generatorCost_mono {n : Nat} {P C : Finset (Finset (Fin n))}
    (hsub : P ⊆ C) : generatorCost P ≤ generatorCost C := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)

/-- The forward-generator invariants for a strict prefix of a target-depth critical core.
`allowed` is the target composition predicate (for example triple-only or triples plus a
controlled quadruple).  The important point is that all these conditions are necessary
simultaneously for every proper prefix, independently of the order in which the final core
blocks are enumerated. -/
structure ForwardPrefixInvariant {n : Nat} (allowed : Finset (Fin n) → Prop)
    (costCap depth : Nat) (P : Finset (Finset (Fin n))) : Prop where
  linear : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a ∩ b).card ≤ 1
  composition : ∀ b ∈ P, allowed b
  cost_le : generatorCost P ≤ costCap
  colorable5 : (finsetBlockIntersectionGraph P).Colorable 5
  degree_potential : ∀ b ∈ P,
    5 ≤ blockIntersectionDegree P b + (depth - P.card)
  replication_le5 : ∀ v : Fin n,
    (P.filter fun b => v ∈ b).card ≤ 5

/-- Consolidated completeness-side invariant theorem.  Every proper subfamily `P` of a
vertex-critical target core `C` satisfies all forward-generator invariants.  Thus no special
ordering of the final core is needed for the semantic side of completeness: any enumeration
order survives colorability, degree-potential, cost, composition, linearity, and replication
pruning.  The remaining generator-specific burden is only the exactness of layer merging. -/
theorem forwardPrefixInvariant_of_proper_subset_critical
    {n : Nat} {allowed : Finset (Fin n) → Prop} {costCap depth : Nat}
    {P C : Finset (Finset (Fin n))}
    (hsub : P ⊆ C) (hproper : P ≠ C)
    (hcrit : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5)
    (hfree : (finsetBlockIntersectionGraph C).CliqueFree 6)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hcompC : ∀ b ∈ C, allowed b)
    (hcostC : generatorCost C ≤ costCap)
    (hcardC : C.card = depth) :
    ForwardPrefixInvariant allowed costCap depth P := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact hlinC a (hsub ha) b (hsub hb) hab
  · intro b hb
    exact hcompC b (hsub hb)
  · exact le_trans (generatorCost_mono hsub) hcostC
  · exact colorable_finsetBlockIntersectionGraph_of_proper_subset_of_critical hsub hproper hcrit
  · intro b hb
    have hdeg := five_le_prefix_degree_add_remaining_of_critical hsub hb hcrit
    simpa [hcardC] using hdeg
  · intro v
    have hrepC := replication_card_le_five_of_cliqueFree6 C hfree v
    have hfilter : (P.filter fun b => v ∈ b) ⊆ (C.filter fun b => v ∈ b) := by
      exact Finset.filter_subset_filter (p := fun b : Finset (Fin n) => v ∈ b) hsub
    exact le_trans (Finset.card_le_card hfilter) hrepC

/-- Soundness of the forward generator's linear cost-slack pruning rule.  Every additional
large block costs at least `2`, so if the current cost plus twice the number of remaining slots
already exceeds the cap, no target-depth completion within the cap can exist. -/
theorem cost_slack_prune_sound
    {n : Nat} {P C : Finset (Finset (Fin n))} {costCap depth : Nat}
    (hsub : P ⊆ C)
    (hsize : ∀ b ∈ C, 3 ≤ b.card)
    (hcostC : generatorCost C ≤ costCap)
    (hcardC : C.card = depth)
    (hpruned : costCap < generatorCost P + 2 * (depth - P.card)) :
    False := by
  classical
  let costBlock : Finset (Fin n) → Nat := fun a => a.card.choose 2 - 1
  have hdecomp := Finset.sum_sdiff hsub (f := costBlock)
  have hlower : (∑ b ∈ C \ P, (2 : Nat)) ≤ ∑ b ∈ C \ P, costBlock b := by
    apply Finset.sum_le_sum
    intro b hb
    have hbC : b ∈ C := (Finset.mem_sdiff.mp hb).1
    have hcard3 : 3 ≤ b.card := hsize b hbC
    have hch := Nat.choose_le_choose 2 hcard3
    norm_num at hch
    change 2 ≤ b.card.choose 2 - 1
    omega
  rw [Finset.sum_const] at hlower
  have hdiffcard : (C \ P).card = depth - P.card := by
    rw [Finset.card_sdiff_of_subset hsub, hcardC]
  have hdiffcost : 2 * (depth - P.card) ≤ ∑ b ∈ C \ P, costBlock b := by
    rw [← hdiffcard]
    simpa [Nat.mul_comm] using hlower
  have hgenP : generatorCost P = ∑ b ∈ P, costBlock b := rfl
  have hgenC : generatorCost C = ∑ b ∈ C, costBlock b := rfl
  omega

#print axioms forwardPrefixInvariant_of_proper_subset_critical
#print axioms cost_slack_prune_sound

end CriticalGeneratorInvariants
