import CriticalGeneratorInvariants
import CriticalSubgraphIsoTransport

/-!
# Relabeling invariance of forward-generator states

The forward critical-core generator deduplicates layers up to vertex relabeling.  This file
isolates the semantic invariance lemmas needed by the layer-closure induction.
-/

namespace GeneratorRelabelingInvariants

open Order8LowcliqueOMAAdapter
open CriticalGeneratorInvariants

/-- Embedding on blocks induced by a permutation of the ambient vertices. -/
def blockMapEmbedding {n : Nat} (e : Fin n ≃ Fin n) :
    Finset (Fin n) ↪ Finset (Fin n) :=
  ⟨Finset.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩

/-- Relabel a generator state by a vertex permutation. -/
def relabelBlocks {n : Nat} (e : Fin n ≃ Fin n)
    (P : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  P.map (blockMapEmbedding e)

/-- Vertex-level equivalence between the block-intersection graphs before and after
relabeling. -/
noncomputable def blockRelabelVertexEquiv {n : Nat} (e : Fin n ≃ Fin n)
    (P : Finset (Finset (Fin n))) :
    P ≃ relabelBlocks e P :=
  Finset.equivMap (blockMapEmbedding e) P

theorem nonempty_inter_map_equiv_iff {n : Nat} (e : Fin n ≃ Fin n)
    (a b : Finset (Fin n)) :
    ((Finset.map e.toEmbedding a) ∩ (Finset.map e.toEmbedding b)).Nonempty ↔
      (a ∩ b).Nonempty := by
  constructor
  · intro h
    rcases h with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    have hxa : e.symm x ∈ a := by
      simpa using (Finset.mem_map_equiv (s := a) (f := e) (b := x)).mp hx.1
    have hxb : e.symm x ∈ b := by
      simpa using (Finset.mem_map_equiv (s := b) (f := e) (b := x)).mp hx.2
    exact ⟨e.symm x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
  · intro h
    rcases h with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    refine ⟨e x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_map.mpr ⟨x, hx.1, rfl⟩
    · exact Finset.mem_map.mpr ⟨x, hx.2, rfl⟩

/-- Relabeling vertices induces an isomorphism of block-intersection graphs. -/
noncomputable def finsetBlockGraphRelabelIso {n : Nat} (e : Fin n ≃ Fin n)
    (P : Finset (Finset (Fin n))) :
    finsetBlockIntersectionGraph P ≃g finsetBlockIntersectionGraph (relabelBlocks e P) where
  toEquiv := blockRelabelVertexEquiv e P
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      constructor
      · intro hxy
        apply h.1
        exact congrArg ((blockRelabelVertexEquiv e P)) hxy
      · exact (nonempty_inter_map_equiv_iff e x.1 y.1).mp h.2
    · intro h
      constructor
      · intro hxy
        apply h.1
        exact (blockRelabelVertexEquiv e P).injective hxy
      · exact (nonempty_inter_map_equiv_iff e x.1 y.1).mpr h.2

#print axioms finsetBlockGraphRelabelIso

/-- Colorability is invariant under vertex relabeling. -/
theorem colorable_relabelBlocks_iff {n k : Nat} (e : Fin n ≃ Fin n)
    (P : Finset (Finset (Fin n))) :
    (finsetBlockIntersectionGraph (relabelBlocks e P)).Colorable k ↔
      (finsetBlockIntersectionGraph P).Colorable k :=
  (E19CriticalTransport.colorable_congr_iso (finsetBlockGraphRelabelIso e P) k).symm

theorem card_map_equiv {n : Nat} (e : Fin n ≃ Fin n) (a : Finset (Fin n)) :
    (Finset.map e.toEmbedding a).card = a.card :=
  Finset.card_map e.toEmbedding

theorem generatorCost_relabelBlocks {n : Nat} (e : Fin n ≃ Fin n)
    (P : Finset (Finset (Fin n))) :
    generatorCost (relabelBlocks e P) = generatorCost P := by
  rw [generatorCost, generatorCost, relabelBlocks]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  simp [blockMapEmbedding]

theorem linear_relabelBlocks {n : Nat} (e : Fin n ≃ Fin n)
    {P : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a ∩ b).card ≤ 1) :
    ∀ x ∈ relabelBlocks e P, ∀ y ∈ relabelBlocks e P, x ≠ y → (x ∩ y).card ≤ 1 := by
  intro x hx y hy hxy
  rw [relabelBlocks, Finset.mem_map] at hx hy
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  have hab : a ≠ b := by
    intro h
    apply hxy
    rw [h]
  have hcard : ((Finset.map e.toEmbedding a) ∩ (Finset.map e.toEmbedding b)).card =
      (a ∩ b).card := by
    rw [← Finset.map_inter]
    exact Finset.card_map e.toEmbedding
  change (Finset.map e.toEmbedding a ∩ Finset.map e.toEmbedding b).card ≤ 1
  rw [hcard]
  exact hlin a ha b hb hab

theorem replication_card_relabelBlocks {n : Nat} (e : Fin n ≃ Fin n)
    (P : Finset (Finset (Fin n))) (v : Fin n) :
    ((relabelBlocks e P).filter fun b => v ∈ b).card =
      (P.filter fun b => e.symm v ∈ b).card := by
  rw [relabelBlocks, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x hx
  simp [blockMapEmbedding]

theorem blockIntersectionDegree_relabelBlocks {n : Nat} (e : Fin n ≃ Fin n)
    (P : Finset (Finset (Fin n))) (b : Finset (Fin n)) :
    blockIntersectionDegree (relabelBlocks e P) ((blockMapEmbedding e) b) =
      blockIntersectionDegree P b := by
  classical
  unfold blockIntersectionDegree relabelBlocks
  rw [← Finset.map_erase (blockMapEmbedding e) P b]
  rw [Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro a ha
  change ((Finset.map e.toEmbedding a ∩ Finset.map e.toEmbedding b).Nonempty ↔
    (a ∩ b).Nonempty)
  exact nonempty_inter_map_equiv_iff e a b

#print axioms blockIntersectionDegree_relabelBlocks

#print axioms replication_card_relabelBlocks

#print axioms linear_relabelBlocks

#print axioms generatorCost_relabelBlocks

#print axioms colorable_relabelBlocks_iff

theorem card_relabelBlocks {n : Nat} (e : Fin n ≃ Fin n)
    (P : Finset (Finset (Fin n))) :
    (relabelBlocks e P).card = P.card := by
  rw [relabelBlocks, Finset.card_map]

/-- The full forward-prefix invariant package is invariant under vertex relabeling, provided
the target composition predicate is invariant in the forward direction.  This is the semantic
transport step used by layer closure after exact-isomorphism deduplication. -/
theorem forwardPrefixInvariant_relabelBlocks {n : Nat} (e : Fin n ≃ Fin n)
    {allowed : Finset (Fin n) → Prop} {costCap depth : Nat}
    {P : Finset (Finset (Fin n))}
    (hinv : ForwardPrefixInvariant allowed costCap depth P)
    (hallowed : ∀ b : Finset (Fin n), allowed b → allowed ((blockMapEmbedding e) b)) :
    ForwardPrefixInvariant allowed costCap depth (relabelBlocks e P) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact linear_relabelBlocks e hinv.linear
  · intro x hx
    rw [relabelBlocks, Finset.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩
    exact hallowed b (hinv.composition b hb)
  · rw [generatorCost_relabelBlocks]
    exact hinv.cost_le
  · exact (colorable_relabelBlocks_iff e P).mpr hinv.colorable5
  · intro x hx
    rw [relabelBlocks, Finset.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩
    have hdeg := hinv.degree_potential b hb
    have hcard : (relabelBlocks e P).card = P.card := card_relabelBlocks e P
    rw [blockIntersectionDegree_relabelBlocks, hcard]
    exact hdeg
  · intro v
    rw [replication_card_relabelBlocks]
    exact hinv.replication_le5 (e.symm v)

#print axioms forwardPrefixInvariant_relabelBlocks

end GeneratorRelabelingInvariants
